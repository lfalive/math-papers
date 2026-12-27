"""Parse the signed tables and replay the supplemental Lean proofs in isolation."""
import argparse
import ast
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TABLE_SOURCE = HERE.parent / 'CellBounds.py'
SOURCE_HASH = '1e65540d77ee2bbc4ef4e1d6990f322e6be66f3ab37db6839f84dd6e04b0819b'
MODULES = ('BinWeights', 'OddTables', 'CellMargins', 'TruncatedPowers',
           'CellPolynomial', 'CubeExpansion', 'CubeSection', 'CubeBounds')
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
EXPECTED = (8, 79)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(rows, tag, limit):
    chunks = []
    words = []
    for line in rows.strip().splitlines():
        label, coefficient = line.split()
        require(re.fullmatch(r'(?:[PN][0-9]+)+',label), label)
        a = [2*int(k)+int(c == 'N') for c,k in re.findall(r'([PN])([0-9]+)', label)]
        words.append(f'({a},{int(coefficient)})')
    sections = []
    for start in range(0,len(words),30):
        name = tag+str(start//30)
        chunks.append(name)
        sections.append('def '+name+' : List Row := [\n  '+',\n  '.join(words[start:start+30])+']\n')
    sections.append('def '+tag+' : List Row := ['+', '.join(chunks)+'].flatten\n')
    sections.append(f'theorem {tag}_checked : {tag}.all (supports {limit}) = true := by decide +kernel\n')
    sections.append(f'theorem {tag}_length : {tag}.length = {len(words)} := by decide +kernel\n')
    return '\n'.join(sections)



def generate():
    src = TABLE_SOURCE.read_text(encoding='utf-8-sig')
    require(sha256(src.encode()).hexdigest() == SOURCE_HASH, 'CellBounds.py source mismatch')
    rows = {}
    for node in ast.parse(src).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1:
            name = getattr(node.targets[0],'id',None)
            if name in ('EXCEPTIONAL','POINTWISE'):
                rows[name] = ast.literal_eval(node.value)
    require(len(rows['EXCEPTIONAL'].strip().splitlines())==610, 'exceptional rows')
    require(len(rows['POINTWISE'].strip().splitlines())==850, 'pointwise rows')
    return ('import BinWeights\n\nnamespace OddCells\n\n'+
            table(rows['EXCEPTIONAL'],'exceptional',18)+'\n'+
            table(rows['POINTWISE'],'pointwiseRows',19)+'\nend OddCells\n')


def read_sources():
    modules = {}
    for module in MODULES:
        src = generate() if module == 'OddTables' else (HERE / (module+'.lean')).read_text(encoding='utf-8-sig')
        names = re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',src,re.M)
        audit = '\n'.join('#print axioms OddCells.'+name for name in names)
        modules[module] = (src+'\n'+audit+'\n',len(names))
    counts = len(modules),sum(n for _,n in modules.values())
    require(counts == EXPECTED, counts)
    print(f'{counts[0]} supplemental modules with {counts[1]} theorem declarations.')
    return modules


def replay(modules):
    version = subprocess.check_output(['lean','--version'],text=True)
    require(LEAN_COMMIT in version,version)
    prefix = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
    lean = prefix/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    deps = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    with TemporaryDirectory(prefix='OddCells-') as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp,*deps]))
        count = 0
        for module,(src,n) in modules.items():
            name = module+'.lean'
            (Path(tmp)/name).write_text(src,encoding='utf-8',newline='\n')
            cmd = [str(lean),'-j1','-s131072','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                   '-DwarningAsError=true','-DmaxSynthPendingDepth=3','-DmaxHeartbeats=4000000',
                   '-o',module+'.olean',name]
            run = subprocess.run(cmd,cwd=tmp,env=env,encoding='utf8',
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = run.stdout
            require(run.returncode==0 and not re.search(r'warning:|error:|sorryAx|ofReduceBool',log),
                    (name,log))
            groups = re.findall(r'depends on axioms:\s*\[(.*?)\]',log,re.S)
            require(len(groups)+log.count('does not depend on any axioms')==n,(name,n,log))
            for group in groups:
                require({s.strip() for s in group.split(',')} <=
                        {'propext','Classical.choice','Quot.sound'},(name,group))
            count += n
            print(name,n,flush=True)
        print(f'Recompiled {len(modules)} modules with {count} axiom reports.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    args = parser.parse_args()
    modules = read_sources()
    if args.replay:
        replay(modules)
