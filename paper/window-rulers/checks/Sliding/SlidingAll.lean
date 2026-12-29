import Cells.Sliding00
import Cells.Sliding01
import Cells.Sliding02
import Cells.Sliding03
import Cells.Sliding04
import Cells.Sliding05
import Cells.Sliding06
import Cells.Sliding07
import Cells.Sliding08
import Cells.Sliding09
import Cells.Sliding10
import Cells.Sliding11
import Cells.Sliding12
import Cells.Sliding13
import Cells.Sliding14
import Cells.Sliding15
import Cells.Sliding16
import Cells.Sliding17
import Cells.Sliding18
import Cells.Sliding19
import Cells.Sliding20
import Cells.Sliding21
import Cells.Sliding22
import Cells.Sliding23
import Cells.Sliding24
import Cells.Sliding25
import Cells.Sliding26
import Cells.Sliding27

namespace PrimePairSieve.Sparse.Sliding

/-- The endpoint at index 2*t is the smaller prime for the target 2*t. -/
theorem all24 : ∃ f, Uniform 32768 262144 f :=
  piece_uniform (piece_append (piece_append (piece_append (piece_append strip00 (piece_append strip01 strip02)) (piece_append (piece_append strip03 strip04) (piece_append strip05 strip06))) (piece_append (piece_append strip07 (piece_append strip08 strip09)) (piece_append (piece_append strip10 strip11) (piece_append strip12 strip13)))) (piece_append (piece_append (piece_append strip14 (piece_append strip15 strip16)) (piece_append (piece_append strip17 strip18) (piece_append strip19 strip20))) (piece_append (piece_append strip21 (piece_append strip22 strip23)) (piece_append (piece_append strip24 strip25) (piece_append strip26 strip27)))))

#print axioms all24

end PrimePairSieve.Sparse.Sliding
