# 模数可达三分之二次幂范围的哥德巴赫均方公式

lfalive · [首版 PDF](https://github.com/lfalive/math-papers/blob/c42b62fb3d1e6c4b4010218ce7687dee74e5f477/paper/prime-grids/paper.pdf) · [English](README.md) · [源码](paper.tex) · [引用](CITATION.cff) · [版本记录](../../VERSIONS.md#prime-grids)

2026 年 12 月 30 日初稿、首次公开并发布预印本，时间均按东八区。未经同行评审。

## 固定一个模数，平均目标和余类

取固定正区间 $I,J$，计数 $n=p+p'$，其中素数 $p,p'$ 分别落在 $XI,XJ$。固定 $B\le X^{2/3-\varepsilon}$，限制 $p\equiv b\bmod B$，两类 $b,n-b$ 都须与 $B$ 互素。记 $R=X/B$、$\lambda=\varphi(B)/B$。每对赋权 $\log p\log p'$，将总和乘以 $\lambda^2/R$ 后，主项为

$$
|I\cap(n/X-J)|\prod_{\ell\nmid B}\frac{1-\nu_\ell(n)/\ell}{(1-1/\ell)^2}.
$$

乘积遍历不整除 $B$ 的素数。若 $\ell\mid n$ 则 $\nu_\ell(n)=1$，否则为 2。[定理 1](paper.pdf#page=3) 将误差平方在偶数目标与相容余类上求和。对任意固定 $A>0$，所得上界为 $O_A(\varphi(B)^2R/(\log X)^A)$。

* 若 $B$ 的不同素因子之积至多为 $\log X$ 的某个固定幂，上界对**每个这样的模数**成立。例如，模数可以是范围内任一二次幂。
* 不限制素因子时，归一化估计在范围内每个二进区间的模数上平均成立。若假定狄利克雷 $L$ 函数的广义黎曼猜想，则可逐模数使用。
* [第 4 节](paper.pdf#page=12) 的小弧证明适用于全部模数。[引理 4](paper.pdf#page=16) 对 $B$ 个移频同时选择有理逼近，按分母与模数的最大公因数分组。[第 3 节](paper.pdf#page=6) 说明为什么主弧要对不同素因子之积另作限制。

当模数随尺度增大时，以上平均没有给出指定一个目标或指定一个余类的一致误差。[第 5 页](paper.pdf#page=5) 对照已有结果中取最大值与平均值的位置。

## 两个推论

[定理 6](paper.pdf#page=27) 把不同素因子之积的限制放宽到 $\log\operatorname{rad} B\le\log X/(\log\log X)^2$，保留一个可能的实零点修正项。[推论 7](paper.pdf#page=28) 说明在两个精度下省去这一项各自等价于怎样的实零点条件。没有证明这些零点条件成立。

若 $X,B$ 都是 2 的幂，以 $p$ 除以 $B$ 的商和余数作为高低位。在 $X^{8/33+\varepsilon}\le B\le X^{2/3-\varepsilon}$ 时，[定理 8](paper.pdf#page=31) 证明，除 $O_A(X/(\log X)^A)$ 个偶数目标外，两侧各删去少量标号后，每个保留标号的加权度数都符合主项。相同的删除方案同时适用于绝对值不超过给定对数幂的全部偶平移。

## 复核范围

素数分布、傅里叶分解、渐近估计与等价分类采用纸笔证明。[第 9 节](paper.pdf#page=38) 给出有限复核范围。[九份 Lean 代码](checks/) 在各自明确的假设下验证分母分组和二分图结论，逐模块内核重放，26 项公理报告只用标准三公理。另有[有理数精确检验](checks/Exact.py)，包括 2,970 项本原频率投影、4,767 项整周期对角恒等式及 3,584 项移频分母估计。

在仓库根目录使用 Python 3 和本仓库的 Lean 4.36.0 环境运行。

~~~sh
python -B paper/prime-grids/checks/Exact.py
lake env python -B paper/prime-grids/checks/Replay.py --replay --kernel
cd paper/prime-grids
tectonic paper.tex
~~~

作者使用 OpenAI Codex 辅助数学推导、写作、代码与验证。
