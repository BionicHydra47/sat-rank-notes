# 3-SAT 受限模型中的秩下界

[Lean 证明与复核](verification/README.md) · [重复读取](overlap.md) · [分组插值](interpolation.md) · [分组判定](decision.md) · [符号位](signs.md) · [复算脚本](check.py) · [贡献者](#贡献者)

**第四篇的式（1）和两组渐近下界通过了 Lean 4.24.0 内核检查。** [查看主定理](Overlap.lean#L18-L24) · [查看渐近下界](Overlap/Asymptotics.lean) · [查看公理依赖与重放记录](verification/kernel.txt)

这些笔记研究受限模型，未解决 P 与 NP 问题。形式化覆盖第四篇的核心不等式及若干推论，另外三篇仍是手写推导。笔记由 AI 辅助撰写，未经独立同行评审，不主张首创。

> **English summary** · Four notes on rank bounds for restricted 3-SAT representations. The main example compares the number of product terms with the number of input pairs seen together by a local factor. The examples admit simple algorithms outside the models studied here. The notes make no claim to resolve P vs NP. Equation (1) in the fourth note has a [Lean proof](Overlap.lean) over an arbitrary field, including [both asymptotic examples](Overlap/Asymptotics.lean). See the [replay instructions](verification/README.md) for the exact scope and dependencies. The separate [finite checks](checks.txt) use only the Python standard library.

## 一个例子

把 9 个开关分成三组，每组三个。每组至多打开一个开关。下表第二行的中间一组违反了这个条件。

| 第一组 | 第二组 | 第三组 | 判定 |
|---|---|---|---|
| 100 | 010 | 000 | 有解 |
| 100 | 011 | 000 | 无解 |

顺序扫描每组，遇到第二个 1 就拒绝。这只需读一遍输入。若要把判定写成**若干个乘积相加**，每个乘积由一些只读部分输入的函数组成，需要多少项？

[允许任意重复读取的推导](overlap.md)把这个问题编码为 3-SAT。设有 $m$ 组，每组 $d$ 位，一共 $T$ 个乘积项。在第 $j$ 项里，如果某个局部函数同时读到两位，就把这两位连一条边。重复的边只算一次，记这张图的平均度为 $\lambda_j$。笔记给出的界是

$$
2^m \le \sum_{j=1}^{T}\left(1+\frac{\lambda_j}{d-1}\right)^m.
$$

以上面的九个开关为例，如果每一项的平均度都不超过 1，就有 $8\le T(3/2)^3$，至少要 **3 项**。若允许平均度达到 2，把每组里三对开关逐一检查，再将检查结果相乘，**1 项**就够了。前一个数字是下界，并未断言 3 项一定够用。

这说明了表达式大小和程序运行时间的差别。前者受局部函数如何读取输入的限制。顺序扫描可以保留此前读到的状态。

## 四份笔记

| 笔记 | 具体问题 | 适用范围 |
|---|---|---|
| [分组插值](interpolation.md) | 组大小、测量秩与 Taylor 阶数能否同时缩小？ | 收取三类枚举代价。扩展图上的 $2^{\Omega(n^{2/3})}$ 界已有[直接先例](https://github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint/blob/729e222ec28aca86428dca73c0aa345d9d988d79/reconstruction-studies/papers/paper_polynomial_recovery.tex#L266-L393) |
| [分组判定](decision.md) | 如果只需判断有解，能否减少乘积项？ | 每一项内各组读取互不重叠的顶点记录。另讨论按标签坐标分组的情形 |
| [3-SAT 的符号位](signs.md) | 允许拆开每个顶点的输入会怎样？ | 各项可以分别选取分组。记录一项内被重复读取的不同位数 |
| [任意重复读取](overlap.md) | 局部函数可以任意重叠时，哪些输入对必须一起读？ | 对另一组公式模板，用共同出现的输入对数约束乘积项数 |

每篇单独定义符号。后三篇用域上的零与非零作判定，允许相加时发生抵消。[克雷数学研究所的问题说明](https://www.claymath.org/millennium/p-vs-np/)讨论所有确定性多项式时间算法。这里的下界只约束表中列出的模型。

## 如何复算

### Lean 证明

使用仓库锁定的 Lean 和 Mathlib，在根目录运行

~~~sh
lake build
lake env lean verification/Statement.lean
lake env lean --run Audit.lean
~~~

首次构建需要下载依赖。[复核说明](verification/README.md)列出了缓存获取方式、定理对应关系和验证边界。

### Python 有限检查

安装 Python 3.10 或更高版本后，在仓库根目录运行

~~~sh
python -B check.py
~~~

脚本只用标准库，无需联网。成功时最后一行是 `PASS (finite checks only)`。完整样例见 [checks.txt](checks.txt)。

- 在完全二分图 $K_{3,3}$ 上比较 262,144 个输入对应的解集与直接判定，检查 166 种分组及 512 种边取向。
- 检查 128 个多项式行列式在两个点的消失阶。输出中的 107 个反例来自故意省略共享秩修正的错误版本。
- 在立方体图上核对符号位模板和诱导匹配。在六个输入位上遍历 32,768 张简单图，每张图检查 36 种有序抽样。

脚本检查有限实例和证明中的若干不等式，不能替代一般性证明。欢迎在 [Issues](https://github.com/BionicHydra47/sat-rank-notes/issues) 指出有疑问的等式、反例或更早的文献。请附笔记文件名、对应段落和适用假设。

## 相关工作

- [OpenAI 的计数算法，第 2 节](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L540-L1021)给出分组、测量和插值的构造。[附录 D](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex)另用递归张量收缩。分组插值的下界不能直接套到该附录。
- [Dias 与 Lima，预印本第 5 至 9 节](https://arxiv.org/pdf/2611.00517v1)定义了子句乘积模型，并给出树宽与路径上的代价下界。
- [Chuhang Ding，定理 1、推论 2 和定理 3](https://github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint/blob/729e222ec28aca86428dca73c0aa345d9d988d79/reconstruction-studies/papers/paper_polynomial_recovery.tex#L266-L393)已使用主子式、随机限制和各组行列数之差，推得上述 $n^{2/3}$ 指数。这里将其作为已有结果复推。Ding 的[另一篇手稿](https://github.com/dch-and-Elara/some-research-inspired-by-openais-eth-preprint/blob/b0e5a51b41714475d5a4bef18e943c335a31e4c4/root-separation/paper/root_separation.tex#L305-L350)还研究了诱导匹配和局部乘积的秩，具体假设在各篇中对照说明。
- [Marcus、Spielman 与 Srivastava](https://arxiv.org/abs/1304.4132)给出无限族三正则二分 Ramanujan 图。令 $A$ 为邻接矩阵， $f=\mathbf{1}_B-\lvert B\rvert\mathbf{1}/N$。当 $\lvert B\rvert\le N/2$ 时， $\lvert\partial B\rvert=f^\top(3I-A)f\ge(3-2\sqrt{2})\lVert f\rVert^2\ge(3-2\sqrt{2})\lvert B\rvert/2$。这保证了笔记所需的常数边扩张。

## 贡献者

| 贡献者 | 分工 |
|---|---|
| [BionicHydra47](https://github.com/BionicHydra47) | 提出研究问题，发起查新与公开讨论，维护仓库 |
| [OpenAI Codex](https://github.com/codex)（AI 助手） | 推导与撰稿，编写和运行 Lean 证明、审计脚本和 Python 检查，查找并对照已有文献 |

署名说明本次工作中各自的贡献。文献作者的成果归原作者，AI 参与不代表 OpenAI 审核或认可了这些笔记。
