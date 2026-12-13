# 第四篇的 Lean 验证

[主定理](../Overlap.lean#L18-L24) · [原文式（1）](../overlap.md#结论) · [实际定理输出](statement.txt) · [内核重放记录](kernel.txt) · [仓库首页](../README.md)

**已通过。** 2026 年 12 月 13 日，Lean 4.24.0 检查了第四篇的不等式、具体 3-CNF 模板及下表中的推论。检查适用于任意域、任意多个乘积项和任意重叠的局部读取范围。域上的值可以抵消，正确性只要求表达式非零当且仅当公式有解。

**English.** `SatRank.overlap` is the fully expanded statement. It derives the bound from the actual satisfiability of the three-literal clauses. The proofs include the matching count, the sparse case, a sharp one-term witness, the finite read-occurrence inequality and both asymptotic examples. The project was replayed using Lean's own kernel against imported dependencies. The other three notes, priority, and P versus NP are outside this verification.

## 读定理

在 [Overlap.lean](../Overlap.lean#L18-L24) 中，外部输入 `z` 给出 $m$ 组、每组 $d$ 位的文字极性。`v` 是公式内部变量的赋值，两者各自量化。`correct` 要求同一个表达式对每个 `z` 都判对。令 $E_j$ 为第 $j$ 个乘积项中一起出现过的不同输入位对，主定理给出

$$
2^m \le \sum_{j=1}^T
\left(1+\frac{2\lvert E_j\rvert}{md(d-1)}\right)^m.
$$

与原文对照时取 $m\ge1$ 和 $d\ge2$。主定理还允许 $m=0$，此时使用 Lean 的除零约定。需要开 $m$ 次方或陈述取等的推论显式要求 $m>0$。`K` 是表达式的任意系数域，最后比较项数的数值不等式在实数上成立。

| 内容 | Lean 中的位置 |
|---|---|
| 局部函数只能读取声明的输入位。不同函数可以任意共享这些位 | [Basic.lean](../Overlap/Basic.lean) 中的 `Term`、`edge`、`Fits` |
| 变量数 $2md+3$，子句数 $4md-2m+7$，每条子句含三个不同变量，只有指定符号随输入变化 | [Template.lean](../Overlap/Template.lean) 中的 `size`、`distinct`、`input_sign`、`fixed_template` |
| 公式有解等价于每组至多一个 1 | [Template.lean](../Overlap/Template.lean#L145) 中的 `satisfiable_iff` |
| 由 Hall 定理添加虚拟列，得到覆盖和至少同样大的匹配 | [Cover.lean](../Overlap/Cover.lean) 中的 `cover_matching` |
| 取同一组行列限制，利用三角矩阵和覆盖后的因子分解约束秩 | [Rank.lean](../Overlap/Rank.lean) 中的 `full_rank`、`rank_cover`、`draw_bound` |
| 对所有有序抽样求和，按匹配使用的行组分类，不假设不同项独立 | [Counting.lean](../Overlap/Counting.lean) 中的 `fits_count`、`total_matches` |
| 先证明无分母的整数不等式，再用算术平均与几何平均不等式 | [Bound.lean](../Overlap/Bound.lean) 中的 `integral_bound`、`overlap_bound` |
| 每条无向边恰好贡献两个方向，重复共现不重复计数 | [Degree.lean](../Overlap/Degree.lean) 中的 `handshaking`、`degree_eq` |
| 式（1）、稀疏情形 $T\ge(4/3)^m$ 和宽度 $s\ge2$ 时的读取位次下界 | [Consequences.lean](../Overlap/Consequences.lean) 中的 `main_bound`、`many_terms`、`some_many_reads` |
| 单项必须有平均度至少 $d-1$，组内两两检查达到等号 | [Sharp.lean](../Overlap/Sharp.lean) 中的 `one_term_lower`、`one_term_sharp` |
| 直接使用子句语义与无向边数的总定理，以及首页九个开关的例子 | [Overlap.lean](../Overlap.lean) 中的 `overlap`、`nine_switches` |

## 两组渐近下界

设总位数 $N=md$，固定常数 $C>0$ 和自然数 $p$，允许 $T\le C N^p$。[`polynomial_root`](../Overlap/Asymptotics.lean#L14-L19) 证明，若 $m$ 趋于无穷且 $\log N/m\to 0$，那么对任何 $\varepsilon>0$，充分大时所有满足这个上界的正整数 $T$ 都满足 $1-\varepsilon<T^{-1/m}\le1$。下面的两组选参都已证明满足条件。定理中的 `∀ᶠ k in atTop` 表示存在一个阈值，所有超过阈值的 $k$ 都成立。对数取自然对数。

- [正方形分组](../Overlap/Asymptotics.lean#L93-L98)取 $m=d=k$。若每个局部函数至多读 $s\ge2$ 位，则充分大时至少有一项满足 $L_j\ge N^{3/2}/(4(s-1))$。
- [每组有指数多个输入位](../Overlap/Asymptotics.lean#L144-L150)取 $m=k^2$、$d=2^k$。对任意 $\varepsilon>0$，充分大时存在一项满足 $|E_j|\ge (1-\varepsilon)N(d-1)/2$。如果该项的每个局部函数至多读 $s\ge2$ 位，**同一项**还满足以下读取次数下界。

$$
L_j\ge \frac{(\log 2)^2}{4(s-1)} \frac{N^2}{(\log N)^2}.
$$

## 复现

使用 [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) 和 Git。版本由 [lean-toolchain](../lean-toolchain) 指定，[lake-manifest.json](../lake-manifest.json) 固定 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) 和传递依赖。在仓库根目录运行以下命令。第一次运行需要联网获取依赖，使用 Mathlib 二进制缓存可以减少编译时间。

~~~sh
lake exe cache get
lake build
lake env lean verification/Statement.lean
lake env lean --run Audit.lean
~~~

如果 Windows 上的独立 Lean 工具链在 `lake exe cache get` 启动子进程时报找不到文件，下面是本机核过的 PowerShell 缓存获取路径。它使用 Mathlib 自带的缓存入口，只取本项目导入的模块及其依赖。完成后从上面的 `lake build` 继续。

~~~powershell
lake build proofwidgets:release cache
$imports = Get-ChildItem -LiteralPath .\Overlap -Filter '*.lean' |
  Select-String '^import Mathlib\.' |
  ForEach-Object { $_.Line.Split(' ')[1] } |
  Sort-Object -Unique
lake env lean --run .lake/packages/mathlib/Cache/Main.lean --repo=leanprover-community/mathlib4 get @imports
~~~

[Statement.lean](Statement.lean) 打印定理类型和若干公理依赖。[Audit.lean](../Audit.lean) 读取从 `Overlap` 可达的项目模块，将外部依赖单独导入新环境，再调用 `Lean.Environment.replay` 重放项目声明。发现项目自设公理、遗漏的目标、需要跳过的声明或白名单外的公理依赖时，脚本会报错退出。

本次检查覆盖 11 个项目模块、208 个声明，包含 143 个定理声明，其中有 Lean 自动生成的辅助声明。脚本另列出 18 个具名目标。所有项目声明的公理依赖都在 `propext`、`Classical.choice`、`Quot.sound` 之内。未使用 `sorry`、`admit` 或 `native_decide`。

## 结论的边界

- 重放使用同一个 Lean 内核，外部依赖使用已编译的 Lean 和 Mathlib 模块。没有从源码重验整个 Mathlib，也没有用第二套独立内核。
- 验证包括读取位次的有限参数不等式和两组渐近估计。原文关于程序运行时间的讨论和其余三篇笔记未形式化。
- 形式化验证给出从定义和假设到结论的机器检查。数学陈述与原意是否一致、结果是否已有先例，仍需要读者审阅。这里没有给出一般 3-SAT 时间下界。
