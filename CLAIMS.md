# 数学结论与形式声明对照

[论文](PAPER.md) · [中文概要](README.zh-CN.md) · [逐项公理与内核记录](verification/check.txt)

除注明以外，新声明位于 `Rainbow.Corridor`。源码索引指向本次发布的相对文件。每个结论均可在 [Audit.lean](Audit.lean) 中按全名检索。结论中的“充分大”是自然数滤子 `∀ᶠ k in atTop`，没有选取子序列。

## 输入与量词

| 数学对象 | 源码和核验要点 |
|---|---|
| 宿主染色和直方图 | [pairs、mass、Caps](Rainbow/Basic.lean) 按有序不同点对计数。[Matches](Rainbow/Simultaneous.lean) 要求对称和每色有序质量等于配额的两倍。对角线没有约束 |
| 一般禁图 | [Graph.Copy](Rainbow/Graph.lean#L17) 在给定的有限顶点集上单射，比较整份副本中任意两条边，允许交换端点。[Graph.Universal](Rainbow/Graph.lean#L22) 量化起点后的所有阶数和所有有编号的非负配额 |
| 大阶 $F$ | [Large](Rainbow/Change.lean#L15) 给出正整数除数、存在最小起点、严格下界和非严格上界。$F$ 为 [scale](Rainbow/Budget.lean) |
| 对数修正阶 $S$ | [ChainRate.Order](Rainbow/Results.lean#L36) 使用同一最小起点定义。[formula](Rainbow/Scale.lean) 将 `rate` 写成 $(k^4/\ln k)^{1/3}$ |
| 方向与重标号 | [Covers、Oriented](Rainbow/EmbedGraph.lean) 记录每条无向边的一个方向。[copy_iff、universal_iff](Rainbow/Graph.lean#L27) 给出双向转换 |
| 根与路径 | [RootSupply](Rainbow/Root.lean) 允许逐次禁点禁色。[Circuit、Joint、Double、Roads](Rainbow/Circuit.lean#L11) 分别表示带枚举的彩虹环、第二标记处可接一环、两标记都能继续接环以及可反复使用的定长路径条件 |

## 主结果

| 论文位置 | 声明 | 准确范围 |
|---|---|---|
| A | [classification](Rainbow/Normal.lean#L96) | 两段弧长 $d,e\ge1$，中环长 $d+e\ge3$，两端环长 $r,s\ge3$。直接按长度给出顶点数与两种增长阶的分支 |
| A 的输入和旧分支 | [nodes、adj](Rainbow/Normal.lean#L16) · [realize](Rainbow/Normal.lean#L31) · [exceptional](Rainbow/Normal.lean#L74) | 构造取 $p=\max(d,e)$ 及 $m=\max(r,s)$，以此固定定向。全三角形分支通过具体重标号调用前作 |
| B | [family_order](Rainbow/Change.lean#L48) · [Family](Rainbow/Rims.lean#L31) | 任意类型上的有限标号集。中环长 $\ell$，在位置 $p\in[2,\ell-1]$ 加一个 $m$ 环，在位置 0 加固定多个环。条件是 $\ell\ge4$ 或 $m\ge4$。最后可逐步增加孤立点和叶子 |
| A、B 与 C 的比较 | [gap](Rainbow/Change.lean#L75) | 任取已证 `Large` 与 `ChainRate.Order` 的两图和固定实数 $M\ge0$，对充分大的同一 $k$ 比较两图最小起点 |
| C 的下界 | [Bridge](Rainbow/Bridge.lean#L17) · [bridge_lower](Rainbow/Bridge.lean#L41) | 两边路径两端任意花束及最终森林扩张。给出可实现向量，证明每个实现都含目标。空花束也允许，下界本身不主张有限性 |
| C 的上界 | [Screen](Rainbow/Block.lean#L15) · [uniform](Rainbow/Block.lean#L38) · [screen_upper](Rainbow/Bridge.lean#L34) | 同一次配额实现适用于所有目标。每个彩虹目标有一个与每个环相交的开填充集。不存在该集合则有统一上界 |
| C 的匹配阶 | [bridge_order](Rainbow/Bridge.lean#L53) · [two_hubs](Rainbow/Bridge.lean#L66) | 桥族且无 `Screen` 时匹配。一个可直接检查的充分条件是有两个各属于两片只共该点三角形的点，且两点有共同邻点 |
| 11 点反例 | [build](Rainbow/Eleven.lean#L45) · [separation](Rainbow/Eleven.lean#L95) | 14 条边。满足 `Graph.SplitOne`，不含旧七点链，不满足 `Screen`，阈值为 $S$ 阶 |
| 退化度 | [Family.degree_two](Rainbow/Degree.lean#L140) · [Bridge.degree_two](Rainbow/Degree.lean#L155) | 前者覆盖整个 `Family`。后者要求桥族且无 `Screen`。证明存在最小度至少二的诱导子图，且每个非空诱导子图都有度至多二的点 |

这里的开填充集对应 open packing。它要求任意顶点在该集合内至多有一个邻点。

## 核心引理与依赖

| 论文位置 | 本轮证明 | 用到的旧结果 |
|---|---|---|
| 第 3 节 | [run_home、force_corner、cheap](Rainbow/Run.lean#L12) · [prune_marks](Rainbow/Marking.lean#L15) | [大星](Rainbow/Star.lean)、[分层回路](Rainbow/Return.lean)、[对数递增](Rainbow/Harmonic.lean) |
| 第 4.1 节 | [splice](Rainbow/Circuit.lean#L47) · [Roads.circuit、many_roads](Rainbow/Roads.lean#L30) | [两步例外](Rainbow/Connect.lean) 和 [Peel](Rainbow/Peel.lean) |
| 第 4.2 节 | [blocked、shift](Rainbow/Shift.lean#L23) · [escape](Rainbow/Escape.lean#L16) | [带禁色长路径](Rainbow/FreeBridge.lean) 和 [矩形计数](Rainbow/Collision.lean) |
| 第 4.3 节 | [relocate、rich](Rainbow/Join.lean#L18) | [rotate_root](Rainbow/Rotate.lean) |
| 第 5 节 | [mark](Rainbow/Marking.lean#L42) · [vector](Rainbow/Vectors.lean#L12) | [no_roots](Rainbow/Roots.lean)、[eventual_strong](Rainbow/Budget.lean)、[layer_mass](Rainbow/Embed.lean) |
| 第 5 节 | [base_place、Rims.place](Rainbow/Rims.lean#L70) · [Family.place](Rainbow/Change.lean#L33) | [挂环](Rainbow/Bouquet.lean)、[附树](Rainbow/Fringe.lean)、[通用上界](Rainbow/Threshold.lean) |
| 第 6.1、6.2 节 | [incident、span](Rainbow/Parallel.lean#L18) · [ChainRate.together](Rainbow/Forcing.lean#L21) | [原整数参数](Rainbow/Parameters.lean)、[两组配额](Rainbow/Quotas.lean)、[原 fork](Rainbow/TwoPalettes.lean)、[两端花束嵌入](Rainbow/Stem.lean) |
| 第 6.3 节 | [twins_realize](Rainbow/ModuleColor.lean#L137) · [pullback](Rainbow/Block.lean#L20) · [obstruct](Rainbow/Block.lean#L76) | [原整包上界](Rainbow/PacketPlan.lean) 和 [单侧无环](Rainbow/SplitOne.lean) |

独立核验不依赖算例。`together` 指同一配额向量的每一种实现都满足两个存在命题，两份见证可以重叠。未证明两个见证的不交并全体彩虹。
