# 三环链、花束间距与开填充集的逐项查新

研究版本日期为 2026 年 12 月 13 日，北京时间。对照对象是固定图、逐色精确边数、全部充分大阶数上的最小起点。检索分为选题前的范围核对和证明后的逐项复核。

**判断。** 本次没有检出外部工作在同一量词下证明三环链按是否全部为三角形的分界、距离二双花束的这组上下界，或这两组精确定理的 Lean 版本。全三角形情形、长路径工具、旧配额向量和上界构造均有公开先例。新的开填充集条件是对旧构造直接读出的必要性质。数学结果、组合证明、形式化三者的全球首次均未确认。材料未经独立同行评审。

## 1. 问题公开时间及范围

- [Jun Yan 在 Warwick Combinatorics Seminar 的报告](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)封面日期是 2023 年 5 月 19 日。第 30–31 页提出求四边形、所有退化度二图阈值阶等问题。报告日期不能确定文件首次上网日期，未见当时单列本文的两个图族。
- [Zhuo Wu 与 Jun Yan 的预印本](https://arxiv.org/abs/2309.05606)于 2023 年 9 月 11 日提交。[第 2 页定义 1.3、引理 1.4、问题 1.5 和定理 1.9](https://arxiv.org/pdf/2309.05606v1#page=2)分别给出一般阈值、子图单调性、原问题和退化度二的一般界。核对过的量词是每个 $n\ge N$ 和每个非负整数向量各有一种染色，颜色有编号，零配额允许，禁普通彩虹子图。一般上界和下界分别为 $O_H(\sqrt{k^3/\ln k})$ 与 $\Omega_H(k)$。原文第 4 节使用分割、预留小团和分阶段分配。该上界可以直接用于本文退化度二的图，无法由此推出对数修正阶的上界或两种匹配下界。
- [Gyárfás、Pálvölgyi、Patkós、Wales，2019-03-11](https://arxiv.org/abs/1903.04380)及 [Feffer、Fu、Yan，2019-10-30](https://arxiv.org/abs/1910.13623)的起点是 Gallai 染色颜色分布。[Yan 单作稿，2023-03-19](https://arxiv.org/abs/2303.10748)在 2023 年 9 月 12 日撤回，转入合著稿。本文没有将三角形问题的历史用作某个具体环链问题的公开年限。

## 2. 最接近的直接先例

以下为同一发布者 QingCaiA 的公开资料。日期为北京时间，各链接固定版本。核对了原声明而非仅按项目题目推断。

### 12 月 13 日的两个直接基线

1. [多环仙人掌，6e25c99](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Positive.lean) 的 `two_cycles` 允许两个环用任意长度路径连接。`end_order` 允许两端各有任意花束，但排除了距离二。`single_order` 在距离二允许一端只挂一个环。`garden_order` 覆盖以长路径替换森林边再在原顶点挂花束的情形。把三环链的两个割点视为森林中的点会遗失它们之间的第二条弧。把较小禁图的下界传给较大禁图也不符合引理 1.4 的方向。
2. 同一基线的 [FreeBridge](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/FreeBridge.lean) 已有指定两端、长度至少三、带禁色的路径。[Twins](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Twins.lean) 在两端颜色行相同时，已经用过把连接点移到一个有用邻点的思想。本次不能把“移动割点”这一大意当作首次提出。新引理 [shift](Rainbow/Shift.lean#L47) 处理有禁点禁色的两步路失败，保留所有长度的后续路径选择，并处理一整列常色可能很大的情况。[relocate](Rainbow/Join.lean#L18) 允许先得到的环分别充当中环和末环。
3. [七点链，c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Results.lean) 已得到三个三角形依次共点的 $S=(k^4/\ln k)^{1/3}$ 阶，允许在指定割点继续挂环及附树。其 [longer](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Separation.lean) 给长三角形链统一上界。原 [PAPER 第 7 节](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md) 保留中环细分问题。本文 [exceptional](Rainbow/Normal.lean#L74) 只做旧图重标号。新分支是任一环变长后全部回到 $F=\sqrt{k^3/\ln k}$ 阶，包含另一端任意花束的加强。
4. 先前 [ModuleColor](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/ModuleColor.lean) 实际构造的内团已经单色。因此 [Screen](Rainbow/Block.lean#L15) 所需的全体顶点条件直接来自原构造，不需要改进其整数分配。[SplitOne](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/SplitOne.lean) 本身只约束外侧顶点。本文 11 点例子通过旧测试且不含七点链。两组配额的数值与原文一致，新 [span](Rainbow/Parallel.lean#L54) 用根数和单次小色关联强迫两端都可继续挂环的两步路。原 `Fork` 只直接保证一个可继续挂环的根。

### 其他相关工作

| 公开时间与项目 | 核对到的范围与区别 |
|---|---|
| 12 月 12 日 [含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749)、[蝴蝶图](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[固定风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 伪森林每分量至多一个环，风车使用一个公共中心。本文沿用剥离、短表、分层计数及附树方法。两种结论都要求两个区分开的连接点 |
| 12 月 12 日 [两森林划分](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[九点障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 无 Split 的线性保证与小阶障碍是较早的结构信息。没有从存在 Split 推断任何匹配下界 |
| 12 月 13 日 [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[五点 2-树](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)、[书图粘合](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 多页书和路径平方沿边共用三角形，或在书脊端点粘合。中环两点分别挂环的共享方式不同 |
| 12 月 13 日 [有序划分](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)、[全邻点障碍](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)、[一般 2-树](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e) | 已有满足 Split 或有序条件仍为线性阶的例子，2-树的线性判据和若干 $k^{5/4}$ 阶族。本文没有把边数上限、全邻点或增长阶清单当作穷尽判据 |
| 12 月 13 日 [非相邻端点的多条二步路](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)、[短路径的联合限制](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102) | 前者区分同端点三条和四条路径。后者在 $k^{4/3}$ 尺度对 $s$ 个端点的边不交短路给出 $2s-1$ 上界及一重细分应用。本题关键是两条弧嵌入后还须保留接环能力，或只需一条二步路但两个端点都须可用 |
| 12 月 13 日 [均衡染色中的书](https://github.com/QingCaiA/balanced-rainbow-books/tree/3b2e65e496abbeb6fe98450160615b8290c0079c) | 局部均衡染色的假设与完全图逐色指定边数不同。本文没有使用其跨题结论 |

## 3. 可能产生等价推论的外部文献

- 开填充集一词采用 [Henning 与 Slater，1999，JCMCC 29，3–16](https://combinatorialpress.com/article/jcmcc/Volume%20029/vol-029-paper%201.pdf)，亦参照 [Shalu 与 Kirubakaran，2024-06-11](https://arxiv.org/abs/2406.06982)。本文要求该集还与每个环相交。[独立反馈顶点集，2017](https://drops.dagstuhl.de/storage/00lipics/lipics-vol092-isaac2017/LIPIcs.ISAAC.2017.16/LIPIcs.ISAAC.2017.16.pdf) 要求删去的是独立集。两种限制分别关乎共同邻点与直接相邻。检索中未见这些参数已经给出本配额阈值。
- [Maezawa 与 Saito，2025-02-02](https://arxiv.org/pdf/2502.00667#page=5) 研究当实际用色数充分多时的彩虹禁图蕴含关系。核对定理 2、4 和非包含例子，未发现把单圈或风车下界直接传到本文带指定割点图族的充分定理。逐色配额允许许多标签取零，应用此类结果还必须核对实际用色数。
- [Liu、Lu、Luo，2024-11-13](https://arxiv.org/abs/2411.08475) 的反 Ramsey 数控制实际用色总数。[Chen 与 Ning，2023-02-02](https://arxiv.org/abs/2302.00851) 以颜色度研究共享顶点或边的三角形。[Chen 与 Li，2026-12-01](https://arxiv.org/abs/2612.12595) 处理指定长度的顶点不交奇环及最小颜色度。本文需要逐色重数、指定交点及跨环全局异色，也允许偶环。
- [Böttcher、Kohayakawa、Procacci，2010-07-21](https://arxiv.org/abs/1007.3767) 和 [Sudakov、Volec，2015-04-23，定理 7](https://arxiv.org/pdf/1504.06176#page=3) 涉及全局有界重色下的彩虹嵌入。固定图补孤立点后，其相应的全局重数保证是宿主阶数的线性量级。本题允许最大类到 $n^2/k$ 附近，利用一组或两组更小的配额。

## 4. Lean 对照与检索限制

直接从 GitHub 官方接口核对 Google DeepMind [formal-papers-2023 固定版本](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)的 [Defs.lean 第 317 行](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean#L317)、[一般线性下界](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/MinDegreeThree.lean#L377)、[退化度二上界](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408)和[三角形阶](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean#L758)。该项目采用扩展自然数取下确界。本文在有限分支直接证明存在最小自然数起点，没有将该项目作为依赖，也没有声称这两种接口的等价已在不同工具链间形式化。

检索覆盖网页、arXiv 文献及全文、GitHub 公开源码、参考文献与被引元数据。代表性词组包括 `2309.05606`、`colour distribution sequence`、`G-sequence`、`prescribed colour class sizes`、`multiplicities`、`rainbow H-free`、`g(H,k)`、`triangular snake`、`subdivision`、`cactus`、`cycle chain`、`bowtie`、`dumbbell`、`windmill`、`friendship graph`、`open packing`、`feedback vertex set`、`rainbow preorder`、`globally bounded` 以及指数、对数因子、英美拼写和中文对应词。逐项对照上界、两类下界、11 点反例、标记路径和已有形式化。

GitHub 代码索引曾返回 403。降频重试时包括 `rainbowColorThreshold` 在内多条 Lean 查询仍为零，而直接读取的母文代码明确含该名称。故不采信这些空结果。TeX、Coq、Isabelle 关键词检索同样有限。[OpenAlex 母文记录](https://openalex.org/W4386655748)的被引计数字段为零，按引用关系取列表及 Semantic Scholar 查询返回 429。[OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2309.05606)返回空列表。Crossref 按题名的前八项和 Zenodo 精确短语查询未给出可用的新先例。不能由此推断实际无人引用。未穷尽学位论文、付费全文、近期未索引工作、其他语言或未公开手稿。
