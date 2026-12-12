# Subdivided triangle chains and two bouquets at distance two

**QingCaiA** · 13 December 2026 · Developed and formalized with OpenAI Codex

[Lean correspondence](CLAIMS.md) · [Source comparisons](PRIORITY.md) · [Attribution](NOTICE.md)

## 1. Two different changes of scale

In [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2), $g(H,k)$ is the least starting order $N$ for which every $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $\binom n2$ admit a colouring of $E(K_n)$ with these precise multiplicities and no rainbow copy of the fixed simple graph $H$. If there is no such $N$, the value is infinity. Copies are ordinary subgraphs. All edges of the copy must have pairwise different colours, including edges in different blocks. Put

$$
F(k)=\sqrt{k^3/\ln k},\qquad
Q(k)=(k/\ln k)^{1/3},\qquad
S(k)=kQ(k)=(k^4/\ln k)^{1/3}.
$$

A bouquet here consists of cycles of independently prescribed lengths at least three sharing their centre, with all other vertices fresh.

**Theorem A (three cycles).** Take a middle cycle of length $d+e\ge3$, mark two distinct vertices dividing it into arcs of lengths $d,e\ge1$, and attach cycles of lengths $r,s\ge3$, one at each mark. There are no further identifications or edges. Then

$$
g(H,k)=
\begin{cases}
\Theta(S(k)) & d+e=r=s=3,\\
\Theta(F(k)) & \text{otherwise}.
\end{cases}
$$

The exceptional case is the [previous seven-vertex theorem](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0). The other line covers every proper subdivision of that chain. In particular the middle square works with either adjacent or opposite junctions. There is no assumption on parity. The [parameter theorem](Rainbow/Normal.lean) sorts the end lengths and chooses the longer arc first. These operations choose an orientation of the picture. The middle cycle is traversed from the end with the shorter terminal cycle. The two end cycles can be traversed independently.

**Theorem B (one end enlarged).** Give the middle cycle an enumeration $a_0,\ldots,a_{\ell-1}$ with $a_\ell=a_0$. Attach a cycle of length $m$ at $a_p$, where $2\le p<\ell$. At $a_0$ attach any fixed bouquet, including the empty one. Finally add isolated vertices and leaves in any order, with the parent of each leaf any vertex already present. If $\ell\ge4$ or $m\ge4$, there is an integer $D>0$ depending only on the target such that eventually
$$
F(k)/D < g(H,k) \le 801F(k).
$$
Choosing the direction around the cycle ensures $p\ge2$ even for adjacent marks. Theorem B covers the second line of A by taking $m=\max(r,s)$. The new work is the lower bound. The upper bound is the inherited cycle-avoidance bound. Extra petals in B are at the first mark only.

**Theorem C (a two-edge bridge).** Join the centres $v,w$ of two bouquets by $vzw$ with $z$ fresh, and allow the same final forest extensions. Every such graph has the lower obstruction at $\lfloor S(k)/L\rfloor$ for some fixed integer $L>0$. If each bouquet contains at least two triangles, then eventually
$$
 S(k)/L < g(H,k) \le 131S(k).
$$
The upper bound only requires the absence of a feedback vertex set which is an open packing. This is a sufficient obstruction for arbitrary targets. An open packing is a set no two of whose distinct vertices have a common neighbour, in the terminology of [Henning and Slater](https://combinatorialpress.com/article/jcmcc/Volume%20029/vol-029-paper%201.pdf). For the lower bound there is no requirement on the number of triangles. The upper and lower hypotheses are separated in [Bridge](Rainbow/Bridge.lean).

![A triangle chain, two kinds of subdivision, and the bridge with two triangles at each end.](figures.svg)

The [earlier two-bouquet theorem](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Positive.lean) gave the larger order $F$ at distance one and every distance at least three. At distance two it gave $F$ when one end carries just one cycle. Thus changing a bridge length and subdividing a cycle edge can behave very differently. Here $F^2=S^2Q$ and $Q\ge\ln k$ eventually. For any fixed $M\ge0$, the least threshold in the larger class eventually exceeds $M$ times the least threshold in the smaller class. This is [gap](Rainbow/Change.lean), which uses the least orders themselves.

## 2. Local statements used in the proof

The host is a finite set $V$ with a symmetric colouring $c$, with the diagonal ignored. For $T\subseteq V$ write $N_I(v,T)$ for the neighbours in $T$ whose edge to $v$ has colour in $I$. Write $M_I(T)$ for the number of **ordered** pairs of distinct vertices of $T$ coloured in $I$. Abbreviate $N_I(v,V)$ to $N_I(v)$. Bounds on colour classes below are **unordered**. In particular an upper bound $A$ gives $M_{\{i\}}(V)\le2A$.

Fix $h\ge3$. A vertex is **available** in $V$ if for every set of at most $h$ forbidden vertices excluding the vertex itself, every set of at most $h$ forbidden colours and every length $3,\ldots,h$, it is on a rainbow cycle of that length respecting both exclusions. Availability passes to supersets. Let $R$ denote the set of available vertices. A path or cycle in this paper always has distinct vertices except for a cycle's final return.

We state precisely the inherited estimates. They come from the [rooted-cycle paper, Sections 2–4](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/PAPER.md) and the [refined cap estimate, Section 3.1](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md). Their proofs are included in the formal library. The marked return, relocation and two-edge bridge arguments below are given here in full.

1. **No available vertex.** Suppose all classes have size at most $A$, the classes in $I$ have size at most $a\le b$, and $1\le b\le A\le b^2$. If $n=|V|\le b^2$, $n^2a\le b^4$ and $R=\varnothing$, then
   $$
   M_I(V)\le Q_h b^2+T_h A(1+\ln n). \tag{1}
   $$
   Use $\ln 0=0$ for an empty set. The constants are `quadratic (rootRate h)` and `logarithmic (rootRate h)` in [no_roots](Rainbow/Roots.lean). The smaller cap $a$ enters through colours on both endpoint lists. For a colour on $t$ lists there are at most $\min(t^2,2a)$ such ordered pairs. Multiplication by $n$ gives at most $2b^2t$ by splitting at $nt=b^2$. Other parts of the estimate use $b$. It is essential that (1) applies when each failed root has its own missing length and its own forbidden sets.
2. **Peeling.** With global cap $A\le b^2$, one round retaining vertices seeing more than $2h$ colours within a set, excluding a given list of at most $h$ colours, costs at most $5hb$ vertices. With empty list and cap $b$ on $I$, it costs at most $40h^2b^2$ in $M_I$. See [Peel](Rainbow/Peel.lean) and [Return](Rainbow/Return.lean). For the first estimate, the removed vertices see at most $3h$ colours each. In their induced graph a colour incident with $t$ vertices has at most $\min(t^2,2b^2)\le 3bt/2$ ordered pairs. Sum over colours and compare with the number of ordered distinct pairs. For the second estimate charge at most $2hb$ edges per removed vertex, in both directions.
3. **Large star.** If $T$ has no rainbow $\ell$-cycle and
   $$
   (2(\ell-3)+4)s+2(\ell-3)+2<|T|,
   $$
   there is a monochromatic star in $T$ with more than $s$ leaves. This is [big_star](Rainbow/Star.lean) without colour exclusions. It follows by growing a rainbow path under a maximum monochromatic degree bound and counting collisions among possible closing edges.
4. **Long paths.** Put $B(t)=5t^2+6t+12$ and $B_*(h)=B(2h)+h$. For palette $I$ of cap $b$ and global cap $A\le b^2$, two distinct vertices with $I$-degrees exceeding $B_*(h)b$ can be joined by a rainbow path of any prescribed length $3,\ldots,h$ avoiding $h$ specified colours. See [free_bridge](Rainbow/FreeBridge.lean). To cover a further $h$ forbidden vertices delete them before applying this statement. Each endpoint loses at most $h$ neighbours. Length two cannot be substituted into this lemma as two vertices may have identical rows off the pair.

For any $I$, deleting a set $R$ of roots costs at most $2\sum_{v\in R}|N_I(v)|$. The graph on the complement of **all** available roots has no available vertex relative to the complement by monotonicity. Thus we can use (1) there. This observation leaves only the sum of full host degrees of the roots to be estimated.

## 3. A marked cycle when few roots have large degree

Let $p\ge2$, $q\ge1$, $\ell=p+q$, $m\ge3$, $\ell+m\le h$. A doubly marked cycle is a rainbow cycle $f_0\ldots f_\ell=f_0$ with both $f_0$ and $f_p$ available. Our actual goal is weaker. We need $f_0$ available and a rainbow $m$-cycle at $f_p$ avoiding every other vertex and every colour of the first cycle. Call this condition `Joint`. A doubly marked cycle suffices.

Assume no doubly marked cycle exists. Put $D_h=2h+8$ and $C_h=D_h(10h^2+8)$. For every $T\subseteq R$ with $t=|T|>C_hb$, there is $v\in T$ with
$$
 t\,|N_I(v)|\le 4D_h A. \tag{2}
$$

Indeed $T$ contains no rainbow $\ell$-cycle, so the star lemma applies with $s=\lfloor t/D_h\rfloor$. Choose its centre $v$, colour $i$ and leaves $Z_0$. Since $s\ge (10h^2+8)b$, we have $i\notin I$. Peel the leaves $\ell-3$ times with parameter $h$ and empty list. The surviving set $Z$ satisfies
$$
 |Z|\ge s+1-(\ell-3)5hb,\qquad t+2D_hb\le 2D_h|Z|.
$$
For every $y\in N_I(v)$ and $z\in Z$ one must have
$$
 c(y,z)\in\{c(v,y),i\}. \tag{3}
$$
Otherwise start with the two-edge path $v,y,z$. Grow it by $\ell-3$ edges through the successively shallower leaf sets, reserving colour $i$. At each step the colours on the path, the colours from its end to occupied vertices and $i$ exclude at most $2h$ choices. Close back to $v$ in colour $i$. Every position except position 1 is in $T$. In particular position $p$ is available even when the requested marks are opposite in a square. This proves (3), including the case $\ell=3$ where there is no growth step. This is the key modification of the single-triangle peeling argument in the earlier chain proof.

At most $b$ choices of $z$ per $y$ use $c(v,y)$. All pairs using $i$ cost at most $2A$ in total. Hence $|N_I(v)|(|Z|-b)\le2A$, proving (2). Remove $v$ from $T$ only, counting degrees into the unchanged $V$. Summing (2) leaves at most $C_hb$ unpaid roots and a charge at most $4D_h A(1+\ln n)$, using $1/t\le\ln t-\ln(t-1)$ for $t\ge2$. See [Run](Rainbow/Run.lean) and [prune_marks](Rainbow/Marking.lean).

The difficulty is now concentrated on the unpaid roots. At the larger scale $F$, a single full degree can cost as much as $n$. But $n\le b^2$ will hold. It therefore suffices to deal with just **two** large-degree roots.

## 4. Moving a marked vertex

A pair $(y,v)$ is **flexible** if for each length $2,\ldots,h$ and after excluding up to $h$ vertices other than $y,v$ and up to $h$ colours, there is a rainbow path from $y$ to $v$ of that length. This is `Roads`. For $p,q\ge2$ we can form an $\ell$-cycle through $v,y$ with the two prescribed arcs. Find the $p$-path first, then forbid its internal vertices and all its colours while finding the $q$-path. For $q=1$ reserve $c(y,v)$ while finding the $p$-path and close directly, provided this colour was allowed. In either case we may have already excluded sets of sizes at most $h-p-1$ of each type. Reverse the first path to put $v$ at index 0 and $y$ at index $p$. The index and injection checks are in [splice](Rainbow/Circuit.lean) and [Roads.circuit](Rainbow/Roads.lean).

### 4.1. Almost every small-colour neighbour is flexible

Fix $v$ and set $N=N_I(v)$. Call $y\in N$ good if, after excluding $2h$ vertices and $2h$ colours, one can still find $x\in N$ outside the excluded vertices such that $yx,vx$ have different, allowed colours. Only uses with $x\ne y$ will be needed. For $t=2h$, at most
$$
 1+2(t+tb+b)+2tb
$$
members fail. Here are details of the [two-step list argument](Rainbow/Connect.lean). For each failure choose blocking sets $U_y,F_y$ of sizes at most $t$. Declare exceptional the vertices in $U_y$, those with $c(v,x)\in I\cap F_y$, and the neighbours of $y$ in colour $c(v,y)$. This costs at most $t+tb+b$ per vertex. For two distinct failures $x,y$ nonexceptional in both directions, $c(y,x)\ne c(v,x)$ by the exception at $x$. Thus $c(y,x)\in F_y$, and likewise it is in $F_x$. A colour listed at $u$ failures contributes at most $\min(u^2,2A)\le2bu$ ordered pairs. If there are $f$ failures, summing and charging both orientations of every exception gives $f(f-1)\le 2f(t+tb+b)+2bft$.

Peel the good set $h$ times with parameter $2h$. From any survivor start a path of the desired length minus two toward shallower layers. At each step forbid the old vertices, the current path vertices, the old colours and path colours. The vertex and colour exclusions have sizes at most $2h$ each, while the current vertex sees more than $4h$ colours in the next layer. The path stays inside $N$, hence avoids $v$. Finish with the two-step property, including the current vertex among the exclusions for the intermediate point. The total loss is at most $L_h b$ where
$$
 L_h=1+2(4h+1)+4h+10h^2 .
$$
In particular the set of survivors works for **every** length and every later choice of exclusions. See [many_roads](Rainbow/Roads.lean).

### 4.2. The relocation lemma

Put
$$
 W_h=5B(2h)+B_*(h)+11h+2L_h+32 .
$$
Suppose $v,w$ are distinct, with both $I$-degrees greater than $W_h b$. If $(v,w)$ is not flexible, then for each $3\le j\le h-1$ there is a rainbow $j$-cycle in $V\setminus\{v\}$ starting at $w$ whose last vertex $y$ before returning to $w$ is flexible toward $v$.

**Proof.** Only length two can fail, by the long-path estimate after deleting the forbidden vertices. Thus there exist fixed sets $U,F'$ of at most $h$ vertices and colours such that for all $y\in N_I(v)\setminus(U\cup\{w\})$,
$$
 c(v,y),c(w,y)\notin F' \ \Longrightarrow\ c(v,y)=c(w,y). \tag{4}
$$
Let $Y,Z$ be the flexible sets of Section 4.1 at $v,w$. If $y\in Y\cap Z$, take a $(j-1)$-path from $y$ to $w$ avoiding $v$ and $c(w,y)$, and close with that edge.

Otherwise discard from $Y$ the at most $h+1$ excluded vertices and at most $hb$ vertices with $c(v,y)\in F'$. Where $c(w,y)\notin F'$, (4) puts $y$ in $N_I(w)\setminus Z$, costing at most $L_hb$. Therefore some $i\in F'$ has $c(w,y)=i$ on a set $Y_0$ of more than $8b$ remaining vertices. Indeed, if all its fibres were smaller or equal, then $|N_I(v)|\le 2L_h b + h+1+hb+8hb$, contradicting the choice of $W_h$. This argument also works when $F'$ is empty.

We give the [constant-colour case](Rainbow/Escape.lean) explicitly since a single edge colour at $w$ may use far more than $b$ edges. Work in $V\setminus\{v\}$. Apply the [terminal-neighbour estimate](Rainbow/FreeBridge.lean) to $w$ with cap $5b$ and parameter $2h$. Its $I$-degree still exceeds $5B(2h)b$. Start with neighbours satisfying the two-step condition with exclusions of size $2h$, and peel $\max(j-4,0)$ times at parameter $2h$. There is a surviving set $P$ of more than $16b$ vertices. In detail the two-step loss from the preceding list estimate with $b$ replaced by $5b$, plus at most $(2h)5(2h)(5b)$ from peeling, leaves more than $4(5b)+4$ by the formula for $B$.

Choose a pair $y\in Y_0,z\in P$. Exclude $z=y$ and $c(w,z)=i$ at cost at most $1+b$ per row, since $c(w,z)\in I$. Exclude $c(y,z)=c(w,z)$ at cost at most $b$ per column. Exclude $c(y,z)=i$ at cost at most $2A$ over the entire rectangle. Their sum is strictly below $|Y_0||P|$ by $A\le b^2$ and the two strict size bounds. For $j=3$, the surviving pair gives the triangle immediately. For $j\ge4$ start with $y,z$, take $j-4$ steps through the shallower layers and complete in two steps to $w$. Reserve colour $i$ throughout. The exclusion counts fit as in Section 4.1. Close using $wy$. Reverse the path from $y$ to $w$ to get the promised ordering. This proves [shift](Rainbow/Shift.lean).

### 4.3. Using the lemma in both directions

Let $v,w$ now also be available. For $\ell=p+q$, the target `Joint` follows whenever $\ell\ge4$ or $m\ge4$.

* If the pair is flexible, construct the middle cycle using the two arcs, reserving the direct edge if $q=1$. Availability at its two marks suffices.
* If $q=1$ and $p\ge3$, the long-path estimate alone supplies the $p$-path avoiding $c(v,w)$. Again both marks are available.
* If flexibility fails and $p,q\ge2$, shift with $j=m$. The resulting cycle through $w,y$ will be the terminal cycle. Use flexibility from $y$ to $v$ to construct the middle cycle with both arcs of lengths at least two, excluding all vertices except $y$ and all colours of the terminal cycle. This leaves $v$ available.
* In the remaining case $p=2,q=1$, the middle cycle must be a triangle and $m\ge4$. Shift with $j=3$. **Keep this triangle as the middle cycle.** Its positions 0 and 2 are $w,y$. Use flexibility from $y$ to $v$ for two paths of lengths $m-2$ and 2, forming the terminal cycle. This time $w$ remains available.

In both relocation cases $m+p+q\le h$ suffices for all exclusions. No direct edge from the flexible vertex to its destination is required in these cases. For two triangles the final decomposition into lengths at least two is impossible. Treating this as a failure of a proof alone would be insufficient. The matching smaller order for the seven-vertex graph gives the actual boundary. See [relocate and rich](Rainbow/Join.lean).

## 5. Finite forcing and the large threshold

Take $1\le b\le A\le b^2$, $n^2\le b^3$, cap $A$ globally and cap $b$ on $I$. Under the length hypotheses of Section 4.3, `Joint` holds if
$$
 M_I(V)>[Q_h+2(C_hW_h+1)]b^2+
 [T_h+8D_h]A(1+\ln n). \tag{5}
$$
For if it fails, no doubly marked cycle exists. Equation (1) on $V\setminus R$ applies with $a=b$ since $n^2 b\le b^4$ and $n\le b^2$. Charge the roots as in Section 3. Among the at most $C_h b$ unpaid roots, at most one has degree greater than $W_hb$ by Section 4.3. Their total degree is therefore at most $C_h W_h b^2+n$. Double the degree charges and add (1) to contradict (5). This is [mark](Rainbow/Marking.lean). The assumptions concern actual colour caps and mass. There is no minimum colour degree or uniformity assumption on the remainder.

For clarity write the two coefficients in (5) as $R_h,T'_h$. Let $R'=R_h+40h^3$, $P=18R'+1$, $D=24P(3T'_h+1)$. At $n=\lfloor F(k)/D\rfloor$ take $\lfloor k/2\rfloor$ labels with $b=\lfloor k/P\rfloor$ edges each. Divide the remaining edges among the remaining labels with counts differing by at most one. All counts are nonnegative for large $k$ as $n\ge 2k$. Put $A=\lfloor n^2/k\rfloor+1$. The [integer budget lemma](Rainbow/Budget.lean) gives
$$
 1\le b\le A\le b^2,\qquad n^2\le b^3,\qquad
 R'b^2 + T'_h A(1+\ln n) < \lfloor k/2\rfloor b.
$$
For example $k\le2Pb$ eventually, $A\le2k^2/(D^2\ln k)$ and $\ln n\le2\ln k$. The quadratic term costs at most $kb/18$ and the logarithmic term at most $12PT'_h kb/D^2$. The bound $n^2\le b^3$ follows from $\ln k\to\infty$.

This is one fixed realizable vector. In every realization peel $h$ rounds with parameter $h$ and empty list. The ordered mass initially equals twice the sum of the small quotas, and the loss is at most $40h^3b^2$. The remaining set meets (5). The same vector works for every allowed choice of the three lengths made after seeing the colouring. See [vector](Rainbow/Vectors.lean).

Set $h=2|V(H)|+3$. Use the marked cycle and its terminal ring first, reindexing the latter to start at the shared vertex. Each new petal at the available mark excludes the images of the other occupied vertices and the colours of all occupied edges. A cycle of length $j$ adds $j-1$ vertices and $j$ edges, so twice the vertex count bounds the edge count. All calls to availability fit. A new leaf can now be added by moving out one layer. A parent in the deeper layer sees more than $2h$ colours in the next, so avoiding the used colours and the colours to occupied vertices leaves a choice. For a new isolated vertex use any surviving point to find a fresh neighbour. [Rims](Rainbow/Rims.lean) and [Fringe](Rainbow/Fringe.lean) implement these steps with both injections preserved.

The vector at this one order rules out every starting order at most $\lfloor F/D\rfloor$. The [inherited upper construction](Rainbow/Upper.lean) realizes every quota vector at every $n\ge800F$ by recursive monochromatic cuts. A cycle either lies entirely in one part or uses at least two edges of the same cut colour. Thus the set of starting orders is nonempty and its least member is at most $\lceil800F\rceil\le801F$ eventually. This proves Theorem B, hence the new line in A. No monotonicity of feasibility at individual orders is assumed.

## 6. Why the two-edge bridge is different

Two available roots are enough to handle a single edge. For paths of length at least three, the earlier long-path estimate separates the first and last choices. With two edges the very same intermediate vertex must distinguish the two rows. At scale $S$ we can force this distinction with the two existing palettes, without first finding a triangle.

### 6.1. An incidence certificate

Use palette $I$ of cap $b$ and palette $J$ of cap $a$. The following are the explicit hypotheses of [span](Rainbow/Parallel.lean). The auxiliary integer $u$ here is the small palette's estimation scale.
$$
\begin{gathered}
 1\le a\le\min(b,u),\quad
 \max(b,u,n)\le A\le\min(b^2,u^2),\\
 n^2b\le b^4,\quad n^2a\le u^4,\quad u^2\le4ba,\quad an\le b^2,\quad
 A(1+\ln n)\le ba .
\end{gathered}
$$
With $K_h=4Q_h+T_h+3000$, suppose
$$
 M_I(V)>K_h b^2,\qquad M_J(V)>K_h ba. \tag{6}
$$

Apply (1) on $V\setminus R$ for $I$ with both cap parameters $b$ and for $J$ with actual cap $a$ and auxiliary scale $u$. The two masses there are bounded by $(4Q_h+T_h)b^2$ and $(4Q_h+T_h)ba$, respectively. If $|R|\le2a$, deleting the roots would lose at most $4an\le4b^2$ in the first mass. This contradicts (6). The second bound guarantees a $J$-edge $vy$ with $v\in R$. At most $a$ neighbours of $y$ have colour $c(v,y)$ to $y$. As $|R|>2a\ge a+1$, choose $w\in R$ different from $y$ and outside this colour neighbourhood. Then $w\ne v$ by symmetry and $vyw$ gives the required rainbow path between available roots.

The two inequalities have separate jobs. The first only needs to give more than $a+1$ roots. The second need only leave one incidence. Neither endpoint must be selected in advance. The estimate involves no assumption that vertices in $R$ lack rainbow triangles, and makes no use of the earlier fork-forcing argument.

### 6.2. The same realizable vector supports both conclusions

Use the [previous integer parameters](Rainbow/Parameters.lean) with
$$
 H_0=K_h+160h^3,\qquad P=8(H_0+1),\qquad L=16P^2.
$$
Set $n=\lfloor S/L\rfloor$, $b=\lfloor k/P\rfloor$, $a=\lceil Q^2\ln k\rceil$, $u=\lfloor\sqrt{ba}\rfloor+1$, $A=\lfloor n^2/k\rfloor+1$. The parameter lemma gives the incidence certificate's size hypotheses, $2k\le n$ and $H_0b<\lfloor k/4\rfloor$ eventually. The trade-off is transparent from $Q^3\ln k=k$. We have $aQ\le2k$, $4n\le bQ$ and $k\le2Pb$. The choice of $L$ gives $an\le b^2$, while $Q^2\le a$ gives $n^2\le b^2a$. For the logarithmic budget use $Ak\le2n^2$, $n\le k^2$ and $4n\le bQ$ to obtain $Ak(1+\ln n)\le b^2a$ for large $k$. These estimates leave room for integer rounding.

Take $\lfloor k/4\rfloor$ labels of quota $a$ and $\lfloor k/2\rfloor-\lfloor k/4\rfloor$ of quota $b$. Split the remainder as evenly as possible among the other labels, as in [distribute_two](Rainbow/Quotas.lean). In $h$ peeling rounds the first mass loses at most $40h^3b^2$, the second at most $40h^3u^2\le160h^3ba$. Both inequalities of (6) hold on the final set. All size conditions pass to the smaller set. This same vector also meets the hypothesis of the earlier `force_fork`. [together](Rainbow/Forcing.lean) records the two conclusions for each realization. The two witnesses need not be disjoint or jointly rainbow.

Place the path first and forbid its two colours whenever extending a petal. Attach petals at either endpoint in any order, then add the forest as in Section 5. The earlier [stem placement lemma](Rainbow/Stem.lean) applies directly once the available endpoints are obtained. This proves [bridge_lower](Rainbow/Bridge.lean).

### 6.3. Open packings and a sharp obstruction

Here we use the exact realization in the [earlier upper construction](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md#2-paying-for-the-cross-edges). At every $n\ge130S$ for large $k$, its [allocation lemma](Rainbow/PacketPlan.lean) gives $x+t=n$, a cut plan with counts $f_i$ on $x$ vertices, nonnegative integers $g_i$ summing to $x$ and a label $j$ such that
$$
 e_i=f_i+t g_i+\mathbf 1_{i=j}\binom t2 .
$$
Use the cut plan on $X$, take $Y$ of size $t$ monochromatic in colour $j$, and colour the row from each vertex of $X$ to $Y$ in one colour, using exactly $g_i$ rows of colour $i$. The cost formula is unchanged. In particular **every** vertex of the host, even one inside $Y$, sees all other members of $Y$ identically. This last fact follows directly from monochromaticity. The earlier abstract partition lemma retained only the condition for vertices outside $Y$. The [strengthened realization](Rainbow/ModuleColor.lean) exposes the internal condition too.

In any rainbow copy the preimage $R$ of $Y$ meets every cycle, since $X$ has no rainbow cycle. No vertex of the target has two distinct neighbours in $R$, since the incident edges would then have equal colours. Thus $R$ is an open packing meeting every cycle. This proves [uniform](Rainbow/Block.lean) for arbitrary targets, and gives an eventual threshold at most $131S$ for any graph failing the condition. This is a one-way criterion. More information about the colouring might yield additional necessary conditions.

If two triangles meet only at $v$, then any such $R$ must contain $v$. Indeed if $v$ were outside $R$, it would have a neighbour in $R$ on each triangle. Thus in Theorem C both centres belong to $R$. Their common neighbour $z$ is forbidden regardless of which side contains it. Combining this with the lower obstruction proves Theorem C.

**An eleven-vertex check.** Take the path $0,1,2$ and the triangles $(0,3,4),(0,5,6),(2,7,8),(2,9,10)$. This graph has fourteen edges. The previous `SplitOne` test is satisfied by $R=\{0,1,2\}$, since the two induced graphs are a path and a matching and every outside vertex has just one neighbour in $R$. It contains no copy of the seven-vertex triangle chain. The two adjacent degree-four vertices of that chain would have to map to the only vertices of degree at least four, namely the nonadjacent pair $0,2$. Yet it fails the new test and has order $S$. See [Eleven](Rainbow/Eleven.lean). In particular neither failure of the old test nor containment of that chain is required for this order.

## 7. Scope and checks

Both exact families have degeneracy two. For a nonempty induced subgraph, peel terminal leaves first if present. In the last petal contributing a fresh vertex, that vertex has at most the two neighbours on its own cycle once later attachments are gone. If no petal contributes, the base cycle or two-edge path suffices. A cycle witnesses the lower bound on degeneracy. [Degree](Rainbow/Degree.lean) uses this argument with arbitrary label sets. For the bridge theorem the cycle follows even from failure of the open packing test, since an acyclic graph can use the empty set.

A central triangle with one additional triangle at each of two distinct vertices is the exceptional pattern of A. A single terminal ring of length at least four changes the order even when the other two triangles remain. By contrast, extra petals at a previously occupied centre of the seven-vertex example were already handled in the earlier chain theorem. Containment only gives an upper bound for a larger forbidden graph. It does not provide the large lower bound in B or the smaller lower bound in C.

Three parts of the proof have interfaces that do not mention prescribed histograms. First, a return through a peeled star can preserve positions on a cycle, even when the initial crossing edge has an endpoint outside the desired set. Second, a failure of a short path gives common blocking sets. Their colour fibres can be tested on an entire rectangle, so that the place of attachment is chosen after seeing which fibre survives. Third, in the two-palette argument one may separate the cost of having many roots from the cost of a single distinguishing incidence. The finite statements [cheap](Rainbow/Run.lean#L71), [shift](Rainbow/Shift.lean#L47) and [span](Rainbow/Parallel.lean#L54) specify the hypotheses to check before applying these ideas to a different rainbow embedding problem. No external conjecture is assumed or settled by this observation.

The arguments leave open unrestricted chains with four or more successive distinct junctions, arbitrary decorations at both marks of the middle cycle, the remaining two-edge bouquet cases without the obstruction, and a classification of all graphs of degeneracy two. No equivalence with a splitting condition, finite list of possible orders or optimal leading constant is asserted.

[Proof index](CLAIMS.md) · [Verification](verification/check.txt) · [Literature review](PRIORITY.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
