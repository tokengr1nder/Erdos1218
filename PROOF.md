# A countable triple colouring for Erdős 1218

**Theorem.** Assume GCH. Write $\mu=\aleph_\omega$,
$\theta=\mu^+$, $\beta=\omega_{\omega+1}$ and $\lambda=\aleph_\beta$.
Then

$$
\lambda^+\nrightarrow(\lambda,4,4,\ldots)^3.
$$

We construct a colouring of increasing triples of ordinals below
$\lambda^+$ by natural numbers. We rule out a monochromatic four-set
in any positive colour and a zero set of size $\lambda$.
[Ordered](Erdos1218Proof.lean#L82) converts exactly these two facts to the
[official partition relation](https://github.com/google-deepmind/formal-conjectures/blob/4bcb7e30d5b49d8d753a7b5048cf07170bf4c728/FormalConjectures/ErdosProblems/1218.lean#L93).
The [last declaration](Erdos1218Proof.lean#L2915) proves the theorem under GCH.

The main difficulty is that $\theta$ can have bounded subsets of size
$\mu$, larger than every $\kappa_j=\aleph_j$ for $j<\omega$. We will
need a test that covers an **entire interval** of labels in a row.
We describe the label at a point by an ordinal cost below
$\omega^\omega$, taken from an ordered tree. Cutting
several trees at the same point gives a function that disagrees with
many older ones throughout a final interval below that point.

## 1. Two graphs on labels

Identify cardinals with their initial ordinals. Here $\theta$ is
regular, $\operatorname{cf}\lambda=\theta<\lambda$, and $\lambda$ is
a strong limit. The cofinality follows by continuity of the aleph
function at $\beta$, whose cofinality is $\theta$. GCH at cardinals
below $\lambda$ gives the strong limit property since $\beta$ is a
limit. Also $2^\mu=\theta$, so $\theta^\mu=\theta$.

We construct two functions with natural number values.

1. A symmetric function $p$ on $\theta\times\theta$ vanishes on the
   diagonal, has no positive monochromatic triangle and has no zero set of size
   $\theta$.
2. A function $G(a,r,b,s)$ compares vertices $(a,r)$ and $(b,s)$ of
   $\theta\times\theta$. It is positive only for $a<b$. There is no
   triple of vertices with all three forward comparisons of one
   positive colour. It has the following **interval property**.
   For any $a<\theta$ and $u\colon\theta\to\theta$ with $u(l)\ge l$
   there is a $t<\theta$ such that for every $b>t$ and $s<\theta$
   there is some $l\le t$ with
   $G(a,r,b,s)>0$ for all $l\le r\le u(l)$.

The order of these quantifiers matters. In particular the bound $t$
works for every later group $b$. We first show why these graphs suffice,
then construct them in Sections 4 and 5.

## 2. The tests on triples

Use two labels $q(x,z),d(x,z)<\theta$ on every pair $x<z<\lambda^+$.

- For each $z$, inject its predecessors into $\lambda$. Fix a cofinal
  sequence in $\lambda$ of length $\theta$. Let $q(x,z)$ be an index
  whose sequence value is at least the image of $x$. For each
  $l<\theta$ the number of predecessors with $q(x,z)\le l$ is at most
  some $\rho_l<\lambda$, uniformly in $z$. Indeed the sequence values
  through $l$ are bounded below $\lambda$. See [Matrix](Erdos1218Proof.lean#L283).
- Assign distinct subsets of $\lambda$ to the points of $\lambda^+$.
  Record the restriction of each subset to each initial segment
  through one of the cofinal sequence values. Let $d(x,z)$ be the first
  index where their records differ. Given $j<\theta$, all restrictions
  through index $j$ are determined by the subset below some single
  bound less than $\lambda$. There are fewer than $\lambda$ possibilities
  by the strong limit property. Consequently **every** $\lambda$-set
  contains $y<z$ with $d(y,z)>j$. See [Differences](Erdos1218Proof.lean#L1394).

On $x<y<z$ use the following tests in order.

1. For $v=q$ and then $v=d$, test both $p(v(x,y),v(x,z))$ and
   $p(v(x,z),v(y,z))$.
2. Test whether $d(x,y)=d(y,z)\ne d(x,z)$.
3. Test $G(d(x,z),q(x,z),d(y,z),q(y,z))$.

Give the first positive result its own tag recording the test and
the value. Use zero when all tests vanish. There are countably many
tags. [Pairs](Erdos1218Proof.lean#L188), [Rules](Erdos1218Proof.lean#L1160) and
[Groups](Erdos1218Proof.lean#L1681) implement this convention.

A positive monochromatic four-set for a test using $p$ would give a
positive monochromatic triangle by fixing the first or last point. For $G$ fix
the last point. For the equality test, write $x<y<z<w$. The three
faces $xyz,xzw,yzw$ would force $d(x,y)=d(y,z)=d(z,w)=d(x,z)$,
contradicting the inequality on $xyz$. This exhausts the tags.

Test 2 is **Svyable's pair-transitivity defect**. Both this test and
the three-face contradiction appear in [PR 11](https://github.com/Svyable/erdos-1218-palomar/pull/11)
of 6 December 2026. See the [pair-defect lemma](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/Erdos1218/PairDefect.lean#L16-L32)
and [the accompanying note, §§1 and 5](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/PAIR-TRANSITIVITY-DEFECTS.md).
Here [`broken_safe`](Erdos1218Proof.lean#L1234-L1243) applies the test
to the first difference. On a zero set it supplies the tie case of
the minimum law below. The interval argument in Sections 3 and 5
then forces a positive triple.

## 3. Why a zero set cannot have size λ

Suppose $H$ is zero of size $\lambda$. Pass to its first $\lambda$
members and use their induced well-order. Every tail has cardinality
$\lambda$. The tests using $p$ make the labels in each row and each
column of both matrices pairwise zero for $p$. Each such set of
labels therefore has cardinality less than $\theta$.

For $x<y<z$ in $H$ we have

$$
d(x,z)=\min(d(x,y),d(y,z)).
$$

When the inner two labels differ this follows by comparing records at
the first differing index. The equality test supplies the tie case.
For each $x$, let $m(x)$ be the minimum of $d(x,z)$ over later $z$.
Once attained it persists along the row. The same minimum law makes
$m$ nondecreasing. Any two values of $m$ appear together in a late
column, so the range of $m$ is pairwise zero for $p$. Its size is
less than $\theta=\operatorname{cf}\lambda$. Bound one representative
of every value in $H$ and discard the initial segment up to that
bound. On the remaining tail $m$ has a single value $a$.
The time when a row reaches $a$ may still depend on the row.
See [Steady](Erdos1218Proof.lean#L1500).

Choose $y_j<z_j$ in this tail for $j<\theta$ with
$b_j=d(y_j,z_j)>j$. Require also that $y_j$ eventually lies beyond
each fixed point of $H$. This is possible by applying the second
label property in tails starting beyond successive terms of an
increasing cofinal sequence in $H$. Put $s_j=q(y_j,z_j)$.

For each $l<\theta$ choose a row $x_l$ in the tail so that
$q(x_l,z_j)>l$ whenever $x_l<z_j$. Indeed in the $\theta$ chosen
columns altogether at most $\theta\cdot\rho_l<\lambda$ rows are
excluded. The uniform bound $\rho_l$ is important since $\lambda$ is
singular. The row property for $p$ and regularity of $\theta$ give a
bound $u(l)\ge l$ on the labels in row $x_l$. Eventually in $j$,
we have $x_l<y_j$ and $d(x_l,z_j)=a$. The last triple test gives

$$
l\le q(x_l,z_j)\le u(l),\qquad
G(a,q(x_l,z_j),b_j,s_j)=0.
$$

Now apply the interval property to $a,u$. Choose $j>t$ late enough
for these facts to hold for **every** $l\le t$. There are fewer than
$\theta$ cutoffs to pass. Since $b_j>j>t$, some interval
$[l,u(l)]$ with $l\le t$ has no such zero, a contradiction.

[Sections](Erdos1218Proof.lean#L1584) and [Groups](Erdos1218Proof.lean#L1681) select a
separated family of rows, from which [Windows](Erdos1218Proof.lean#L1884)
chooses the row above each $l$. [Deadlines](Erdos1218Proof.lean#L1933)
checks the uniform bound on the cutoffs. The direct choice here
explains why a separated family suffices.

## 4. Scheduling and the pair colouring

A task is a $\mu$-sequence of nonempty subsets of $\theta$, each
of size at most $\mu$. Allow repetitions and encode each subset by
a $\mu$-sequence of its members. Since $\theta^\mu=\theta$, enumerate
all codes by ordinals below $\theta$. At $c<\theta$ the set of codes
with index below $c$ has size at most $\mu$. Write it as an increasing
union of sets $D_j(c)$ of size at most $\kappa_j$, using an injection
into $\mu$. Thus a fixed task is scheduled at every sufficiently
late $c$, there at arbitrarily high levels $j$.
[Schedule](Erdos1218Proof.lean#L650) proves this.

For $p$ we only need tasks of $\mu$ distinct singletons. We give
the singleton case of the free transversal argument used in
[Svyable's notes](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/WHOLE-LIST-TRANSVERSALS.md).
It yields the [classical pair colouring](https://arxiv.org/pdf/2502.16625#page=2)
of Erdős, Hajnal and Rado.

Fix $j$, write $\nu=\kappa_j$, and recursively choose
$R_j(c)\subseteq c$ of size at most $\nu$. We want $R_j(c)$ to meet
each $\mu$-set of predecessors listed as distinct singletons in
$D_j(c)$. We also want $x\notin R_j(y)$ whenever $x,y\in R_j(c)$.

Here is the choice at stage $c$. There are at most $\nu$ requests,
each offering $\mu$ points. For $A\subseteq c$ write

$$
B(A)=A\cup\bigcup_{y\in A} R_j(y).
$$

Construct $\nu^{++}$ samples $A_\xi$ by choosing one point per
request each time. Avoid $\bigcup_{\eta<\xi}B(A_\eta)$.
This union has size at most $\nu^+<\mu$, since $|B(A_\eta)|\le\nu$.
The samples are pairwise disjoint. The set $B(A_\xi)$ meets at most
$\nu$ earlier samples, so greedily colour indices by $\nu^+$ colours,
avoiding those earlier indices. One colour class has more than
$\nu^+$ indices. Within that class any two distinct samples avoid
each other's sets $B$. Take the point for each request from a
different sample in the class. Their set is the desired $R_j(c)$.
If there are no requests take the empty set.

For $x<c$ give $p(x,c)$ the value $j+1$ for the least $j$ with
$x\in R_j(c)$, or zero if none, and extend symmetrically with zero
diagonal. A positive monochromatic triangle would contradict
the condition on the two chosen predecessors of its greatest vertex. In any set of size
$\theta$ choose $\mu$ points. A later member $c$ of the set can be
taken above those points and their task index. It has a positive
edge to at least one of them. This proves the two requirements on $p$.

The Lean proof handles disjoint alternatives of bounded size in
[Sparse](Erdos1218Proof.lean#L432), [Samples](Erdos1218Proof.lean#L521) and
[Transversal](Erdos1218Proof.lean#L607). It constructs the graph in
[Neighbours](Erdos1218Proof.lean#L759) and [Palette](Erdos1218Proof.lean#L847),
then specializes to singletons in [Hitting](Erdos1218Proof.lean#L925) and
[Singletons](Erdos1218Proof.lean#L1000).

## 5. Covering a whole interval

For each $j$ we use the following fact proved in
[TREE.md](TREE.md) and [TreeSeparators](Erdos1218Proof.lean#L2860).

**Separation lemma.** There is a family $X_j$ of functions from
$\theta$ to $\mathbb N$ with this property. Given $u$ as in Section 1,
there is a bound $t_j<\theta$ such that for **every** $Y\subseteq X_j$
of size at most $\kappa_j$ there are $w\in X_j$ and $l\le t_j$ with

$$
w(r)\ne v(r)\quad\text{for all } l\le r\le u(l),\ v\in Y.
$$

The bound is chosen before $Y$. The witness $w$ belongs to the same
family as the functions it avoids. Both features are used in a
recursion in which old witnesses become the functions to avoid.

At each $c<\theta$ cover the predecessors by increasing sets
$L_j(c)\subseteq c$ of size at most $\kappa_j$. This is possible
just as for the schedule. The stronger transitivity in
[Roster](Erdos1218Proof.lean#L1808) is optional here.

At level $j$ call a task $F$ suitable if, against every such $Y$,
some $w\in X_j$ disagrees with all of $Y$ throughout one of the
listed sets of $F$. Recursively construct sets $W_j(c)\subseteq X_j$
of size at most $\kappa_j$. At stage $c$ put

$$
Y_j(c)=\bigcup_{b\in L_j(c)}W_j(b).
$$

This still has size at most $\kappa_j$. For each suitable task of
$D_j(c)$ take one witness against $Y_j(c)$ and let $W_j(c)$ consist
of the witnesses taken. See [Picks](Erdos1218Proof.lean#L2062).

For $G(a,r,c,s)$ a tag $(j,k)$ is available if

- $a\in L_j(c)$,
- $w(r)=k$ for some $w\in W_j(c)$, and
- $v(r)\ne k$ for every $v\in Y_j(c)$.

Use the first available tag in a fixed enumeration of pairs of
natural numbers, coded positively. Use zero if none is available.
The label $s$ is immaterial. Suppose vertices $(a,r),(b,s),(c,t)$
have all three comparisons tagged $(j,k)$. The first edge supplies
$w\in W_j(b)$ with $w(r)=k$. The last puts $b\in L_j(c)$, so
$w\in Y_j(c)$, contradicting the edge from the first vertex to the
third. This proves the triangle condition.

For the interval property take a common bound $z<\theta$ for the
countably many $t_j$. List all intervals $[l,u(l)]$ for $l\le z$ in
one task $F$, repeating as necessary. There are at most $\mu$ such
intervals and each has size at most $\mu$. By the separation lemma
this task is suitable at **every** level. Take $t$ at least $z$, $a$
and the index of $F$. For $c>t$ take a level $j$ with $a\in L_j(c)$
and $F\in D_j(c)$. Its witness in $W_j(c)$ supplies an available
tag at every point of one listed interval. The tag may vary along
the interval, which is harmless since we only require positivity.
This proves the interval property and completes the construction.
See [Separators](Erdos1218Proof.lean#L1992) and [TagGraph](Erdos1218Proof.lean#L2129).

## Sources and scope

This is the negative answer to the positive arrow in
[Erdős, Hajnal and Rado, Problem 2, p. 131](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).
The pair argument and the two tests sharing an endpoint draw on the
[work on Problem 1168](https://github.com/Svyable/erdos-1168/blob/19215ff4855a5f19d3471f49394da6b198b1f026/Erdos1218/EHR1168.lean),
including work credited there to Ian Qvist, and Svyable's
[separated-list reduction](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/SEPARATED-LIST-COMPACTNESS.md).
[DotCSV](https://github.com/dotcsv/ErdosProblems/blob/25dab13992a2500ec096c476571ef355b28b9029/problems/1218/paper.tex)
gives a conditional construction from walks. Here the combination
of a fixed first difference, the interval property and ordered trees
uses GCH alone. The Lean development proves the case stated at the
start of this note. See the [credits and related work](CREDITS.md).
