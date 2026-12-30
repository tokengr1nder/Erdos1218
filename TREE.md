# Ordered trees for Erdős 1218

This proves the separation lemma used in [Section 5 of the proof](PROOF.md#5-covering-a-whole-interval).
Write $\kappa_n=\aleph_n$, $\mu=\aleph_\omega$ and $\theta=\mu^+$.
The separation lemma uses only ZFC.

**Goal.** For each $j<\omega$ construct $X_j\subseteq\mathbb N^\theta$.
Given $u\colon\theta\to\theta$ with $l\le u(l)$, we must bound a set
of possible starting points **before** seeing $Y\subseteq X_j$ of
size at most $\kappa_j$. For every such $Y$ we want $w\in X_j$ and
a permitted start $l$ such that

$$
w(r)\notin \{v(r):v\in Y\}\qquad(l\le r\le u(l)).
$$

## Tree costs

A tree on $S\subseteq\theta$ recursively divides $S$ into ordered
pieces. A leaf contains at most one point. At a node of level $n$
the pieces are the fibres of a nondecreasing map on its domain into
$\kappa_n$. A tree is well founded, with empty pieces allowed. It
can be restricted to any subset by restricting each node.

At a point start with zero at its leaf and **add $\omega^n$ on the
right** at each level-$n$ node on the way back up. Every path is
finite, though the lengths need have no common finite bound. Its
cost is below $\omega^\omega$. We allow a pointwise upper bound on
the costs. In [OrderedTree](Erdos1218Proof.lean#L2292), `Built S f` means
there is a tree on $S$ with upper bound $f$. At a node the bounds
of the children can be put into one function $g$ since their domains
are disjoint. The parent needs $g(r)+\omega^n\le f(r)$.

Suppose $k$ is a positive integer or $\omega$. Starting with a
subtree bounded by $g$, any finite number of steps at levels $n<k$
gives costs strictly below $g(r)+\omega^k$. Indeed, if
$x<g(r)+\omega^k$ and $x\ge g(r)$ then $x=g(r)+y$ for some
$y<\omega^k$. Now $y+\omega^n<\omega^k$ by additive indecomposability.
The case $x<g(r)$ follows by monotonicity. The inequality in
[TreeCosts](Erdos1218Proof.lean#L2239) even allows transfinite $k$.

## Joining pieces

Suppose pieces are the fibres of a nondecreasing map to the closed
ordinal interval $[0,\gamma]$. Each piece has a tree bounded by $g$.
Suppose for every $\alpha\le\gamma$ there is some $m<k$ with
$\operatorname{cf}\alpha\le\kappa_m$. The level $m$ can depend on
$\alpha$. Then the pieces can be joined with a bound strictly below
$g(r)+\omega^k$ at every point.

Induct on $\gamma$. If $\gamma=0$, the single tree already suffices.
Otherwise split off the last piece with a binary node at level zero.
Choose a cofinal sequence in $\gamma$ indexed by $\kappa_m$, allowing repetitions
and any order. To each index $i<\gamma$ assign the first place in
this sequence with value at least $i$. The resulting map is
nondecreasing. Within each new piece the old indices are at most
the value $\alpha<\gamma$ at that place. Apply induction there,
restricting the old trees to that piece. Joining the new pieces
at level $m$ and performing the binary split preserve the strict
cost bound by the preceding inequality. See [CofinalJoin](Erdos1218Proof.lean#L2352)
and [Grafting](Erdos1218Proof.lean#L2434).

Two consequences are used in [InitialTrees](Erdos1218Proof.lean#L2473).

- For $\gamma<\kappa_{n+1}$ take $k=n+1$. All the relevant initial
  segments have size at most $\kappa_n$.
- For $\gamma<\theta$ take $k=\omega$. Every relevant cofinality is
  at most $\mu$ and cannot equal the singular cardinal $\mu$.
  Thus it is bounded by some $\kappa_m$. Applying the construction
  to singleton fibres gives a tree of cost below $\omega^\omega$
  on every proper initial segment of $\theta$.

## Cutting a tree

Consider a tree on $(s,e)$ bounded by $f$ and a point $s<d<e$ of
uncountable cofinality. On some final interval $(t,d)$ with $t\ge s$
there is a tree with a bound **strictly smaller than $f$ at every
point**.

The root is a split, since the interval contains $d$ and points
below $d$. Write $p$ for the root map and $g$ for the common bound
on the children.

- If its level is $n+1$, the indices below $d$ are bounded by
  $p(d)<\kappa_{n+1}$. Restrict the child trees to $(s,d)$ and
  join them using the first consequence above. The new bound is
  strictly below $g(r)+\omega^{n+1}\le f(r)$.
- If its level is zero, pick one witness to each value attained by
  $p$ in $(s,d)$. Beyond a bound $t<d$ for these countably many
  witnesses, monotonicity forces $p$ to be constant below $d$.
  Retain that one child with bound $g(r)<g(r)+1\le f(r)$.

This is the key use of ordering at the nodes. See
[ConstantTail](Erdos1218Proof.lean#L2575) and [TreeCut](Erdos1218Proof.lean#L2620).

## From costs to functions

Fix $j$. Use intervals $(s,e)$ with $s<e<\theta$ and
$\operatorname{cf}e>\kappa_j$. Take the pointwise minimum of a
nonempty family of at most $\kappa_j$ tree bounds, each below
$\omega^\omega$ there. Encode this minimum by a fixed injection of
$\omega^\omega$ into the positive integers and put zero off the
interval. Let $X_j$ consist of all the functions so obtained.
The injection exists since $\omega^\omega$ is countable. It need
only preserve distinctions. See [MinimumCost](Erdos1218Proof.lean#L2753).

Given $u$, take a bounded sample $B$ of $\mu$ distinct points
$d<\theta$ of cofinality exceeding $\kappa_j$ that satisfy
$u(l)<d$ whenever $l<d$. To see they occur arbitrarily high, grow
a strictly increasing sequence of length $\kappa_{j+1}$ from above
any prescribed bound. At each step pass the earlier terms and all
values of $u$ on their initial segments. Regularity of $\theta$
allows this and keeps the supremum $d$ below $\theta$. Regularity
of $\kappa_{j+1}$ makes every set of at most $\kappa_j$ predecessors
of $d$ bounded below it. See [HighCuts](Erdos1218Proof.lean#L2523).
Fix a bound $z<\theta$ on $B$.

Now let $Y\subseteq X_j$ have size at most $\kappa_j$. Choose one
representation per member and a $d\in B$ different from all upper
endpoints in those representations. Intervals that end below $d$
or start at or above $d$ contribute zero near $d$ from below.
In each remaining representation cut every tree at $d$.
There are at most $\kappa_j\cdot\kappa_j=\kappa_j$ trees, so a single
$t<d$ suffices for all cuts and zero tails. Restrict the new trees
to $(t,d)$ and fill any unused slots with an arbitrary tree there.
This also handles empty input. See [PricedTrees](Erdos1218Proof.lean#L2666)
and [TreeFamily](Erdos1218Proof.lean#L2710).

The resulting record $w$ belongs to $X_j$. Where an old record is
positive its old minimum is attained by one tree. The corresponding
new tree costs strictly less, so the new minimum is strictly smaller
as well. Where the old record is zero, $w$ is positive. Thus $w$
differs from every old function throughout $(t,d)$. Choose
$t<l<d$. Then $l\le z$ and $[l,u(l)]\subseteq(t,d)$ as needed.
[TreeRecords](Erdos1218Proof.lean#L2806) and
[TreeSeparators](Erdos1218Proof.lean#L2860) complete this argument.
