# Large critical sets in Latin squares with linear deficit

Research draft · 15 December 2026 · Prior work updated 20 December 2026

**Abstract.** Write lcs(n) for the largest size of a critical set in a Latin square of order n. We prove that the deficit n²−lcs(n) has order n. A parity construction gives lcs(n) ≥ (n−32)(n−64) for positive multiples of 64. Extending the construction to all n ≥ 2901 gives deficit below 351n. A counting argument gives deficit above 4n−18√n for n ≥ 64. Together these bounds describe the growth of the deficit across all sufficiently large orders.

**Prior work.** Bean and Mahmoodian [1, §4] proposed two upper bounds for lcs(n). [Richard Bean](https://richardbean.id.au/oeis.html) reports that in October 2026 he obtained a critical set of size 900 at order 33 contradicting Conjecture 1 and examples starting at order 13 contradicting Conjecture 2. The order-33 deficit is 189, and 189² = 35,721 < 33³ = 35,937. We cite Bean’s report without independently checking his grids. The examples at orders 6539 and 9216 illustrate our construction. We claim neither the first counterexamples nor the smallest orders. See [2]. Our construction violates both bounds at every order n ≥ 123201, since 351n ≤ n^(3/2) < n^(log₂ 3) there. We make no priority claim for the asymptotic estimates.

## 1. Reduction to two properties of a partial square

We regard rows, columns and symbols as three disjoint parts, numbered 0,1,2. A triple is a triangle on these parts. Each pair between different parts is an edge. A Latin square decomposes all the edges of the complete tripartite graph into triangles. Write E(T) for the edge set of a family T of triangles.

In a Latin square remove a family T of triples, retaining a partial square P. Suppose that

1. E(T) has a unique triangle decomposition, and
2. for each entry h in some H contained in P, the graph on E(T) together with the three edges of h has a decomposition avoiding h.

Then lcs(n) ≥ |H|. Indeed, take any inclusion-minimal subset of P having unique completion. It has to contain every h in H, since without h both completions in (2) remain available. This step lets us leave the status of the other entries undecided.

We prove the following.

**Theorem.** For any positive odd m and n=32(m+1),

$$
\operatorname{lcs}(n)\ge (n-32)(n-64).
$$

For every n≥2901 there is an integer q in [54,117] such that

$$
\operatorname{lcs}(n)\ge (n-q)(n-2q)>n^2-351n.
$$

Bean and Mahmoodian [1, Theorem 3.1] proved lcs(n) ≤ n²−3n+3. Thus the deficit has order n. This gives further counterexamples to both conjectures in [1, §4], which require deficits of at least n^(3/2) and n^(log₂ 3), respectively.

## 2. The graph of the holes

In each part distinguish a set of central vertices with a distinguished vertex 0. Separate all remaining vertices into groups of two per part, here called blocks. Give each block a type d from

$$
D=\{001,010,100,111\}.
$$

Both vertices of the block in part a have bit d_a. Write U={000,011,101,110}. The 0 in a bit string is unrelated to the distinguished vertex. A central vertex in part a has a name local to that part. Write P_a(x) for the two edges from x in part a to the distinguished vertices in the other two parts.

The holes T consist of a central family K and 12 triangles per block. Each of the latter triangles has one central vertex and two vertices of the block. Consequently a triangle in E(T) cannot meet two different blocks. No edge joins two distinguished vertices. The only central vertices adjacent to any outside vertex are 0 and four terminals L_{d,i} in each part, with d and i bits. At a block of type d, only the terminals with first index d_a occur in part a.

We first describe K. The edges of E(K) incident with outside triangles in a decomposition must lie among the 24 edges P_a(L_{d,i}). Consider edge-disjoint triangles on central vertices covering all other edges of E(K).

**Central lemma.** The uncovered set can be empty, in which case the triangles must be K, or it can be

$$
\bigcup_{a=0}^2 P_a(L_{e_a,i_a}),\qquad e\in U,\quad i\in\{0,1\}^3.
$$

Each of these 32 nonempty sets occurs.

**Construction and proof.** For each e in U introduce one vertex x_a(e) per part. Suppressing e, insert

$$
(0,x_1,x_2),\quad (x_0,0,x_2),\quad (x_0,x_1,0).
$$

Call these the root for e. Its three edges between nonzero vertices must be covered as given or by the single triangle (x_0,x_1,x_2). The latter choice passes all three pairs P_a(x_a) to the next stage.

For each part a and each bit d, take the two root vertices s,t in that part whose e satisfies e_a=d. Introduce an intermediate vertex u in the same part. In the following displays the order of the parts is a,a+1,a+2 modulo 3. Introduce private vertices p,q in the second part and v,w in the third. Insert the following six triangles:
 
$$
(u,0,v),(u,p,0),(t,p,v),(u,q,w),(s,q,v),(s,p,w).
\tag{1}
$$

Next introduce fresh private vertices b_0,b_1 and c_0,c_1 in the second and third parts. With l_i=L_{d,i} in the first part insert for i=0,1

$$
(l_i,0,c_i),(l_i,b_i,0),(u,b_i,c_i).
\tag{2}
$$

All private vertices are distinct across the displays and their instances. There are 84 triangles altogether and 27 vertices per part. No edges repeat. Edges P of a shared vertex are supplied only in the earlier stage.

Here is why these choices can be analyzed locally. Any triangle touching a private vertex has its other two vertices among its neighbors in that display. The edge between these two vertices is either in the display or is an input edge of the form P from the preceding stage. Triangles on central vertices without a private vertex can only be the root triangles or the triangles on the three nonzero vertices of a root. This also verifies the initial assertion about the root choices.

In (1) the six edges between the second and third parts must all be covered, requiring six triangles. All input edges passed to s or t must be used here. It follows by counting edges that as many edges must be passed on from P_a(u) as came in. Therefore at most one input pair can be passed to this display. With no input, the two triangles containing a 0 are forced, as is (t,p,v), and the rest follow. With input t, exchange u and t in the first three triangles of (1). With input s, use

$$
(s,0,v),(s,p,0),(t,p,v),(s,q,w),(u,p,w),(u,q,v).
$$

Both choices pass P_a(u) on to (2).

Again (2) requires six triangles. Each terminal has equally many used edges to each of the two other parts, so a terminal passes on both its edges to distinguished vertices or neither. Without input the displayed triangles are forced. With input P_a(u), interchange u and l_i in the three triangles for either chosen i. This passes on exactly P_a(l_i).

Distinct elements of U agree in one coordinate. Changing two roots would send two inputs to the same instance of (1), which is impossible. Conversely any one root and the three subsequent terminal choices work. This proves the lemma.

## 3. Why the original holes have unique completion

In one block write the vertices as r_i,c_i,s_i, with i in {0,1}. Write A_i,B_i,C_i for the terminals with second index i and first index the bit of the corresponding part in this block. With j=1−i insert for each i

$$
(A_i,c_i,s_i),\ (0,c_i,s_j),\ (r_j,B_i,s_i),\ (r_i,0,s_i),\
(r_i,c_j,C_i),\ (r_i,c_i,0).
\tag{3}
$$

On any two parts the four edges within this block form a complete bipartite graph on two plus two vertices. Color each such edge by its third, central vertex in (3). One perfect matching has color 0 and the other has two distinct nonzero colors. Each edge originally colored 0 has only 0 in common between the two palettes at its ends.

In a decomposition let t be the number of triangles entirely within this block. For each pair of parts, 4−t edges of the block are used with a central vertex. Of the four edges from the block in one part to the center in another, 4−t are thus used with a second block vertex. The remaining t are in triangles with two central vertices. Hence the block consumes t central edges of each of the three kinds.

For t=0 the color-0 matching is forced in each pair of parts, and then so are the other colors. For t=1 remove the edges of the one internal triangle. In each of the three bipartite graphs the remaining three edges retain their original colors: each remaining 0 edge is forced and each remaining nonzero edge is incident with a remaining 0 edge, so its color too is forced. Thus at each vertex of the internal triangle the original colors of the two removed incident edges must be joined by a central edge left by the central lemma. Exactly one of these colors must be 0. This gives degree one at each of three vertices in the subgraph of 0-colored edges, an impossibility.

If t≥2 the block must consume all six available central edges. Its three terminal bits would have to coincide with the three bits passed by a root, impossible since D and U are disjoint. Thus every block has t=0, and the central decomposition is forced as well.

## 4. Why deleting an entry changes the answer

Let an entry (r,c,s) use three distinct blocks with respective bits forming e in U. Remove the entry and use

$$
(0,c,s),\quad (r,0,s),\quad (r,c,0).
$$

This uses the three newly available edges and the two edges from each selected vertex to the other distinguished vertices.

At a selected vertex x, cyclically put its part first. In its block the triangles (x,y,0),(x,0,z) occur together with (l,y,z) for a terminal l. Specifically, for r_i,c_i,s_i the terminals are A_i,B_{1−i},C_i respectively, by (3). Replace the three triangles by

$$
(x,y,z),\quad(l,y,0),\quad(l,0,z).
$$

This frees exactly the two edges already used at x, in exchange for the two edges P_a(l). Since the blocks are distinct, the three replacements are independent. The central lemma supplies exactly the required edges. This gives a completion in which the entry (r,c,s) has changed.

## 5. Embedding and counting

Take h≥32 divisible by 8, and assume K embeds in a Latin square of order h. Use h central vertices in each part and m batches of h outside vertices per part. In each batch take h/2 blocks with the four types equally frequent. The central square covers all central edges.

For each batch and each pair of parts properly edge-color the complete bipartite graph between those two parts of the batch with h colors indexed by the center of the remaining part. We must respect (3). Color 0 already forms a perfect matching. The other prescribed matching splits into four color classes of h/4 edges each, with the edges of a class in distinct blocks. In each class index its two sets of endpoints compatibly with its prescribed matching. Place the other three nonzero terminal colors using cyclic shifts of 1,2,3 on these indices. These edges go between distinct blocks, avoiding color 0. We now have five disjoint perfect matchings. The remaining regular bipartite graph decomposes into perfect matchings by Hall's theorem. This covers exactly the edges within each batch and between the batch and the center.

Index batches modulo m, with m odd. For different row and column batches g,j choose symbol batch (g+j)/2. All three are different and any two determine the third. Within each batch in each part identify vertices with elements of Z₂ × Z_{h/2}, with their bit first, possible by equal frequencies. Use group addition within each such triple of batches. This covers exactly the remaining edges and ensures even parity on the three bits.

We have a Latin square of order n=h(m+1). Remove K and all copies of (3). All entries involving three distinct batches qualify for Section 4. Therefore

$$
\operatorname{lcs}(n)\ge m(m-1)h^2=(n-h)(n-2h).
$$

For h=32 the central square is given in [CORE32.txt](CORE32.txt), in base 32 using digits 0–9 followed by A–V. Vertices 1–4 are the roots in lexicographic order of U, s before t, u=5+d, and L_{d,i}=7+2d+i. In the cyclic order of (1) and (2), the four private vertices (p,q,b_0,b_1) are consecutive starting at 11+4d, and (v,w,c_0,c_1) start at 19+4d. The certificate only requires checking the rows and columns are permutations and that the 84 entries are present. With m=287 we obtain

$$
\operatorname{lcs}(9216)\ge 84{,}051{,}968>84{,}049{,}920
=9216^2-9216^{3/2}.
$$

There is also a certificate-free argument. K embeds in every order q≥54. Fill the 27 by 27 array greedily using q symbols, since at most 52 are excluded in each vacant cell. Join each row to each of its missing symbols. The row degrees are q−27 and the symbol degrees at most 27. Add dummy rows to reach q rows and fill their degrees, allowing parallel edges, to make the graph regular of degree q−27. Its perfect matchings give the extra columns on the original rows. Decomposing the regular bipartite graph of columns versus missing symbols now gives the remaining rows. Taking h=64 and m=577 gives n=36992 with √n>192=3h. This alone disproves the proposed bound without recourse to a table.

## 6. All sufficiently large orders

Choose the unique q in [54,117] with q congruent to n−32 modulo 64. Then m=(n−q)/32 is odd and at least 87 for n≥2901. Use q central vertices per part and batches of size 32. The central square is available by the preceding argument. Use the first 32 central vertices for the batch edge-colorings. For distinct batches use the preceding rule on batch indices but use binary 5-vector addition within the batches, the first bit still recording the type coordinate.

There are r=q−32 additional vertices in each central part. Choose r distinct nonzero batch differences δ, possible since r≤85. For each difference select the triples

$$
((g,x),(g+δ,Fx),(g+δ/2,x+Fx)),\qquad
F(a,b,c,d,e)=(b,a+b,d,e,c+d),
$$

over all batches g and binary vectors x. Both F and I+F have trivial kernel, so each outside vertex occurs once per difference. Different differences select disjoint sets of entries. Assign one new central vertex per part to each difference. Replace every selected triple by three triangles, each using one edge of the triple and the new central vertex in the remaining part corresponding to its difference. This covers exactly the missing edges between outside vertices and new central vertices while preserving coverage of every outside pair. None of the designated holes change.

The remaining entries with three distinct batches give the lower bound

$$
(n-q)(n-q-32-r)=(n-q)(n-2q)>n^2-351n.
$$

This proves the theorem. In particular every order at least 123201 violates the first conjectured bound.

## References

[1] R. Bean and E. S. Mahmoodian, [A new bound on the size of the largest critical set in a Latin square](https://richardbean.id.au/papers/newbound.pdf), Discrete Mathematics 267 (2003), 13–21, [published version](https://doi.org/10.1016/S0012-365X(02)00599-X).

## Appendix. A bound in the other direction

The argument below is independent of the construction.

**Proposition.** A critical set of order n≥64 has more than 4n−18√n holes.

**Proof.** Let B be the number of holes in its unique completion, and d(x) the number incident with vertex x in the three-part representation. In each part the degrees sum to B. For a row r write S(r) for the symbols appearing in its holes, and similarly for a column. For every row and column their sets intersect: for a hole use the actual entry, and for a clue use the symbol replacing it in a different completion after deletion. Thus

$$
\sum_{v\in S(r)}d(v)\ge n,\qquad \sum_v d(v)^2\ge n^2.
$$

These statements hold after any permutation of the three parts.

Write s=√n and D=4n−B. Suppose D≥18s. Order the degrees in one part as d₁≥d₂≥⋯ and let T be the sum of the first four. If T<n, then

$$
n^2\le\sum_i d_i^2\le d_1 T+(T-d_1)(B-T)/3.
$$

Indeed all degrees after the fourth are at most (T−d₁)/3. The right side is affine in d₁, with values BT/4 and T² at the endpoints of [T/4,T], both too small. Hence T≥n.

The four highest-degree vertices in each of the other two parts together meet at least 2n−16 holes since each cross pair occurs at most once. At most eight of these holes meet any single vertex in our first part. Consequently

$$
\sum_i(d_i-8)_+\le 2n-D+16.
$$

Put F=min(n/2,n−d₁). In the first inequality of the proof, truncating each degree to F leaves a sum at least 2F. If just one term exceeds F, it is at most n−F, so the other terms already contribute at least F. Summing gives

$$
2Fn\le\sum_i d_i\min(d_i,F)\le F(2n-D+16)+8B.
$$

Thus F≤8B/(D−16)≤2s<n/2. In each part the maximum degree is at least n−2s.

Let the three maximizing vertices be row A, column B₀ and symbol C. The number L of holes avoiding all three satisfies

$$
L\le B-3(n-2s)+3\le n-12s+3.
$$

Let b(x) count incidences with these L holes, so d(x)≤b(x)+2 away from the maximizing vertices. In each part Z let u_Z count the vertices with b positive and put e_Z=L−u_Z. Permute the parts so that e_S in the symbol part is largest. Denote the other parts by R and J.

Take the rows r≠A with a hole (r,B₀,v) where v≠C and b(v)=0. There are at least n−2s−2−u_S such rows, with distinct associated v=v(r). Similarly take columns j≠B₀ with holes (A,j,w) where w≠C and b(w)=0.

For a row r sum d(x)−1 over its hole columns x other than B₀. Discard rows where this cost exceeds p=2s. The number discarded is at most

$$
\sum_{x\ne B_0}d(x)\min(1,(d(x)-1)/p)
\le e_J+6n/p.
$$

For the first inequality sum the individual contributions divided by p and capped at one. Each discarded row contributes at least one. For the second use, with b=b(x),

$$
(b+2)\min(1,(b+1)/p)\le (b-1)_+ +3(b+1)/p,
$$

and sum b+1 over the columns to obtain at most L+n≤2n. The remaining row set X therefore has size at least

$$
n-2s-2-L+e_S-e_J-6n/p\ge 7s-5>5s.
$$

Applying the same filter to columns, excluding row A in the cost, gives a column set Y of size greater than 5s.

In X×Y exclude holes and pairs with v(r)=w(j), at most B+n pairs in total. Upon deletion of a clue (r,j,k), the symbol k must move in row r. If it can move to a hole in column x other than B₀, then k occurs among that column's original hole symbols, excluding the original symbol at (r,x). There are at most d(x)−1 such symbols, each specifying at most one j. Excluding at most p pairs per row forces the move to column B₀. Likewise excluding at most p pairs per column forces the move in column j to row A. The excluded proportion is at most

$$
(B+n)/(|X||Y|)+p/|Y|+p/|X|<1/5+2/5+2/5=1.
$$

For any surviving pair the alternative completion displaces v from (r,B₀) and w from (A,j). In column B₀ the new row of v must be different from r and must have had v among its original hole symbols. As b(v)=0 and v≠C, this forces row A. Symmetrically w in row A is forced into column B₀. This assigns distinct symbols to the same cell, proving the proposition.

[2] R. Bean, [OEIS contributions](https://richardbean.id.au/oeis.html), “Latin-square critical sets”, A063437, accessed 20 December 2026.

## Supplement. An example of order 6539

Use Section 6 with center size 27, batch size 16 and 407 batches. The central Latin square is [CORE27.txt](CORE27.txt), with the same naming convention as in Section 5, using digits 0 through Q. The matching argument of Section 5 works at batch size 16 since each nonzero prescribed color occurs four times. The first 16 central vertices include the distinguished vertex and all four terminals. Use four binary coordinates within each batch, and take F(a,b,c,d)=(b,a+b,d,c+d) over the binary field. Both F and I+F are invertible. Use differences 1 through 11 to incorporate the remaining 27−16 central vertices. This gives

$$
\operatorname{lcs}(6539)\ge (6539-27)(6539-54)=42{,}230{,}320
>\lfloor 6539^2-6539^{3/2}\rfloor=42{,}229{,}750.
$$

Indeed 6539³−(81·6539−1458)²=601,672,418. The script [smaller.py](smaller.py) constructs the square and checks all its rows, columns and designated entries.
