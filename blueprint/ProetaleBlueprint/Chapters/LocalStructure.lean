import Verso
import VersoManual
import VersoBlueprint
import Proetale
import ProetaleBlueprint.TexPrelude

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Local structures" =>

This chapter serves for the first half of the commutative algebra preparation of
the remaining part of the paper. The key result is
{bpref "thm:ind-etale-w-contractible-cover-exists"}[], expressing that for any
ring $`A`, there exists an ind-étale faithfully flat $`A`-algebra $`D` with $`D`
w-contractible. That is to say, every affine scheme has a w-contractible cover
in the "pro-(étale site)".

:::group "local-structure"
Topological and ring-theoretic preliminaries on w-local spaces and w-local,
w-strictly local and w-contractible rings, following Section 2 of Bhatt–Scholze
and the Stacks Project.
:::

# Preliminaries

:::definition "def:extremally-disconnected" (parent := "local-structure") (lean := "ExtremallyDisconnected") (tags := "mathlib")
A topological space $`X` is *extremally disconnected* if the closure of every
open subset is open.
:::

The reason that we are interested in extremally disconnected spaces is the
following theorem.

:::theorem "thm:extremally-disconnected-projective" (parent := "local-structure") (uses := "def:extremally-disconnected") (lean := "CompHaus.toStonean, Stonean.instProjectiveCompHausCompHaus") (tags := "mathlib")
Let $`X` be a quasi-compact Hausdorff topological space. Then $`X` is extremally
disconnected if and only if it is a projective object in the category of
quasi-compact Hausdorff spaces, i.e., for every continuous surjection
$`f : Y \to Z` of quasi-compact Hausdorff spaces and every continuous map
$`g : X \to Z`, there exists a continuous map $`h : X \to Y` such that
$`f \circ h = g`.
:::

:::definition "def:stone-cech-compactification" (parent := "local-structure") (lean := "StoneCech") (tags := "mathlib")
Let $`X` be a topological space. The *Stone-Čech compactification* of $`X` is
the profinite space $`\beta(X)` such that

1. $`X` is dense in $`\beta(X)`;
2. every continuous map $`f \colon X \to Y` to a quasi-compact Hausdorff space
   $`Y` extends uniquely to a continuous map $`\beta(f) \colon \beta(X) \to Y`.

We denote the Stone-Čech compactification of $`X` by $`\beta(X)`.
:::

:::theorem "thm:stone-cech-extremally-disconnected" (parent := "local-structure") (uses := "def:extremally-disconnected, def:stone-cech-compactification") (lean := "StoneCech.projective") (tags := "mathlib")
Let $`X` be a topological space. Then the Stone-Čech compactification
$`\beta(X)` is extremally disconnected.
:::

:::proposition "thm:extremally-disconnected-cover" (parent := "local-structure") (uses := "def:extremally-disconnected, def:stone-cech-compactification") (lean := "CompHaus.presentation, CompHaus.presentation.π, CompHaus.presentation.epi_π, CompHaus.lift") (tags := "mathlib")
Let $`X` be a quasi-compact Hausdorff space. There exists a continuous
surjection $`X' \to X` with $`X'` quasi-compact, Hausdorff, and extremally
disconnected. (Stacks Project, [Tag 090D](https://stacks.math.columbia.edu/tag/090D))
:::

:::proof "thm:extremally-disconnected-cover" (uses := "thm:stone-cech-extremally-disconnected")
Let $`Y = X` but endowed with the discrete topology. Let $`X' = \beta(Y)`,
which is extremally disconnected by
{bpref "thm:stone-cech-extremally-disconnected"}[]. The continuous map
$`Y \to X` factors as $`Y \to X' \to X`.
:::

We need the following lemmas about connected components.

:::lemma_ "thm:pi0-prod" (parent := "local-structure") (lean := "connectedComponent.prod, ConnectedComponents.bijective_connectedComponentsLift_prod, ConnectedComponents.isHomeomorph_connectedComponentsLift_prod, ConnectedComponents.prodMap")
Let $`X, Y` be compact topological spaces whose spaces of connected components
$`\pi_0(X)` and $`\pi_0(Y)` are Hausdorff (for instance, spectral spaces).
Then the canonical map $`\pi_0 (X \times Y) \to \pi_0(X) \times \pi_0(Y)` is a
homeomorphism.
:::

:::proof "thm:pi0-prod"
For arbitrary topological spaces $`X, Y`, the connected component of $`(x, y)`
in $`X \times Y` is the product of the connected component of $`x` in $`X` and
the connected component of $`y` in $`Y` (`connectedComponent.prod`), so the
canonical continuous map $`\pi_0(X \times Y) \to \pi_0(X) \times \pi_0(Y)` is
always bijective. When $`X` and $`Y` are compact and $`\pi_0(X)`, $`\pi_0(Y)`
are Hausdorff, it is a continuous bijection from a compact space to a Hausdorff
space, hence a homeomorphism.
:::

:::lemma_ "thm:pi0-isom" (parent := "local-structure") (lean := "ConnectedComponents.mkHomeomorph")
Let $`X` be a totally disconnected topological space. Then $`X \simeq \pi_0(X)`
as topological spaces.
:::

:::proof "thm:pi0-isom"
Use the universal property of connected components.
:::

:::lemma_ "lemma:closure-limit-intersection" (parent := "local-structure") (lean := "TopCat.closure_eq_iInter_preimage_closure_image")
Let $`X = \lim_i X_i` be a cofiltered limit of topological spaces over a
cofiltered index category $`I` and let $`s \subseteq X` be a subset of $`X`.
Denote by $`s_i` the image of $`s` in $`X_i`. Then
$`\overline{s} = \bigcap_i \pi_i^{-1} (\overline{s_i})`, where
$`\pi_i : X \to X_i` is the projection map.
:::

:::lemma_ "thm:closure-limit-compatible" (parent := "local-structure") (lean := "image_closure_image_subset_closure_image")
Let $`X = \lim_i X_i` be a limit of topological spaces over some index category
$`I` and let $`s \subseteq X` be a subset of $`X`. Denote by $`s_i` the image of
$`s` in $`X_i`. Then for any morphism $`f : i \to j` in $`I` with transition map
$`\varphi_{f} : X_i \to X_j`, we have
$`\varphi_{f}(\overline{s_i}) \subseteq \overline{s_j}`.
:::

:::lemma_ "lemma:embedding-specializations" (parent := "local-structure") (lean := "Topology.IsInducing.specializes_iff") (tags := "mathlib")
Let $`f \colon X \to Y` be an embedding of topological spaces. Then $`f`
preserves and reflects specializations, i.e. for $`a, b \in X`, $`a` specializes
to $`b` if and only if $`f(a)` specializes to $`f(b)`.
:::

:::proof "lemma:embedding-specializations"
The only if direction holds for any continuous map. Conversely, if $`f(a)`
specializes to $`f(b)`, then
$`b \in f^{-1}(\overline{\{f(a)\}}) = \overline{\{a\}}`.
:::

:::definition "def:generalization" (parent := "local-structure") (lean := "generalizationHull")
Let $`X` be a topological space and $`Z \subseteq X` a subset. The set
$$`Z^g = \{ x \in X \mid \exists z \in Z, x \rightsquigarrow z \}`
is called the *generalization of $`Z` in $`X`*.
:::

:::lemma_ "lemma:generalization-stable-generalization" (parent := "local-structure") (lean := "stableUnderGeneralization_generalizationHull")
Let $`Z \subseteq X` be a subset of a topological space. Then $`Z^g` is closed
under generalization.
:::

:::proof "lemma:generalization-stable-generalization"
This is immediate from the definition.
:::

The following pure topological lemmas will be used in
{bpref "thm:colim-open-closed-localizations-surj-ind-zariski"}[] and
{bpref "thm:cartesian-profinite-w-local"}[].

:::definition "def:pi0-to-totally-disconnected" (parent := "local-structure") (lean := "Continuous.connectedComponentsLift, Continuous.connectedComponentsLift_continuous, Continuous.connectedComponentsLift_apply_coe, Continuous.connectedComponentsLift_comp_coe") (tags := "mathlib")
Let $`X` be a topological space. Let $`\pi_0(X)` be the set of connected
components of $`X`. Let $`X \to \pi_0(X)` be the map which sends $`x \in X` to
the connected component of $`X` passing through $`x`. Endow $`\pi_0(X)` with the
quotient topology. Then any continuous map $`X \to Y` from $`X` to a totally
disconnected space $`Y` factors through $`\pi_0(X)`.
(Stacks Project, [Tag 08ZL](https://stacks.math.columbia.edu/tag/08ZL))
:::

:::lemma_ "thm:pi0-to-totally-disconnected-injective" (parent := "local-structure") (uses := "def:pi0-to-totally-disconnected") (lean := "Continuous.connectedComponentsLift_injective")
Let $`X` be a topological space. Let $`\pi_0(X)` be the topological space of
connected components of $`X`. Let $`Y` be a totally disconnected space. If every
fiber of $`X \to Y` is connected, then the map $`\pi_0(X) \to Y` is injective.
:::

:::lemma_ "thm:connected-component-intersection-closed-open" (parent := "local-structure") (lean := "sInter_isClopen_and_mem_eq_connectedComponent")
Let $`X` be a topological space. Assume $`X` is quasi-compact, quasi-separated
and prespectral. Then for any $`x \in X` the connected component of $`X`
containing $`x` is the intersection of all open and closed subsets of $`X`
containing $`x`.
(Stacks Project, [Tag 005F](https://stacks.math.columbia.edu/tag/005F))
:::

:::proof "thm:connected-component-intersection-closed-open"
Let $`T` be the connected component containing $`x`. Let
$`S = \bigcap_{\alpha \in A} Z_\alpha` be the intersection of all open and
closed subsets $`Z_\alpha` of $`X` containing $`x`. Note that $`S` is closed in
$`X`. Note that any finite intersection of $`Z_\alpha`'s is a $`Z_\alpha`.
Because $`T` is connected and $`x \in T` we have $`T \subset Z_\alpha` for every
$`Z_\alpha`, thus $`T \subset S`. It suffices to show that $`S` is connected. If
not, then there exists a disjoint union decomposition $`S = B \amalg C` with
$`B` and $`C` open and closed in $`S`. In particular, $`B` and $`C` are closed
in $`X`, and so quasi-compact by assumption (1). By assumption (2) there exist
quasi-compact opens $`U, V \subset X` with $`B = S \cap U` and $`C = S \cap V`.
Then $`U \cap V \cap S = \emptyset`. Hence
$`\bigcap_\alpha U \cap V \cap Z_\alpha = \emptyset`. By assumption (3) the
intersection $`U \cap V` is quasi-compact. Hence for some $`\alpha' \in A` we
have $`U \cap V \cap Z_{\alpha'} = \emptyset`. Since $`X - (U \cup V)` is
disjoint from $`S` and closed in $`X` hence quasi-compact, we can use the same
argument to see that $`Z_{\alpha''} \subset U \cup V` for some $`\alpha'' \in A`.
Then $`Z_\alpha = Z_{\alpha'} \cap Z_{\alpha''}` is contained in $`U \cup V` and
disjoint from $`U \cap V`. Hence
$`Z_\alpha = U \cap Z_\alpha \amalg V \cap Z_\alpha` is a decomposition into two
open pieces, hence $`U \cap Z_\alpha` and $`V \cap Z_\alpha` are open and closed
in $`X`. Thus, if $`x \in B` say, then we see that $`S \subset U \cap Z_\alpha`
and we conclude that $`C = \emptyset`.
:::

:::lemma_ "thm:intersection-closed-open-iff" (parent := "local-structure") (lean := "isClosed_and_iUnion_connectedComponent_eq_iff")
Let $`X` be a topological space. Assume $`X` is quasi-compact, quasi-separated
and prespectral. Then for a subset $`T \subset X` the following are equivalent:

1. $`T` is an intersection of open and closed subsets of $`X`, and
2. $`T` is closed in $`X` and is a union of connected components of $`X`.

(Stacks Project, [Tag 04PL](https://stacks.math.columbia.edu/tag/04PL))
:::

:::proof "thm:intersection-closed-open-iff" (uses := "thm:connected-component-intersection-closed-open")
It is clear that (a) implies (b). Assume (b). Let $`x \in X`, $`x \notin T`. Let
$`x \in C \subset X` be the connected component of $`X` containing $`x`. By
{bpref "thm:connected-component-intersection-closed-open"}[] we see that
$`C = \bigcap V_\alpha` is the intersection of all open and closed subsets
$`V_\alpha` of $`X` which contain $`C`. In particular, any pairwise intersection
$`V_\alpha \cap V_\beta` occurs as a $`V_\alpha` i.e. is still open and closed.
As $`T` is a union of connected components of $`X` we see that
$`C \cap T = \emptyset`. Hence $`T \cap \bigcap V_\alpha = \emptyset`. Since
$`T` is quasi-compact as a closed subset of a quasi-compact space, we deduce
that $`T \cap V_\alpha = \emptyset` for some $`\alpha`. For this $`\alpha` we
see that $`U_\alpha = X - V_\alpha` is an open and closed subset of $`X` which
contains $`T` and not $`x`. The lemma follows.
:::

:::lemma_ "thm:pi0-profinite" (parent := "local-structure") (lean := "compactSpace_connectedComponent, t2Space_connectedComponent")
Let $`X` be a spectral space. Then $`\pi_0(X)` is a profinite space.
(Stacks Project, [Tag 0906](https://stacks.math.columbia.edu/tag/0906))
:::

:::proof "thm:pi0-profinite" (uses := "thm:connected-component-intersection-closed-open")
We will show that $`\pi_0(X)` is Hausdorff, quasi-compact, and totally
disconnected. By {bpref "thm:connected-component-intersection-closed-open"}[],
every connected component of $`X` is the intersection of the open and closed
subsets containing it. Since $`\pi_0(X)` is the image of a quasi-compact space,
it is also quasi-compact. It is totally disconnected by construction. Let
$`C, D \subset X` be distinct connected components of $`X`. Write
$`C = \bigcap_{\alpha} U_\alpha` as the intersection of the open and closed
subsets of $`X` containing $`C`. Any finite intersection of $`U_\alpha`'s is
another $`U_\alpha`. Since $`\bigcap_\alpha U_\alpha \cap D = \emptyset` we
conclude that $`U_\alpha \cap D = \emptyset` for some $`\alpha` (connected
components are closed, thus quasi-compact). Since $`U_\alpha` is open and
closed, it is the union of the connected components it contains, i.e.,
$`U_\alpha` is the inverse image of some open and closed subset
$`V_\alpha \subset \pi_0(X)`. This proves that the points corresponding to $`C`
and $`D` are contained in disjoint open subsets, i.e., $`\pi_0(X)` is Hausdorff.
:::

:::lemma_ "thm:closed-subspace-spectral" (parent := "local-structure") (lean := "Topology.IsClosedEmbedding.isOpen_and_isCompact_and_preimage_eq, Topology.IsClosedEmbedding.spectralSpace, SpectralSpace.of_isClosed")
Let $`X` be a spectral space. Let $`Y \subset X` be a closed subspace. Then $`Y`
is spectral.
:::

:::proof "thm:closed-subspace-spectral"
The only remaining part in Lean is quasi-separatedness. Suppose that $`V` is
open compact in $`Y`, we show that there exists an open compact $`U` in $`X`
such that $`V = U \cap Y`. We can find $`U'` in $`X` such that $`V = U' \cap Y`.
Write $`U' = \bigcup_{i \in I} U_i` as a union of compact opens, then a finite
subset $`i \in I_0` of $`U_i` already covers $`V`. Take
$`U := \bigcup_{i \in I_0} U_i` as desired.

For any compact opens $`V_1, V_2 \subset Y`, there exist compact opens
$`U_1, U_2 \subset X` such that $`V_i = U_i \cap Y`. Then
$`V_1 \cap V_2 = (U_1 \cap U_2) \cap Y` is still open compact in $`Y`. Here
$`U_1 \cap U_2` is quasi-compact since $`X` is quasi-separated.
:::

:::lemma_ "thm:closure-product" (parent := "local-structure") (lean := "closure_prod_eq, Set.singleton_prod_singleton") (tags := "mathlib")
Let $`X` and $`Y` be topological spaces. Let $`(x, y) \in X \times Y` be a
point. Then
$$`\overline{\{(x, y)\}} = \overline{\{x\}} \times \overline{\{y\}}.`
:::

:::proof "thm:closure-product"
It is clear that
$`\overline{\{(x, y)\}} \subseteq \overline{\{x\}} \times \overline{\{y\}}`.

If $`z \notin \overline{\{(x, y)\}}`, there exist opens $`U \subset X`,
$`V \subset Y` such that $`z \notin U \times V`, thus
$`(x, y) \notin U \times V`. Either $`x \notin U` or $`y \notin V`, suppose
$`x \notin U`. Then $`U \cap \overline{\{x\}} = \emptyset`, thus
$`U \times V \cap \overline{\{x\}} \times \overline{\{y\}} = \emptyset`. This
shows that
$`\overline{\{x\}} \times \overline{\{y\}} \subseteq \overline{\{(x, y)\}}`.
:::

:::lemma_ "thm:spectral-product" (parent := "local-structure") (lean := "QuasiSeparatedSpace.prod, QuasiSober.prod, PrespectralSpace.prod, SpectralSpace.prod")
Let $`X` and $`Y` be spectral spaces. Then the product $`X \times Y` is
spectral.
(Stacks Project, [Tag 0907](https://stacks.math.columbia.edu/tag/0907))
:::

:::proof "thm:spectral-product" (uses := "thm:closure-product")
Let $`X`, $`Y` be spectral spaces. Denote $`p : X \times Y \to X` and
$`q : X \times Y \to Y` the projections. We first show that $`X \times Y` is
sober. Let $`Z \subset X \times Y` be a closed irreducible subset. Then
$`p(Z) \subset X` is irreducible and $`q(Z) \subset Y` is irreducible. Let
$`x \in X` be the generic point of the closure of $`p(Z)` and let $`y \in Y` be
the generic point of the closure of $`q(Z)`. If $`(x, y) \notin Z`, then there
exist opens $`x \in U \subset X`, $`y \in V \subset Y` such that
$`Z \cap (U \times V) = \emptyset`. Hence $`Z` is contained in
$`(X - U) \times Y \cup X \times (Y - V)`. Since $`Z` is irreducible, we see
that either $`Z \subset (X - U) \times Y` or $`Z \subset X \times (Y - V)`. In
the first case $`p(Z) \subset (X - U)` and in the second case
$`q(Z) \subset (Y - V)`. Both cases are absurd as $`x` is in the closure of
$`p(Z)` and $`y` is in the closure of $`q(Z)`. Thus we conclude that
$`(x, y) \in Z`, which means that $`(x, y)` is the generic point of $`Z`
({bpref "thm:closure-product"}[]).

A basis of the topology of $`X \times Y` consists of opens of the form
$`U \times V` with $`U \subset X` and $`V \subset Y` quasi-compact open (here we
use that $`X` and $`Y` are spectral). Then $`U \times V` is quasi-compact as the
product of quasi-compact spaces is quasi-compact. Moreover, any quasi-compact
open of $`X \times Y` is a finite union of such quasi-compact rectangles
$`U \times V`. It follows that the intersection of two such is again
quasi-compact (since $`X` and $`Y` are spectral). This concludes the proof.
:::

:::lemma_ "thm:Hausdorff-diagonal-closed" (parent := "local-structure") (lean := "t2_iff_isClosed_diagonal") (tags := "mathlib")
Let $`X` be a topological space. Then $`X` is Hausdorff if and only if the
diagonal map $`\Delta : X \to X \times X` is a closed embedding.
(Stacks Project, [Tag 08ZE](https://stacks.math.columbia.edu/tag/08ZE))
:::

:::lemma_ "thm:pullback-closed-embedding-prod" (parent := "local-structure") (lean := "TopCat.isClosedEmbedding_pullback_to_prod")
Let $`X`, $`Y`, and $`S` be topological spaces. Assume that $`S` is Hausdorff.
Let $`f : X \to S` and $`g : Y \to S` be continuous maps. The natural map
$`X \times_S Y \to X \times Y` is a closed embedding.
(Stacks Project, [Tag 08ZH](https://stacks.math.columbia.edu/tag/08ZH))
:::

:::proof "thm:pullback-closed-embedding-prod" (uses := "thm:Hausdorff-diagonal-closed")
$`X \times_S Y` is the inverse image of the image $`\Delta(S)` of the diagonal
map $`\Delta : S \to S \times S`. It follows from
{bpref "thm:Hausdorff-diagonal-closed"}[] that $`\Delta(S)` is a closed subset.
:::

:::lemma_ "thm:homeo-preserves-spectral" (parent := "local-structure") (lean := "Homeomorph.spectralSpace, Homeomorph.t0Space, Homeomorph.t2Space, Homeomorph.quasiSober, Homeomorph.quasiSeparatedSpace, Homeomorph.compactSpace, Homeomorph.prespectralSpace")
Let $`X` and $`Y` be topological spaces. If $`X` is spectral (resp. T0,
Hausdorff, sober, quasi-separated, quasi-compact, prespectral) and there is a
homeomorphism $`X \cong Y`, then $`Y` is spectral (resp. T0, Hausdorff, sober,
quasi-separated, quasi-compact, prespectral).
:::

:::lemma_ "thm:pullback-spectral" (parent := "local-structure") (lean := "T0Space.pullback, PrespectralSpace.pullback, SpectralSpace.pullback, QuasiSober.pullback, CompactSpace.pullback, CategoryTheory.IsPullback.t0Space, CategoryTheory.IsPullback.quasiSober, CategoryTheory.IsPullback.compactSpace, CategoryTheory.IsPullback.prespectralSpace, CategoryTheory.IsPullback.spectralSpace")
Let $`X` and $`Y` be spectral spaces. Let $`S` be a Hausdorff topological space.
Let $`f : X \to S` and $`g : Y \to S` be continuous maps. Then the fiber product
$`X \times_S Y` is spectral.
:::

:::proof "thm:pullback-spectral" (uses := "thm:spectral-product, thm:closed-subspace-spectral, thm:pullback-closed-embedding-prod, thm:homeo-preserves-spectral")
Note that $`X \times_S Y` is a closed subspace of $`X \times Y` by
{bpref "thm:pullback-closed-embedding-prod"}[]. (For subspace, see
`TopCat.pullbackIsoProdSubtype`.) Since $`X \times Y` is spectral
({bpref "thm:spectral-product"}[]) it follows that $`X \times_S Y` is spectral
({bpref "thm:closed-subspace-spectral"}[]). Note that we also used
{bpref "thm:homeo-preserves-spectral"}[] to translate between categorical
constructions and non-categorical constructions.
:::

:::lemma_ "thm:profinite-spectral" (parent := "local-structure") (lean := "Prespectral.of_profinite, Spectral.of_profinite")
Let $`X` be a profinite space. Then $`X` is spectral.
:::

:::proof "thm:profinite-spectral"
Since R1 implies sober and Hausdorff implies quasi-separated, it only remains to
show that $`X` is prespectral. Write $`X` as an inverse limit of finite discrete
topological spaces. The preimages of singletons in every finite discrete space
are open and closed subsets and form a topological basis for the topology on
$`X`. Thus $`X` is prespectral.
:::

:::lemma_ "thm:cartesian-profinite" (parent := "local-structure") (uses := "def:pi0-to-totally-disconnected") (lean := "ConnectedComponents.spectralSpace_of_isPullback, ConnectedComponents.lift_bijective_of_isPullback, ConnectedComponents.isHomeomorph_lift_of_isPullback")
Let $`X` be a spectral space. Let
$$`\begin{CD} Y @>>> T \\ @VVV @VVV \\ X @>>> \pi_0(X) \end{CD}`
be a cartesian diagram in the category of topological spaces with $`T`
profinite. Then $`Y` is spectral and the canonical map $`\pi_0(Y) \to T` defined
in {bpref "def:pi0-to-totally-disconnected"}[] is an isomorphism.
(Stacks Project, [Tag 096C](https://stacks.math.columbia.edu/tag/096C), first part)
:::

:::proof "thm:cartesian-profinite" (uses := "thm:profinite-spectral, thm:pullback-spectral, thm:pi0-profinite, def:pi0-to-totally-disconnected, thm:pi0-to-totally-disconnected-injective")
By {bpref "thm:profinite-spectral"}[], $`T` is spectral. By
{bpref "thm:pi0-profinite"}[] $`\pi_0(X)` is Hausdorff. By
{bpref "thm:pullback-spectral"}[], $`Y` is spectral. Let
$`Y \to \pi_0(Y) \to T` be the canonical factorization in
{bpref "def:pi0-to-totally-disconnected"}[]. It is clear that $`\pi_0(Y) \to T`
is surjective. The fibres of $`Y \to T` are homeomorphic to the fibres of
$`X \to \pi_0(X)`. Hence these fibres are connected. It follows that
$`\pi_0(Y) \to T` is injective by
{bpref "thm:pi0-to-totally-disconnected-injective"}[]. We conclude that
$`\pi_0(Y) \to T` is a homeomorphism since it is a bijective map from a
quasi-compact space to a Hausdorff space by
`isHomeomorph_iff_continuous_bijective`.
:::

The following pure algebraic lemma will be used in
{bpref "thm:isom-of-identifies-local-rings-w-local-isom-pi0"}[].

:::lemma_ "thm:localization-isom-of-going-down" (parent := "local-structure") (lean := "Algebra.HasGoingDown.isLocalization_atPrime_of_subsingleton")
Let $`A \to B` be a ring map which has going down. Let $`\p \subset A` be a
prime ideal and let $`\q \subset B` be a prime ideal lying over $`\p`. Assume
that there is at most one prime of $`B` above every prime of $`A`. Then the
natural map $`B_{\p B} \to B_{\q}` is an isomorphism.
(Stacks Project, [Tag 00EA](https://stacks.math.columbia.edu/tag/00EA), (1) + (2)(a))
:::

:::proof "thm:localization-isom-of-going-down"
It suffices to show that the elements of $`B - \q` are all invertible in
$`B_{\p B}`. Suppose the contrary, let $`x \in B - \q` be an element not
invertible in $`B_{\p B}`. We can find a prime ideal $`\q' \subseteq \p B` of
$`B` containing $`x`. By going down there exists a prime $`\q'' \subseteq \q`
lying over $`\p' = A \cap \q'`. By the uniqueness of primes lying over $`\p'` we
see that $`\q' = \q''`, which contradicts the fact that $`x \notin \q`.
:::

:::definition "def:local-isomorphism" (parent := "local-structure") (lean := "Algebra.IsLocalIso, RingHom.IsLocalIso")
We say $`A \to B` is a *local isomorphism* if for every prime
$`\mathfrak{q} \subset B` there exists a $`g \in B`, $`g \notin \mathfrak{q}`
such that $`A \to B_g` induces an open immersion $`\Spec (B_g) \to \Spec (A)`.
(Stacks Project, [Tag 096E](https://stacks.math.columbia.edu/tag/096E) (1))
:::

:::definition "def:identify-local-rings" (parent := "local-structure") (lean := "RingHom.BijectiveOnStalks")
A ring map $`A \to B` *identifies local rings* if for every prime
$`\mathfrak{q} \subset B` the canonical map
$`A_{\varphi^{-1}(\mathfrak{q})} \to B_{\mathfrak{q}}` is an isomorphism.
(Stacks Project, [Tag 096E](https://stacks.math.columbia.edu/tag/096E) (2))
:::

:::lemma_ "thm:finite-product-identifies-local-rings" (parent := "local-structure") (uses := "def:identify-local-rings") (lean := "RingHom.BijectiveOnStalks.pi, RingHom.BijectiveOnStalks.prod")
The map $`A \to \prod_{i = 1}^{n} A_i` identifies local rings, if $`A \to A_i`
identifies local rings for all $`i`.
:::

:::lemma_ "thm:identifies-local-rings-composition" (parent := "local-structure") (uses := "def:identify-local-rings") (lean := "RingHom.BijectiveOnStalks.comp")
Let $`A \to B` and $`B \to C` be ring maps that identify local rings. Then the
composition $`A \to C` also identifies local rings.
:::

:::lemma_ "lemma:bijective-on-stalks-of-comp" (parent := "local-structure") (lean := "Algebra.BijectiveOnStalks.of_comp, RingHom.BijectiveOnStalks.of_comp")
Let $`A` be a ring and $`B \to C` be an $`A`-algebra map. Suppose both
$`A \to B` and $`A \to C` are bijective on stalks. Then $`B \to C` is bijective
on stalks.
(Stacks Project, [Tag 096D](https://stacks.math.columbia.edu/tag/096D))
:::

:::proof "lemma:bijective-on-stalks-of-comp"
Holds because the same holds for bijective maps of sets.
:::

:::definition "def:identifies-local-ring-to-top" (parent := "local-structure") (uses := "def:identify-local-rings, thm:identifies-local-rings-composition") (lean := "Algebra.BijectiveOnStalks.continuousMap_of_algHom")
Let $`A` be a ring and $`X = \Spec(A)`. Let $`\operatorname{ILR}_A` denote the
category of $`A`-algebras $`B` for which $`A \to B` identifies local rings, and
let $`\operatorname{Top}_X` denote the category of topological spaces over $`X`.

Define the functor
$$`F \colon \operatorname{ILR}_A \longrightarrow \operatorname{Top}_X`
by sending $`B` to $`\Spec(B)`.
(Stacks Project, [Tag 096L](https://stacks.math.columbia.edu/tag/096L))
:::

:::lemma_ "thm:identifies-local-ring-to-top-fully-faithful" (parent := "local-structure") (uses := "def:identifies-local-ring-to-top") (lean := "Algebra.BijectiveOnStalks.continuousMap_of_algHom_bijective")
Let $`A` be a ring. Set $`X = \Spec (A)`. The functor $`F` constructed in
{bpref "def:identifies-local-ring-to-top"}[],
$$`B \longmapsto \Spec (B),`
from the category of $`A`-algebras $`B` such that $`A \to B` identifies local
rings to the category of topological spaces over $`X` is fully faithful.
(Stacks Project, [Tag 096L](https://stacks.math.columbia.edu/tag/096L))
:::

:::proof "thm:identifies-local-ring-to-top-fully-faithful"
The functor $`F` is a composition of two functors:

1. The fully faithful functor from the category of $`A`-algebras $`B` for which
   $`A \to B` identifies local rings to the category of ringed spaces
   $`(Y, \mathcal{O}_Y)` over $`X = \Spec(A)` satisfying
   $`\mathcal{O}_Y = p^{-1}\mathcal{O}_X`, where $`p \colon Y \to X` is the
   structure map.
2. The functor sending a ringed space to its underlying topological space, and
   a morphism $`(f, f^\#)` to $`f`.

The second functor is fully faithful because $`f^\#` is always an isomorphism,
being given by the canonical identification
$`f^{-1}\mathcal{O}_Y \cong f^{-1}p^{-1}\mathcal{O}_X = q^{-1}\mathcal{O}_X \cong \mathcal{O}_Z`,
where $`p \colon Y \to X` and $`q \colon Z \to X` are the structure maps.
:::

:::definition "def:identifies-local-ring-hom-set-bijection" (parent := "local-structure") (uses := "def:identify-local-rings, thm:identifies-local-ring-to-top-fully-faithful") (lean := "Algebra.BijectiveOnStalks.algHomEquivContinuousMap")
Let $`A` be a ring and $`X = \Spec(A)`. Let $`A \to B` and $`A \to C` be two
$`A`-algebras that identify local rings. As a consequence of
{bpref "thm:identifies-local-ring-to-top-fully-faithful"}[], we have a bijective
map
$$`F : \Hom_{A\text{-alg}}(B, C) \to \Hom_{\mathrm{Top}_X}(\Spec(C), \Spec(B))`
sending $`f : B \to C` to the continuous map
$`\Spec(f) : \Spec(C) \to \Spec(B)` induced by $`f`.
:::

:::lemma_ "lemma:fg-localization-subsingleton-uniform-annihilator" (parent := "local-structure") (lean := "IsLocalizedModule.subsingleton_iff_exists_mem_smul_eq_zero")
Let $`R` be a commutative semiring, $`M` a finitely generated $`R`-module,
$`S \subseteq R` a submonoid and $`g \colon M \to M'` a localization of $`M` at
$`S`. Then $`M'` is the trivial module if and only if there exists $`t \in S`
such that $`t \cdot m = 0` for all $`m \in M`.
:::

:::lemma_ "lemma:etale-ind-spreads" (parent := "local-structure") (lean := "CategoryTheory.MorphismProperty.PreIndSpreads, CategoryTheory.MorphismProperty.exists_iso_pushout_of_isFinitelyPresentable, CategoryTheory.MorphismProperty.ind_comp_mem")
Let $`A = \colim_i A_i` be a filtered colimit of rings and let $`B` be an étale
(respectively, local isomorphism) $`A`-algebra. Then there exists an $`i` and
an étale (respectively, local isomorphism) $`A_i`-algebra $`B'` such that
$$`\begin{CD} A_i @>>> B' \\ @VVV @VVV \\ A @>>> B \end{CD}`
is a pushout diagram. In the formalisation this is packaged categorically as
the typeclass `PreIndSpreads P`, which yields stability of `ind P` under
composition for any property $`P` of finitely presentable morphisms without
requiring cancellation (`CommAlgCat.ind_of_forall_fg`,
`MorphismProperty.isStableUnderComposition_ind_of_finitePresentation`).
:::

:::proof "lemma:etale-ind-spreads"
Every étale algebra is of finite presentation, so it descends to a finitely
presented algebra over some stage $`A_i` by
`exists_iso_pushout_of_isFinitelyPresentable`. In the formalisation, étale
spreading is proved via Noetherian descent (`Algebra.Etale.exists_subalgebra_fg`
and `PreIndSpreads.of_isInitial`), while local-isomorphism spreading uses finite
open coverings by standard principal localisations.
:::

# ind-Zariski maps

:::definition "def:ind-Zariski" (parent := "local-structure") (uses := "def:local-isomorphism") (lean := "Algebra.IndZariski")
An $`R`-algebra $`S` is called *ind-Zariski* if $`S` can be written as a
filtered colimit $`S \simeq \colim S_i` with each $`R \to S_i` a local
isomorphism. A ring homomorphism $`f : R \to S` is called *ind-Zariski* if $`S`
is ind-Zariski as an $`R`-algebra via $`f`.
(Stacks Project, [Tag 096N](https://stacks.math.columbia.edu/tag/096N))
:::

The definition of ind-Zariski is slightly more general than
(Bhatt–Scholze, Definition 2.2.1(iv)), where it is defined as a filtered colimit
of finite products of principal localizations.

:::lemma_ "thm:ind-Zariski-identifies-local-rings" (parent := "local-structure") (uses := "def:ind-Zariski, def:identify-local-rings") (lean := "Algebra.IndZariski.bijectiveOnStalks_algebraMap, RingHom.IndZariski.bijectiveOnStalks")
Let $`A \to B` be an ind-Zariski ring map. Then it identifies local rings, i.e.
for every prime $`\mathfrak{q} \subset B` the canonical map
$`A_{\varphi^{-1}(\mathfrak{q})} \to B_{\mathfrak{q}}` is an isomorphism.
(Stacks Project, [Tag 096T](https://stacks.math.columbia.edu/tag/096T))
:::

:::lemma_ "thm:ind-Zariski-is-flat" (parent := "local-structure") (uses := "def:ind-Zariski") (lean := "Module.Flat.of_indZariski, RingHom.IndZariski.flat")
Let $`A \to B` be an ind-Zariski ring map. Then $`A \to B` is flat.
:::

:::proof "thm:ind-Zariski-is-flat"
An ind-Zariski ring map is a filtered colimit of local isomorphisms. A local
isomorphism is flat.
:::

:::lemma_ "lemma:ind-ind-Zariski" (parent := "local-structure") (uses := "def:ind-Zariski") (lean := "Algebra.IndZariski.of_colimitPresentation, RingHom.IndZariski.of_isColimit, Algebra.IndZariski.iff_ind_indZariski, RingHom.IndZariski.iff_ind_indZariski")
A filtered colimit of ind-Zariski algebras is ind-Zariski.
:::

:::proof "lemma:ind-ind-Zariski"
This follows from general theory, because local isomorphisms are of finite
presentation.
:::

:::lemma_ "lemma:ind-Zariski-products" (parent := "local-structure") (uses := "def:ind-Zariski") (lean := "Algebra.IndZariski.prod, RingHom.IndZariski.prod, Algebra.IndZariski.pi, RingHom.IndZariski.pi")
A finite product of ind-Zariski algebras is ind-Zariski.
:::

:::proof "lemma:ind-Zariski-products"
This is a consequence of the more general fact that if a property $`p` of ring
maps is stable under finite products, then Ind-$`p` is also stable under finite
products, since a finite product of filtered index categories is again filtered.

It suffices to show that being a local isomorphism is stable under finite
products. Suppose $`A \to B_i` is a local isomorphism for each $`i` for finitely
many $`i`'s. Every prime $`\q` in $`\prod_i B_i` is an extension prime ideal of
one of the factors, say $`B_0`. Since there exists $`f_0 \in B_0`,
$`f_0 \notin \q` such that $`A \to (B_0)_{f_0}` induces an open immersion,
localize $`\prod_i B_i` at the corresponding idempotent times this element
$`f_0` to obtain the desired result.
:::

:::lemma_ "thm:ind-Zariski-composition" (parent := "local-structure") (uses := "def:ind-Zariski") (lean := "Algebra.IndZariski.trans, RingHom.IndZariski.comp")
Let $`A \to B` and $`B \to C` be ind-Zariski ring maps. Then the composition
$`A \to C` is also ind-Zariski.
:::

:::lemma_ "lemma:ind-Zariski-localization" (parent := "local-structure") (lean := "Algebra.IndZariski.of_isLocalization")
Let $`A` be a ring and $`S \subseteq A` a multiplicative subset. Then
$`S^{-1}A` is ind-Zariski over $`A`.
:::

:::proof "lemma:ind-Zariski-localization"
$`S^{-1} A = \colim_{f \in S} A_f` and $`A \to A_f` is a local isomorphism.
:::

# Henselian objects and Henselisation

In this section we define a generalisation of the notion of a Henselian ring
and its Henselisation to an arbitrary category. Let $`\mathcal{C}` be a
category and $`P` a property of morphisms in $`\mathcal{C}`.

:::definition "def:p-henselian" (parent := "local-structure") (lean := "CategoryTheory.MorphismProperty.rlp, CategoryTheory.MorphismProperty.rlp_iff_exists_retraction")
A morphism $`f \colon X \to Y` is $`P`-*Henselian* if it has the right lifting
property against $`P` (`P.rlp f`). When $`P` is stable under cobase change and
admits pushouts, this is equivalent to requiring that for every factorisation
$`X \xrightarrow{u} Z \xrightarrow{v} Y` of $`f` with $`u` satisfying $`P`,
there exists a retraction $`s \colon Z \to X` of $`u` compatible with $`f`
(i.e. $`s \circ u = \mathrm{id}_X` and $`f \circ s = v`).
:::

:::theorem "thm:categorical-henselization" (parent := "local-structure") (uses := "def:p-henselian, lemma:etale-ind-spreads") (lean := "CategoryTheory.MorphismProperty.henselizationFunctor, CategoryTheory.MorphismProperty.isLeftKanExtension_henselizationFunctor, CategoryTheory.MorphismProperty.ind_henselizationLeft, CategoryTheory.MorphismProperty.rlp_henselizationRight, CategoryTheory.MorphismProperty.isWeakFactorizationSystem_ind_rlp, CategoryTheory.MorphismProperty.henselizationMap_mem_of_mem")
Let $`P` be a multiplicative morphism property of finitely presentable
morphisms in $`\mathcal{C}` satisfying pushouts, cobase-change stability,
left-cancellation (`HasOfPrecompProperty P`), and `PreIndSpreads P`. For each
object $`X`, the pointwise left Kan extension along the forgetful functor
from $`P`-morphisms out of $`X` defines a functor
$`H_P(X \to -) \colon \mathrm{Under}(X) \to \mathrm{Under}(X)` factoring every
morphism $`f \colon X \to Y` functorially as
$$`X \xrightarrow{\lambda_f} H_P(f) \xrightarrow{\rho_f} Y`
with $`\lambda_f \in \mathrm{ind}\,P` and $`\rho_f \in P^{\mathrm{rlp}}`.
Moreover, $`(\mathrm{ind}\,P, P^{\mathrm{rlp}})` forms an orthogonal (weak)
factorisation system on $`\mathcal{C}`, with unique lifts, and
$`H_P` preserves any morphism property $`Q` closed under cobase change and
filtered colimits (`henselizationMap_mem_of_mem`).
:::

:::proof "thm:categorical-henselization"
For a fixed $`f \colon X \to Y`, the comma category of $`P`-factorisations
$`X \xrightarrow{u} Z \xrightarrow{v} Y` is filtered because $`P` is closed
under pushouts and left-cancellation. Its colimit $`H_P(f)` is therefore
`ind P` over $`X` and computes the pointwise left Kan extension. Given a
$`P`-factorisation of $`\rho_f \colon H_P(f) \to Y`, spreading down to a finite
stage via `PreIndSpreads P` produces a compatible retraction, so
$`\rho_f \in P^{\mathrm{rlp}}`. Uniqueness of lifts follows from the fact that
the codiagonal of a $`P`-morphism lies in $`P`.
:::

:::lemma_ "ex:henselian-etale-henselian" (parent := "local-structure") (uses := "def:p-henselian") (lean := "HenselianLocalRing.iff_isHenselian_residue, RingHom.IsHenselian.henselianRing_ker, RingHom.IsZariskian.existsUnique_idempotent_lift")
A local ring $`(R, \mathfrak{m}, \kappa)` is Henselian if and only if the
projection $`R \to \kappa` is étale-Henselian. More generally, for any
étale-Henselian ring map $`f \colon R \to A`, the pair $`(R, \ker f)` is a
Henselian pair (`RingHom.IsHenselian.henselianRing_ker`), and any Zariskian
ring map lifts idempotents uniquely
(`RingHom.IsZariskian.existsUnique_idempotent_lift`).
:::

:::proof "ex:henselian-etale-henselian"
By (Stacks Project, [Tag 04GG](https://stacks.math.columbia.edu/tag/04GG)),
$`R` is Henselian if and only if for any étale ring map $`R \to S` and prime
$`\mathfrak{q}` of $`S` lying over $`\mathfrak{m}` with
$`\kappa = \kappa(\mathfrak{q})`, there exists a retraction $`S \to R` of
$`R \to S`.

Suppose $`R` is Henselian and let $`R \to S \to \kappa` be a factorisation of
$`R \to \kappa` with $`R \to S` étale. Then
$`\mathfrak{q} = \mathrm{ker}(S \to \kappa)` is a prime ideal of $`S` lying
above $`\mathfrak{m}`. The map $`\kappa \to \kappa(\mathfrak{q})` induced by
$`S \to \kappa` postcomposes with $`\kappa(\mathfrak{q}) \to \kappa` to the
identity of $`\kappa`. Hence $`\kappa(\mathfrak{q}) = \kappa` and by assumption,
$`R \to S` has a retraction.

Now assume that $`R \to \kappa` is étale-Henselian and let $`R \to S` be étale
and $`\mathfrak{q}` be a prime ideal of $`S` with
$`\kappa(\mathfrak{q}) = \kappa`. Hence the composition
$`R \to S \to \kappa(\mathfrak{q}) = \kappa` is a factorisation of
$`R \to \kappa`. Thus $`R \to S` has a retraction.
:::

:::definition "def:strictly-henselian-local-ring" (parent := "local-structure") (uses := "def:p-henselian") (lean := "IsStrictlyHenselianLocalRing")
A local ring $`(R, \mathfrak{m}, \kappa)` is *strictly henselian* if it is a
Henselian local ring whose residue field $`\kappa` is separably closed (which
is equivalent to requiring $`R \to \kappa \to \kappa^{\mathrm{sep}}` to be
étale-Henselian).
:::

The following lemma shows that our definition agrees with the one in
(Stacks Project, [Tag 04GF](https://stacks.math.columbia.edu/tag/04GF)).

:::lemma_ "lem:sh-iff-henselian-and-sep-closed" (parent := "local-structure") (uses := "def:strictly-henselian-local-ring") (lean := "isStrictlyHenselianLocalRing_iff_henselianLocalRing_and_isSepClosed")
A local ring $`(R, \mathfrak{m}, \kappa)` is strictly Henselian if and only if
it is Henselian and $`\kappa` is separably closed.
:::

:::proposition "thm:strictly-henselian-good-retraction" (parent := "local-structure") (uses := "def:strictly-henselian-local-ring")
Let $`(A, \m)` be a strictly henselian local ring. Let $`f : A \to B` be an
étale ring map with $`\n` a maximal ideal of $`B` lying over $`\m`. Then there
exists a retraction $`s : B \to A` of $`A \to B` such that $`\n = s^{-1}(\m)`.
:::

:::proof "thm:strictly-henselian-good-retraction"
Since $`B/\m B` is an étale algebra over the residue field $`k = A/\m`, it
splits as $`B/\m B \cong k_1 \times \cdots \times k_n` for finitely many finite
separable extensions $`k_i` of $`k`. Thus $`B/\n`, as a quotient of $`B/\m B`,
is also a finite separable extension of $`k`. Choose an inclusion
$`B/\n \hookrightarrow k^{\sep}`. The composition $`B \to B/\n \to k^{\sep}`
then factors $`A \to k^{\sep}` through $`B`. Since $`A \to k^{\sep}` is
étale-Henselian, there exists a retraction $`r : B \to A` of $`A \to B`. But
this retraction may not satisfy $`\n = r^{-1}(\m)`.

To solve this, notice that there are only finitely many prime ideals
$`\n_0 = \n, \n_1, \cdots, \n_k` of $`B` lying over $`\m` and they are all
maximal ideals (directly by the fact that
$`B/\m B \cong k_1 \times \cdots \times k_n`). Since
$`\bigcap_{i \ne 0} \n_i \nsubseteq \n` (otherwise one of $`\n_i \subseteq \n`
which is impossible), we can find an element $`b \in \n_i` for every $`i \ne 0`
that does not fall in $`\n`. We may replace $`(B, \n)` by $`(B_b, \n B_b)`, then
$`B` is still étale over $`A` and $`\n` is the only prime ideal of $`B` lying
over $`\m`. Then the section $`s_b : B_b \to A` given by the previous paragraph
satisfies $`\n B_b = s_b^{-1}(\m)`. Composition with the localization map
$`B \to B_b` gives the desired section $`s : B \to A`.
:::

:::proposition "thm:etale-over-strictly-henselian-localization-isom" (parent := "local-structure") (uses := "def:strictly-henselian-local-ring") (lean := "Algebra.WeaklyEtale.bijective_algebraMap_localization_atPrime")
Let $`A` be a strictly Henselian local ring and $`f : A \to B` an étale (or
more generally weakly étale) ring map. Suppose $`\n` is a maximal ideal of
$`B` lying over the maximal ideal $`\m` of $`A`. Then the induced map
$`A \to B_\n` is an isomorphism. In the formalisation this is deduced directly
from the weakly étale local rigidity theorem ({bpref "thm:weakly-etale-over-sh"}[]).
:::

:::proof "thm:etale-over-strictly-henselian-localization-isom" (uses := "thm:strictly-henselian-good-retraction")
Let $`s : B \to A` be the section given by
{bpref "thm:strictly-henselian-good-retraction"}[] for the pair $`(B, \n)`.
Localizing at $`\m`, we obtain maps $`f_\m \colon A = A_\m \to B_\m` and
$`s_\m \colon B_\m \to A`, and we write $`f' \colon A \to B_\n` for the
composition of $`f_\m` with the localization $`B_\m \to B_\n`. A map
$`s' \colon B_\n \to A` with $`s' \circ (B_\m \to B_\n) = s_\m` exists by the
universal property of localization, since $`\n = s^{-1}(\m)`. Moreover, $`s'`
is a section of $`f'`.

Since $`f_\m` is étale and $`s_\m` is a section of $`f_\m`, it follows that
$`s_\m` is also étale by the cancellation property of étale maps. Thus $`s'`,
being a composition of a localization and an étale map, is flat. As a flat local
ring homomorphism, $`s'` is faithfully flat and hence injective. Since $`s'` is
also a section of $`f'`, it is surjective. Therefore, $`s'` is an isomorphism,
and the composition $`A \to B_\n` is an isomorphism.
:::

# Ind-étale ring maps

:::definition "def:ind-etale" (parent := "local-structure") (lean := "Algebra.IndEtale, RingHom.IndEtale")
An $`R`-algebra $`S` is *ind-étale* if it is a filtered colimit of étale
$`R`-algebras. We say a ring homomorphism $`f \colon R \to S` is *ind-étale* if
$`S` is ind-étale as an $`R`-algebra via $`f`.
(Stacks Project, [Tag 097I](https://stacks.math.columbia.edu/tag/097I))
:::

:::lemma_ "thm:ind-etale-comp" (parent := "local-structure") (uses := "def:ind-etale") (lean := "Algebra.IndEtale.trans, RingHom.IndEtale.comp")
Let $`A \to B` and $`B \to C` be ring maps. If $`A \to B` and $`B \to C` are
ind-étale, then $`A \to C` is ind-étale.
(Stacks Project, [Tag 0BSI](https://stacks.math.columbia.edu/tag/0BSI))
:::

:::lemma_ "lemma:ind-etale-weakly-etale" (parent := "local-structure") (uses := "def:ind-etale") (lean := "Algebra.IndEtale.weaklyEtale")
An ind-étale ring map is weakly étale.
(Stacks Project, [Tag 097K](https://stacks.math.columbia.edu/tag/097K))
:::

:::proof "lemma:ind-etale-weakly-etale"
Flatness passes to filtered colimits. For flatness of the multiplication map
$`B \otimes_A B \to B` it suffices, by the purity criterion, that its kernel is
generated by idempotents: every element of the kernel is defined at some étale
stage $`B_i`, where the kernel of $`B_i \otimes_A B_i \to B_i` is generated by
a single idempotent.
:::

:::lemma_ "thm:ind-etale-base-change" (parent := "local-structure") (uses := "def:ind-etale") (lean := "RingHom.IndEtale.isStableUnderBaseChange")
Let $`A \to B` be an ind-étale ring map. For any ring map $`A \to C`, the base
change $`C \to B \otimes_A C` is ind-étale.
(Stacks Project, [Tag 0BSH](https://stacks.math.columbia.edu/tag/0BSH))
:::

:::lemma_ "lemma:ind-ind-etale" (parent := "local-structure") (uses := "def:ind-etale") (lean := "Algebra.IndEtale.of_colimitPresentation, RingHom.IndEtale.iff_ind_indEtale, RingHom.IndEtale.of_isColimit, Algebra.IndEtale.iff_ind_indEtale")
Let $`B = \colim_i B_i` be a filtered colimit of ind-étale $`A`-algebras. Then
$`B` is an ind-étale $`A`-algebra.
:::

:::proof "lemma:ind-ind-etale"
This follows from general theory, because étale maps are of finite presentation.
:::

:::lemma_ "thm:ind-Zariski-is-ind-etale" (parent := "local-structure") (uses := "def:ind-Zariski, def:ind-etale") (lean := "Algebra.IndEtale.of_indZariski, RingHom.IndZariski.indEtale")
Let $`A \to B` be an ind-Zariski ring map. Then $`A \to B` is ind-étale.
:::

:::proof "thm:ind-Zariski-is-ind-etale"
An ind-Zariski ring map is a filtered colimit of local isomorphisms. A local
isomorphism is étale.
:::

# w-local spaces

:::definition "def:w-local-space" (parent := "local-structure") (lean := "WLocalSpace")
A topological space $`X` is *w-local* if it satisfies:

1. $`X` is spectral,
2. every point specializes to a unique closed point,
3. the subspace $`X^c` of closed points is closed.

(Bhatt–Scholze, Definition 2.1.1; Stacks Project,
[Tag 096A](https://stacks.math.columbia.edu/tag/096A))
:::

:::definition "def:w-local-space-map" (parent := "local-structure") (uses := "def:w-local-space") (lean := "IsWLocalMap")
Let $`X` and $`Y` be w-local spaces. A morphism $`f \colon X \to Y` is *w-local*
if it is spectral and the image of closed points $`f(X^c) \subseteq Y^c`.
(Bhatt–Scholze, Definition 2.1.1; Stacks Project,
[Tag 096A](https://stacks.math.columbia.edu/tag/096A))
:::

:::definition "def:w-purely-local-space-map" (parent := "local-structure")
Let $`X` and $`Y` be w-local spaces. A morphism $`f \colon X \to Y` is
*w-purely-local* if $`f^{-1}(Y^c) = X^c`.
:::

Obviously, every w-purely-local morphism is w-local.

:::lemma_ "thm:w-local-map-composition" (parent := "local-structure") (uses := "def:w-local-space, def:w-local-space-map") (lean := "IsWLocalMap.comp")
Let $`f \colon X \to Y` and $`g \colon Y \to Z` be w-local maps between w-local
spaces. Then the composition $`g \circ f \colon X \to Z` is w-local.
:::

:::lemma_ "lemma:generalization-specialization-closed" (parent := "local-structure") (uses := "def:generalization") (lean := "StableUnderSpecialization.generalizationHull_of_wLocalSpace")
Let $`X` be w-local and $`Z \subseteq X` a subset closed under specialization.
Then the generalization $`Z^g` in $`X` is still closed under specialization.
:::

:::proof "lemma:generalization-specialization-closed"
Let $`x \rightsquigarrow y` in $`X` with $`x \in Z^g`. Then $`x` specializes to
some $`z \in Z`, which in turn specializes to a unique closed point $`c` in $`X`
because $`X` is w-local. Because $`Z` is stable under specialization,
$`c \in Z`. Also $`y` specializes to a unique closed point $`c'` in $`X` and by
uniqueness we have $`c' = c \in Z`. Hence $`y \in Z^g`.
:::

:::lemma_ "lemma:w-local-specialization-closed" (parent := "local-structure") (uses := "def:w-local-space") (lean := "Topology.IsEmbedding.wLocalSpace_of_stableUnderSpecialization_range")
Let $`X` be w-local and $`Z \subseteq X` a subset closed under specialization.
If $`Z` is spectral, it is w-local and the inclusion $`Z \to X` maps closed
points to closed points.
:::

:::proof "lemma:w-local-specialization-closed" (uses := "lemma:embedding-specializations")
Since $`Z` is closed under specializations, we have $`Z^c = X^c \cap Z`. In
particular $`Z^c` is closed in $`Z` and $`Z \to X` preserves closed points. By
{bpref "lemma:embedding-specializations"}[], specializations in $`Z` are the
same as specializations in $`X`. Since $`Z` is closed under specializations,
every point in $`Z` specializes to a unique closed point in $`X` and therefore
in $`Z`.
:::

:::lemma_ "thm:closed-subspace-w-local" (parent := "local-structure") (uses := "def:w-local-space, def:w-local-space-map") (lean := "Topology.IsClosedEmbedding.wLocalSpace")
Let $`X` be a w-local space. Then every closed subspace $`Y \subseteq X` is
w-local. Moreover, the inclusion map $`Y \to X` is w-local.
(Stacks Project, [Tag 096B](https://stacks.math.columbia.edu/tag/096B))
:::

:::proof "thm:closed-subspace-w-local" (uses := "lemma:w-local-specialization-closed")
This follows from {bpref "lemma:w-local-specialization-closed"}[], because
closed subsets are stable under specialization. The inclusion $`Y \to X` is
spectral as a closed embedding and hence w-local by the lemma.
:::

:::lemma_ "lemma:profinite-disj-clopen-separation" (parent := "local-structure") (lean := "totallyDisconnectedSpace_iff_totallySeparatedSpace, exists_isClopen_of_totally_separated") (tags := "mathlib")
Let $`X` be a profinite topological space and $`x, y \in X` be distinct. Then
there exist $`U, V \subseteq X` open and closed such that $`X = U \coprod V` and
$`x \in U`, $`y \in V`.
:::

:::proof "lemma:profinite-disj-clopen-separation"
Write $`X = \lim_{i \in I} X_i` as a directed limit of finite discrete spaces.
Let $`\pi_i \colon X \to X_i` be the projection maps. A base of the open sets of
$`X` is given by the preimages $`\pi_i^{-1}(\{z\})` for $`z \in X_i` and
$`i \in I`. Every open set in this base is also closed, because its complement
is a finite union of such sets.

Choose an open subset in this base containing $`x` but not $`y`, say
$`U = \pi_{i_0}^{-1}(\{z_0\})` for some $`i_0 \in I` and $`z_0 \in X_{i_0}`.
Then $`V = X - U` is also open and closed, and we have $`X = U \coprod V` with
$`x \in U` and $`y \in V`.
:::

:::lemma_ "lemma:spectral-closed-points-profinite" (parent := "local-structure") (lean := "SpectralSpace.totallySeparatedSpace")
Let $`X` be a spectral space such that every point is closed. Then $`X` is
profinite.
(Stacks Project, [Tag 0905](https://stacks.math.columbia.edu/tag/0905), (6) ⟹ (1))
:::

:::proof "lemma:spectral-closed-points-profinite" (uses := "lemma:spectral-constructible-closed-closed")
Since every point is closed, there are no nontrivial specializations between
points. By part (2) of {bpref "lemma:spectral-constructible-closed-closed"}[],
all constructible subsets of $`X` are closed. In particular, every compact open
subset is also closed. Since $`X` is spectral, thus T0, for any two points there
is a quasi-compact open (also closed) containing exactly one of them. Thus $`X`
is profinite by `isTotallyDisconnected_of_isClopen_set`.
:::

:::lemma_ "lemma:w-local-closed-points-profinite" (parent := "local-structure") (uses := "def:w-local-space") (lean := "WLocalSpace.spectralSpace_closedPoints, WLocalSpace.t1Space_closedPoints, WLocalSpace.CompactSpace_closedPoints")
Let $`X` be a w-local space. Then the set of closed points $`X^c` of $`X` is
profinite.
:::

:::proof "lemma:w-local-closed-points-profinite" (uses := "lemma:spectral-closed-points-profinite")
It is a closed subspace of a spectral space, hence spectral. Therefore it is
profinite by {bpref "lemma:spectral-closed-points-profinite"}[].
:::

:::lemma_ "lemma:spectral-generalization-intersection-open" (parent := "local-structure") (uses := "def:generalization") (lean := "generalizationHull.eq_sInter_of_isCompact")
Let $`X` be a spectral space and $`E \subseteq X` a quasi-compact subset. Then
the generalization $`E^g` is an intersection of quasi-compact open subsets.
(Stacks Project, [Tag 0A31](https://stacks.math.columbia.edu/tag/0A31), (3) ⟹ (4))
:::

:::proof "lemma:spectral-generalization-intersection-open"
Let $`X` be a spectral space and let $`W` denote $`E^g`. Since every point of
$`W` specializes to a point of $`E` we see that an open of $`W` which contains
$`E` is equal to $`W`. Hence since $`E` is quasi-compact, so is $`W`. If
$`x \in X`, $`x \notin W`, then $`Z = \overline{\{x\}}` is disjoint from $`W`.
Since $`W` is quasi-compact we can find a quasi-compact open $`U` (since there
is an open basis of quasi-compact opens of $`X` and finitely many of them
suffice to cover $`W`) with $`W \subset U` and $`U \cap Z = \emptyset`. We
conclude that $`W` is an intersection of quasi-compact open subsets.
:::

:::definition "def:constructible-topology" (parent := "local-structure") (lean := "constructibleTopology") (tags := "mathlib")
Let $`X` be a topological space. The *constructible topology* on $`X` is the
topology with subbase of opens the sets $`U` and $`X - U` for all quasi-compact
opens $`U` of $`X`.
(Stacks Project, [Tag 08YF](https://stacks.math.columbia.edu/tag/08YF))
:::

In other words, a subset of $`X` is open in the constructible topology if and
only if it is a union of finite intersections of sets of the form $`U` or
$`X - U` for a quasi-compact open $`U`.

:::lemma_ "lemma:spectral-constructible-quasi-compact" (parent := "local-structure") (uses := "def:constructible-topology") (lean := "compactSpace_withConstructibleTopology") (tags := "mathlib")
Let $`X` be a spectral space. Then $`X` is quasi-compact in the constructible
topology.
(Stacks Project, [Tag 0901](https://stacks.math.columbia.edu/tag/0901))
:::

:::proof "lemma:spectral-constructible-quasi-compact"
Let $`\mathfrak{B}` be the set of subsets of $`X` that are quasi-compact open or
the complement of a quasi-compact open. By definition of the constructible
topology and the Alexander subbasis theorem, it suffices to show that every
covering $`X = \bigcup_{i \in I} B_i` with $`B_i \in \mathfrak{B}` has a finite
subcover. Since for every $`B \in \mathfrak{B}` also $`X - B \in \mathfrak{B}`,
it suffices to show: If $`\{B_i\}_{i \in I}` is a family of elements of
$`\mathfrak{B}` such that all finite subfamilies have non-empty intersection,
then $`\bigcap_{i \in I} B_i` is non-empty.

Let $`\mathcal{S}` be the set of families in $`\mathfrak{B}` that are pairwise
unequal, have non-empty finite intersections and empty intersection. For the
sake of contradiction, suppose $`\mathcal{S}` is non-empty. If we equip
$`\mathcal{S}` with the ordering by subset inclusion, Zorn's Lemma yields a
maximal family $`\{B_i\}_{i \in I} \in \mathcal{S}`.

Let $`I' \subseteq I` be the indices such that $`B_i` is closed and set
$`Z = \bigcap_{i \in I'} B_i`. This is a closed and non-empty subset of $`X`,
because $`X` is quasi-compact and all finite intersections are non-empty by
assumption. Note that for any $`i_1, \ldots, i_n \in I` the intersection
$`\bigcap_{a=1}^n B_{i_a}` is quasi-compact, hence
$`Z \cap \bigcap_{a=1}^n B_{i_a}` is non-empty by the same argument.

Suppose $`Z = Z' \cup Z''` is reducible with $`Z', Z'' \subsetneq Z` closed.
Because $`X` is a spectral space, there exist quasi-compact opens
$`U', U'' \subseteq X` with $`U' \cap Z'` non-empty, $`U'' \cap Z''` non-empty
and $`U' \cap Z'' = \emptyset = U'' \cap Z'`. Then set
$`B' = X - U' \in \mathfrak{B}` and $`B'' = X - U'' \in \mathfrak{B}`. We claim
that $`\{B_i\}_{i \in I}` with $`B'` or $`B''` added is still in
$`\mathcal{S}`. Suppose this is not the case. Then there exist finitely many
indices $`i_a` and $`j_b` in $`I` such that
$$`B' \cap \bigcap_{a=1}^n B_{i_a} = \emptyset = B'' \cap \bigcap_{b=1}^m B_{j_b}.`
By construction, $`Z \subseteq B' \cup B''`, so in particular
$$`Z \cap \bigcap_{a=1}^n B_{i_a} \cap \bigcap_{b=1}^m B_{j_b} = \emptyset,`
which is a contradiction. Hence $`\{B_i\}_{i \in I}` is not maximal, also a
contradiction. So $`Z` is irreducible. But for every $`i \in I - I'`, the set
$`B_i` is open and hence the non-empty open $`Z \cap B_i` of $`Z` contains the
unique generic point of $`Z`. Hence
$`\bigcap_{i \in I} B_i = Z \cap \bigcap_{i \in I - I'} B_i` is non-empty,
which is again a contradiction.
:::

:::lemma_ "lemma:spectral-constructible-closed-closed" (parent := "local-structure") (uses := "def:constructible-topology") (lean := "exists_specializes_of_isClosed_constructibleTopology_of_mem_closure, IsClosed.of_isClosed_constructibleTopology")
Let $`X` be a spectral space and $`E \subseteq X` a subset closed in the
constructible topology.

1. If $`x \in \overline{E}`, then $`x` is the specialization of a point in
   $`E`.
2. If $`E` is stable under specialization, then $`E` is closed.

(Stacks Project, [Tag 0903](https://stacks.math.columbia.edu/tag/0903))
:::

:::proof "lemma:spectral-constructible-closed-closed" (uses := "lemma:spectral-constructible-quasi-compact")
It suffices to show the first claim. Let $`x \in \overline{E}` and let
$`\{U_i\}_{i \in I}` be the set of quasi-compact open neighbourhoods of $`x`.
Since $`X` is spectral, these form a neighbourhood basis of $`x`, so
$`\bigcap_{i \in I} U_i` is the set of generalizations of $`x`. It hence
suffices to show that $`\bigcap_{i \in I} U_i \cap E` is non-empty. Indeed, as
$`X` is quasi-separated, any finite intersection of the $`U_i` is another one
and since $`x \in \overline{E}`, the intersection $`U_i \cap E` is non-empty for
all $`i`. Since $`U_i \cap E` is closed in the constructible topology for all
$`i` and $`X` is quasi-compact in the constructible topology by
{bpref "lemma:spectral-constructible-quasi-compact"}[], the intersection
$`\bigcap_{i \in I} U_i \cap E` is non-empty.
:::

:::lemma_ "lemma:w-local-generalization-closed-closed" (parent := "local-structure") (uses := "def:w-local-space, def:generalization") (lean := "isClosed_generalizationHull_of_wLocalSpace")
Let $`X` be a w-local space and $`Z \subseteq X` a closed subset. Then $`Z^g` is
closed.
:::

:::proof "lemma:w-local-generalization-closed-closed" (uses := "lemma:spectral-generalization-intersection-open, lemma:generalization-specialization-closed, lemma:spectral-constructible-closed-closed")
Since $`Z` is closed, it is quasi-compact. Hence by
{bpref "lemma:spectral-generalization-intersection-open"}[], we see that $`Z^g`
is closed in the constructible topology as an intersection of quasi-compact
opens. Since $`Z` is stable under specialization, the same holds for $`Z^g` by
{bpref "lemma:generalization-specialization-closed"}[]. Thus by
{bpref "lemma:spectral-constructible-closed-closed"}[], the claim follows.
:::

:::lemma_ "thm:closed-points-isom-pi0" (parent := "local-structure") (uses := "def:w-local-space") (lean := "WLocalSpace.isHomeomorph_connectedComponents_closedPoints")
Let $`X` be a w-local space. Then the composition $`X^c \to X \to \pi_0(X)` is
a homeomorphism, where $`X^c` denotes the closed points of $`X`.
(Stacks Project, [Tag 0968](https://stacks.math.columbia.edu/tag/0968))
:::

:::proof "thm:closed-points-isom-pi0" (uses := "thm:pi0-profinite, lemma:w-local-closed-points-profinite, lemma:profinite-disj-clopen-separation, def:generalization, lemma:w-local-generalization-closed-closed")
Since $`X^c` is quasi-compact and $`\pi_0(X)` is Hausdorff by
{bpref "thm:pi0-profinite"}[], it suffices to show the map is bijective. To show
injectivity let $`x, y \in X^c` be distinct. Since $`X^c` is profinite
({bpref "lemma:w-local-closed-points-profinite"}[]), there exist open and closed
subsets $`U_0, V_0 \subseteq X^c` such that $`X^c = U_0 \coprod V_0` by
{bpref "lemma:profinite-disj-clopen-separation"}[]. Let $`U = U_0^g` and
$`V = V_0^g`. Because $`X` is w-local, we get $`X = U \coprod V` as sets. By
{bpref "lemma:w-local-generalization-closed-closed"}[], both $`U` and $`V` are
closed and therefore also both open. Hence $`x` and $`y` lie in distinct
connected components of $`X`, so the images in $`\pi_0(X)` are distinct.

Since every connected component is closed, it is quasi-compact and hence
contains a closed point. Thus the map is surjective.
:::

:::lemma_ "thm:cartesian-profinite-w-local" (parent := "local-structure") (uses := "def:w-local-space, def:w-local-space-map") (lean := "ConnectedComponents.wlocalSpace_of_isPullback, ConnectedComponents.isWLocalMap_of_isPullback, ConnectedComponents.preimage_closedPoints_eq_closedPoints_of_isPullback")
Let $`X` be a spectral space. Let
$$`\begin{CD} Y @>>> T \\ @VVV @VVV \\ X @>>> \pi_0(X) \end{CD}`
be a cartesian diagram in the category of topological spaces with $`T`
profinite. If moreover $`X` is w-local, then $`Y` is w-local, $`Y \to X` is
w-local, and the set of closed points of $`Y` is the inverse image of the set of
closed points of $`X`.
(Stacks Project, [Tag 096C](https://stacks.math.columbia.edu/tag/096C), second part)
:::

:::proof "thm:cartesian-profinite-w-local" (uses := "thm:pullback-spectral, thm:cartesian-profinite, thm:closed-points-isom-pi0")
We know that $`Y` is spectral and $`T = \pi_0(Y)` by
{bpref "thm:cartesian-profinite"}[]. Assume $`X` is w-local and let
$`X^c \subset X` be its closed points. The inverse image $`Y^c \subset Y` of
$`X^c` maps bijectively onto $`T`, since $`X^c \to \pi_0(X)` is a bijection by
{bpref "thm:closed-points-isom-pi0"}[]. (Note that we do not yet know whether
$`Y^c` is the set of closed points of $`Y`.) Moreover, $`Y^c` is quasi-compact
as a closed subset of the spectral space $`Y`. Hence $`Y^c \to \pi_0(Y) = T` is
a homeomorphism by `isHomeomorph_iff_continuous_bijective`
(Stacks Project, [Tag 08YE](https://stacks.math.columbia.edu/tag/08YE)). It
follows that all points of $`Y^c` are closed in $`Y`: if some $`y \in Y^c`
specialized to a distinct closed point $`y'` (which also falls in $`Y^c` since
$`Y^c` is closed), then both would map to the same point in $`T`, contradicting
the bijectivity of $`Y^c \to T`.

Conversely, if $`y \in Y` is a closed point, then it is closed in its fibre over
$`T`, and its image $`x \in X` is closed in the corresponding (homeomorphic)
fibre of $`X \to \pi_0(X)`. Since a point in a w-local space is closed if and
only if it is closed in its connected component (which is closed), we have
$`x \in X^c`, so $`y \in Y^c`. Thus $`Y^c` is exactly the set of closed points
of $`Y`. Moreover, since $`Y^c \cong T`, each connected component contains a
unique closed point, and for each $`y \in Y^c` the set of generalizations of
$`y` is precisely the fibre of $`Y \to \pi_0(Y)` (as any generalization of $`y`
lies in the same connected component with $`y`). The lemma follows.
:::

# w-local rings

:::definition "def:w-local-ring" (parent := "local-structure") (uses := "def:w-local-space") (lean := "IsWLocalRing")
A ring $`A` is *w-local* if $`\Spec(A)` is w-local.
(Bhatt–Scholze, Definition 2.2.1(i))
:::

:::definition "def:w-local-ring-map" (parent := "local-structure") (uses := "def:w-local-ring, def:w-local-space, def:w-local-space-map") (lean := "RingHom.IsWLocal")
A ring map $`f \colon A \to B` between w-local rings is *w-local* if the induced
map of w-local spaces $`\Spec(f) : \Spec(B) \to \Spec(A)` is w-local.
(Bhatt–Scholze, Definition 2.2.1(iii))
:::

:::lemma_ "thm:surjective-w-local-ring" (parent := "local-structure") (uses := "def:w-local-ring") (lean := "IsWLocalRing.of_surjective")
If $`A \to B` is a surjective ring map and $`A` is w-local, then $`B` is
w-local.
:::

:::proof "thm:surjective-w-local-ring" (uses := "thm:closed-subspace-w-local")
This is {bpref "thm:closed-subspace-w-local"}[].
:::

:::lemma_ "thm:w-local-set-decomposition" (parent := "local-structure") (uses := "def:w-local-ring") (lean := "WLocalSpace.isHomeomorph_connectedComponents_closedPoints, WLocalSpace.closedPointsHomeomorph")
Let $`A` be a w-local ring. Then $`\Spec (A)` is set theoretically the disjoint
union of the spectra of the local rings at closed points.
:::

:::proof "thm:w-local-set-decomposition"
This follows from the fact that every point specializes to a unique closed point
and the spectrum of the local ring at a point is the set of all points
specializing to it.
:::

:::lemma_ "thm:isom-of-identifies-local-rings-bijective" (parent := "local-structure") (uses := "def:identify-local-rings") (lean := "RingHom.BijectiveOnStalks.bijective_of_bijective")
Let $`A \to B` be a ring map such that

1. $`A \to B` identifies local rings, and
2. $`\Spec (B) \to \Spec (A)` is bijective.

Then $`A \to B` is an isomorphism.
:::

:::proof "thm:isom-of-identifies-local-rings-bijective" (uses := "thm:localization-isom-of-going-down")
Since $`A \to B` is flat (can be checked on stalks of $`B`), it has going down.
Thus {bpref "thm:localization-isom-of-going-down"}[] shows for any prime
$`\q \subset B` lying over $`\p \subset A` we have $`B_{\q} = B_{\p B}`. Since
$`B_{\q} = A_{\p}` by assumption, we see that $`A_{\p} = B_{\p B}` for all
primes $`\p` of $`A`. Thus $`A = B` since being an isomorphism can be checked
locally on $`A`.
:::

:::lemma_ "thm:isom-of-identifies-local-rings-w-local-isom-pi0" (parent := "local-structure") (uses := "def:identify-local-rings, def:w-local-ring, def:w-local-ring-map") (lean := "RingHom.IsWLocal.bijective_of_bijective")
Let $`A \to B` be a w-local ring map between w-local rings such that

1. $`A \to B` identifies local rings, and
2. $`\pi_0(\Spec (B)) \to \pi_0(\Spec (A))` is bijective.

Then $`A \to B` is an isomorphism.
(Stacks Project, [Tag 097E](https://stacks.math.columbia.edu/tag/097E))
:::

:::proof "thm:isom-of-identifies-local-rings-w-local-isom-pi0" (uses := "thm:closed-points-isom-pi0, thm:w-local-set-decomposition, thm:isom-of-identifies-local-rings-bijective")
By {bpref "thm:isom-of-identifies-local-rings-bijective"}[], it suffices to show
that $`Y = \Spec (B) \to X = \Spec (A)` is bijective. Let $`X^c \subset X` and
$`Y^c \subset Y` be the sets of closed points. By assumption $`Y^c` maps into
$`X^c` and the induced map $`Y^c \to X^c` is a bijection since
{bpref "thm:closed-points-isom-pi0"}[] holds. By
{bpref "thm:w-local-set-decomposition"}[], we see that both $`X` and $`Y`, as
sets, are disjoint unions of the spectra of the local rings at closed points. As
$`A \to B` identifies local rings, $`Y \to X` is a bijection.
:::

The goal of the remaining part of this section is to show that for every ring
$`A`, there exists a faithfully flat, ind-Zariski $`A`-algebra $`A_{w}` with
$`A_w` w-local. We construct this via the generalized Henselization along a ring
homomorphism into a product of residue fields.

:::definition "def:henselian-along" (parent := "local-structure") (uses := "def:p-henselian") (lean := "RingHom.IsHenselianAlong, RingHom.IsZariskian, RingHom.IsHenselian")
Specialising {bpref "def:p-henselian"}[] to $`\mathcal{C} = \mathrm{CommRing}`:
for a morphism property $`P` of commutative rings, a ring homomorphism
$`f \colon R \to A` is *$`P`-Henselian* (`RingHom.IsHenselianAlong P f`) if it
has the right lifting property against $`P`. We call $`f` *Zariskian* when $`P`
is local isomorphisms and *Henselian* when $`P` is étale ring maps.
:::

:::definition "def:henselization-along" (parent := "local-structure") (uses := "def:henselian-along, thm:categorical-henselization") (lean := "HenselizationAlong, HenselizationAlong.toBase, HenselizationAlong.ind_mem, HenselizationAlong.isHenselianAlong_toBase")
Specialising {bpref "thm:categorical-henselization"}[] to
$`\mathrm{CommRing}`: for a ring homomorphism $`R \to A`, the *generalized
$`P`-Henselization* $`H_P(R \to A)` is the filtered colimit of all
$`P`-algebras over $`R` equipped with an $`R`-algebra map to $`A`. It is
ind-$`P` over $`R` and its canonical map to $`A` is $`P`-Henselian.
:::

:::definition "def:w-localization" (parent := "local-structure") (uses := "def:henselization-along") (lean := "HenselizationAlong.ZariskizationCover")
For a ring $`A`, we define $`A_w` to be the generalized Zariskization
$`H_{\mathrm{locIso}}(A \to \prod_{\mathfrak{p} \in \spec{A}} \kappa(\mathfrak{p}))`.
:::

:::lemma_ "lemma:w-localization-ind-Zariski" (parent := "local-structure") (uses := "def:w-localization") (lean := "HenselizationAlong.indZariski")
The $`A`-algebra $`A_w` is ind-Zariski.
:::

:::corollary "cor:w-localization-w-local" (parent := "local-structure") (uses := "def:w-localization, def:w-local-ring") (lean := "RingHom.IsZariskian.isWLocalRing, HenselizationAlong.isWLocalRing, RingHom.IsZariskian.extremallyDisconnected_connectedComponents, HenselizationAlong.extremallyDisconnected_connectedComponents")
Let $`A` be a ring. More generally, if $`H \to \prod_{i \in I} K_i` is any
Zariskian ring homomorphism into a product of fields, then $`H` is w-local and
$`\pi_0(\spec{H})` is extremally disconnected (every subset of $`I` lifts
uniquely to an idempotent of $`H`). In particular, $`A_w` is w-local with
extremally disconnected $`\pi_0(\spec{A_w})`.
:::

:::lemma_ "lemma:w-localization-faithfully-flat" (parent := "local-structure") (uses := "def:w-localization") (lean := "HenselizationAlong.faithfullyFlat_of_exists_comap")
The $`A`-algebra $`A_w` is faithfully flat.
:::

:::definition "def:w-localization-map" (parent := "local-structure") (uses := "def:henselization-along") (lean := "HenselizationAlong.mapRingHom")
Given a ring homomorphism $`f \colon R \to S` and an $`S`-algebra $`A`,
functoriality of generalized Henselization induces a canonical map
$`H_P(R \to A) \to H_P(S \to A)` over $`A`.
:::

# w-strictly-local rings

:::definition "def:w-strictly-local-ring" (parent := "local-structure") (uses := "def:w-local-ring, def:strictly-henselian-local-ring") (lean := "IsWStrictlyLocalRing")
A ring $`A` is *w-strictly local* if $`A` is w-local, and every local ring of
$`A` at a maximal ideal is strictly henselian.
(Bhatt–Scholze, Definition 2.2.1(ii))
:::

The goal of this section is to show that every ring $`A` admits a faithfully
flat, ind-étale algebra $`B` that is w-strictly-local.

:::lemma_ "thm:ind-etale-strictly-henselian-localization-isom" (parent := "local-structure") (uses := "def:ind-etale, def:strictly-henselian-local-ring, def:identify-local-rings") (lean := "Algebra.WeaklyEtale.bijective_algebraMap_localization_atPrime")
Let $`A` be a strictly henselian local ring. Let $`A \to B` be an ind-étale
(or more generally weakly étale) ring map. Let $`\n` be a maximal ideal of $`B`
lying over the maximal ideal $`\m` of $`A`. Then the map $`A \to B_\n` is an
isomorphism.
:::

:::proof "thm:ind-etale-strictly-henselian-localization-isom" (uses := "thm:etale-over-strictly-henselian-localization-isom, lemma:ind-etale-weakly-etale")
Write $`B = \colim_i B_i` as a filtered colimit of étale $`A`-algebras $`B_i`.
Since localization commutes with colimits, we have
$`B_\n = \colim_i (B_i)_{\n_i}` where $`\n_i` is the restriction of $`\n` to
$`B_i`. Then use {bpref "thm:etale-over-strictly-henselian-localization-isom"}[]
to conclude each $`(B_i)_{\n_i}` is isomorphic to $`A`.
:::

:::lemma_ "lemma:commalgcat-colimits" (parent := "local-structure") (lean := "CommAlgCat.preservesColimitsOfShape_tensorLeft, CommAlgCat.preservesFilteredColimitsOfSize_forget_commRingCat, CommAlgCat.preservesFilteredColimitsOfSize_forget_algCat, AlgCat.preservesFilteredColimitsOfSize_forget_moduleCat")
Let $`R` be a commutative ring.

* The forgetful functors from commutative $`R`-algebras to $`R`-algebras and
  from $`R`-algebras to $`R`-modules preserve filtered colimits.
* The forgetful functor from commutative $`R`-algebras to commutative rings
  preserves filtered colimits.
* Tensoring on the left with an $`R`-algebra preserves colimits on the category
  of commutative $`R`-algebras.
:::

:::lemma_ "lemma:ind-faithfully-flat" (parent := "local-structure") (lean := "Module.Flat.of_colimitPresentation, Module.FaithfullyFlat.of_colimitPresentation, Module.Flat.iff_ind_flat, Module.FaithfullyFlat.iff_ind_faithfullyFlat, RingHom.Flat.iff_ind_flat, RingHom.FaithfullyFlat.iff_ind_faithfullyFlat, RingHom.Flat.of_isColimit, RingHom.FaithfullyFlat.of_isColimit")
Let $`B = \colim_i B_i` be a filtered colimit of (faithfully) flat
$`A`-algebras. Then $`B` is (faithfully) flat over $`A`.
:::

:::proof "lemma:ind-faithfully-flat" (uses := "lemma:commalgcat-colimits")
Because colimits commute with tensor products, ind-flat is flat. One also checks
that pro-surjective is surjective, hence the claim.
:::

:::lemma_ "lemma:field-local-ind-etale" (parent := "local-structure") (uses := "def:ind-etale") (lean := "Algebra.IndEtale.isSeparable")
Let $`k` be a field and $`A` an ind-étale, local $`k`-algebra. Then $`A` is a
separable algebraic field extension of $`k`.
:::

:::proof "lemma:field-local-ind-etale"
Let $`A = \colim_i A_i` such that $`A_i` is an étale $`k`-algebra for all $`i`.
Let $`\mathfrak{m}` be the maximal ideal of $`A`. Since localization commutes
with colimits, we obtain
$`A = A_{\mathfrak{m}} = \colim_i (A_i)_{\mathfrak{m}_i}` where
$`\mathfrak{m}_i` is the restriction of $`\mathfrak{m}` to $`A_i`. Since $`A_i`
is étale over $`k`, it is a finite product of finite separable extensions of
$`k`, hence $`(A_i)_{\mathfrak{m}_i}` is a finite separable extension of $`k`.
Since a filtered colimit of finite separable extensions is an algebraic
separable extension, we conclude.
:::

:::proposition "prop:ind-etale-residue-fields" (parent := "local-structure") (uses := "def:ind-etale") (lean := "Algebra.IndEtale.isSeparable_residueField")
Let $`f \colon A \to B` be ind-étale. Then $`f` induces separable algebraic
extensions on residue fields.
:::

:::proof "prop:ind-etale-residue-fields" (uses := "lemma:field-local-ind-etale")
Let $`\mathfrak{q}` be a prime ideal of $`B` lying over
$`\mathfrak{p} \subseteq A`. Write $`B = \colim_i B_i` as a filtered colimit of
étale $`A`-algebras. Every element $`s \in B` lifts to some $`s_i \in B_i`, and
the composition
$$`\kappa(\mathfrak{p}) \otimes_A B_i \to \kappa(\mathfrak{q})`
is an algebra homomorphism from the étale $`\kappa(\mathfrak{p})`-algebra
$`\kappa(\mathfrak{p}) \otimes_A B_i` to the local ring
$`\kappa(\mathfrak{q})`, so by {bpref "lemma:field-local-ind-etale"}[] the image
of $`s` in $`\kappa(\mathfrak{q})` is separable over $`\kappa(\mathfrak{p})`. A
general element of $`\kappa(\mathfrak{q})` is a ratio of two such images, and
separability passes to ratios via the separable closure.
:::

:::proposition "thm:ind-etale-w-strictly-local-cover" (parent := "local-structure") (uses := "def:w-strictly-local-ring, def:ind-etale, def:henselization-along") (lean := "HenselizationAlong.WContractibleCover, RingHom.IsHenselian.isWStrictlyLocalRing")
For any ring $`A`, there exists an ind-étale faithfully flat $`A`-algebra $`B`
with $`B` w-strictly local (in fact w-contractible), given directly by the
generalized Henselization
$`H_{\text{ét}}(A \to \prod_{\mathfrak{p} \in \spec{A}} \overline{\kappa(\mathfrak{p})})`.
(Stacks Project, [Tag 097X](https://stacks.math.columbia.edu/tag/097X))
:::

:::definition "def:colim-open-closed-localizations" (parent := "local-structure") (lean := "WContractification.RestrictClopen.map, WContractification.Restriction.diag, WContractification.Restriction")
Let $`A` be a ring, $`X = \Spec(A)`, and $`T \subset \pi_0(X)`. Define the ring
$`A_T` by
$$`A_T := \colim_{W} A_W,`
where $`W` runs over all open and closed subsets of $`X` containing the inverse
image $`Z` of $`T`, and $`A \to A_W` is the localization of $`A` at $`W`.
(Stacks Project, [Tag 097C](https://stacks.math.columbia.edu/tag/097C))
:::

:::lemma_ "thm:colim-open-closed-localizations-surj-ind-zariski" (parent := "local-structure") (uses := "def:colim-open-closed-localizations, def:ind-Zariski") (lean := "WContractification.Restriction.indZariski, WContractification.Restriction.algebraMap_surjective, WContractification.Restriction.range_algebraMap_specComap, WContractification.Restriction.isClosedEmbedding_algebraMap_specComap")
Let $`A` be a ring, $`X = \Spec(A)`, and $`T \subset \pi_0(X)` a closed subset.
Then the map $`A \to A_T` from
{bpref "def:colim-open-closed-localizations"}[] is a surjective ind-Zariski
ring map, and the induced morphism $`\Spec(A_T) \to \Spec(A)` restricts to a
homeomorphism of $`\Spec(A_T)` onto the inverse image of $`T` in $`X`.
(Stacks Project, [Tag 097C](https://stacks.math.columbia.edu/tag/097C))
:::

:::proof "thm:colim-open-closed-localizations-surj-ind-zariski" (uses := "thm:intersection-closed-open-iff")
Each $`A \to A_W` is a localization at an idempotent. Passing to filtered
colimits, $`A \to A_T` is surjective and ind-Zariski.

When $`T` is closed, its inverse image $`Z` is a closed union of connected
components. By {bpref "thm:intersection-closed-open-iff"}[], we have
$$`Z = \bigcap_{Z \subseteq W,\ W \text{ open and closed}} W.`
Thus, $`\Spec(A_T) = \varprojlim_W W` is homeomorphic to $`Z` via the natural
map.
:::

In the following series of constructions, we will modify the connected
components of a spectrum to match a given profinite space as in
(Stacks Project, [Tag 097D](https://stacks.math.columbia.edu/tag/097D)).

:::definition "def:modify-pi0-finite" (parent := "local-structure") (uses := "def:colim-open-closed-localizations, thm:pi0-prod, thm:pi0-isom") (lean := "WContractification.Pullback")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`f : T \to \pi_0(X)` be a continuous map. Let $`S` be a finite discrete
quotient of $`T` with quotient map $`q : T \to S`. Define the ring $`A^f_{q}` as
follows: let $`Z = \operatorname{Im} (T \to \pi_0(X) \times S = \pi_0(\Spec (A^{S})))`,
where $`A^{S} = \prod_{s \in S} A`, and let
$$`A^f_{q} := (A^{S})_{Z}`
be the $`A^S`-algebra as in {bpref "def:colim-open-closed-localizations"}[].
:::

:::lemma_ "thm:modify-pi0-finite-properties" (parent := "local-structure") (uses := "def:modify-pi0-finite, def:ind-Zariski, def:identify-local-rings") (lean := "WContractification.Pullback.indZariski, WContractification.Pullback.bijectiveOnStalks_algebraMap")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`f : T \to \pi_0(X)` be a continuous map. Let $`S` be a finite discrete
quotient of $`T` with quotient map $`q : T \to S`. Then the $`A^S`-algebra
defined in {bpref "def:modify-pi0-finite"}[] viewed as $`A`-algebra through
$`A \to A^S \to A^f_{q}` is ind-Zariski. In particular, it identifies local
rings. The map $`A^S \to A^f_{q}` induces a homeomorphism of
$`\Spec (A^f_{q})` onto
$`(X \times S) \times_{\pi_0(X) \times S} Z = X \times_{\pi_0(X)} Z`.
:::

:::proof "thm:modify-pi0-finite-properties" (uses := "thm:ind-Zariski-identifies-local-rings, thm:colim-open-closed-localizations-surj-ind-zariski, thm:ind-Zariski-composition, lemma:ind-Zariski-products")
The map $`A \to A^S` is ind-Zariski by
{bpref "lemma:ind-Zariski-products"}[] and $`A^S \to A^f_{q}` is also
ind-Zariski by
{bpref "thm:colim-open-closed-localizations-surj-ind-zariski"}[]. The
composition $`A \to A^f_{q}` is therefore ind-Zariski as well by
{bpref "thm:ind-Zariski-composition"}[]. By
{bpref "thm:ind-Zariski-identifies-local-rings"}[], $`A \to A^f_{q}` identifies
local rings. The last sentence is a direct consequence of
{bpref "thm:colim-open-closed-localizations-surj-ind-zariski"}[].
:::

:::definition "def:modify-pi0-transition-map" (parent := "local-structure") (uses := "def:modify-pi0-finite, def:identify-local-rings, def:identifies-local-ring-hom-set-bijection")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`f : T \to \pi_0(X)` be a continuous map. Let $`S` and $`S'` be finite
discrete spaces and let $`q : T \to S` and $`q' : T \to S'` be quotient maps.
Let $`g : S' \to S` be a map such that $`q = g \circ q'`. Let
$`Z \subseteq \pi_0(\Spec (A^{S})) \times S` and
$`Z' \subseteq \pi_0(\Spec (A^{S'})) \times S'` be the images of $`T` under the
maps induced by $`q` and $`q'` respectively. Then $`g` induces a map
$`Z' \to Z` and a map
$`\tilde{g} : \Spec (A^{f}_{q'}) \cong X \times_{\pi_0(X)} Z' \to X \times_{\pi_0(X)} Z \cong \Spec (A^{f}_{q})`.

Since both maps $`A \to A^f_{q}` and $`A \to A^{f}_{q'}` identify local rings,
by the bijection in {bpref "def:identifies-local-ring-hom-set-bijection"}[] we
can find a transition ring map
$$`t_{g}: A^f_{q} \to A^{f}_{q'}`
that induces the topological map $`\tilde{g}` between the spectra.
:::

:::lemma_ "thm:modify-pi0-transition-map-compatible" (parent := "local-structure") (uses := "def:modify-pi0-transition-map")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`f : T \to \pi_0(X)` be a continuous map. Let $`S`, $`S'` and $`S''` be
finite discrete spaces and let $`q : T \to S`, $`q' : T \to S'` and
$`q'' : T \to S''` be quotient maps. Let $`g : S' \to S` and $`g' : S'' \to S'`
be maps such that $`q = g \circ q'` and $`q' = g' \circ q''`. Then the
transition maps defined in {bpref "def:modify-pi0-transition-map"}[] satisfy
$$`t_{g'} \circ t_{g} = t_{g \circ g'}.`
:::

:::proof "thm:modify-pi0-transition-map-compatible" (uses := "thm:modify-pi0-finite-properties, def:identifies-local-ring-hom-set-bijection")
Both maps $`t_{g'} \circ t_{g}` and $`t_{g \circ g'}` induce the same
topological map between the spectra by construction. Since all maps involved
identify local rings by {bpref "thm:modify-pi0-finite-properties"}[], by fully
faithfulness in {bpref "def:identifies-local-ring-hom-set-bijection"}[] we
conclude that they are equal.
:::

:::definition "def:modify-pi0-profinite" (parent := "local-structure") (uses := "def:colim-open-closed-localizations") (lean := "WContractification.PullbackProfinite, LocallyConstant.homeomorphPrimeSpectrum, LocallyConstant.instIndZariski")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`f : T \to \pi_0(X)` be a continuous map. In the formalisation, rather
than assembling transition maps over finite discrete quotients as in
(Stacks Project, [Tag 097D](https://stacks.math.columbia.edu/tag/097D)), we
directly form the ind-Zariski $`A`-algebra $`C(T, A)` of locally constant
functions $`T \to A` (whose spectrum is homeomorphic to $`T \times X` via
`LocallyConstant.homeomorphPrimeSpectrum`) and apply clopen restriction
({bpref "def:colim-open-closed-localizations"}[]) to the closed graph of
$`f` in $`T \times \pi_0(X) \cong \pi_0(\Spec(C(T, A)))`.
(Stacks Project, [Tag 097D](https://stacks.math.columbia.edu/tag/097D))
:::

:::lemma_ "thm:modify-pi0-profinite-properties" (parent := "local-structure") (uses := "def:modify-pi0-profinite, def:ind-Zariski") (lean := "WContractification.PullbackProfinite.indZariski, WContractification.PullbackProfinite.isPullback")
Let $`A` be a ring and let $`X = \Spec (A)`. Let $`T` be a profinite space and
let $`T \to \pi_0(X)` be a continuous map. Then the $`A`-algebra
$`A^f_{\pi_0}` defined in {bpref "def:modify-pi0-profinite"}[] is ind-Zariski.
Let $`Y = \Spec (A^f_{\pi_0})`. Then $`\pi_0(Y) \cong T` and the diagram
$$`\begin{CD} Y @>>> T \\ @VVV @VVV \\ X @>>> \pi_0(X) \end{CD}`
is cartesian in the category of topological spaces.
(Stacks Project, [Tag 097D](https://stacks.math.columbia.edu/tag/097D))
:::

:::proof "thm:modify-pi0-profinite-properties" (uses := "thm:modify-pi0-finite-properties, lemma:ind-ind-Zariski, thm:cartesian-profinite")
By {bpref "thm:modify-pi0-finite-properties"}[] we see that each
$`A \to A^f_{q_i}` is ind-Zariski, thus $`A^f_{\pi_0}` is ind-Zariski by
{bpref "lemma:ind-ind-Zariski"}[]. We have a canonical cartesian diagram
$$`\begin{CD} \Spec (A^f_{q_i}) @>>> Z_i \\ @VVV @VVV \\ X @>>> \pi_0(X) \end{CD}`
for every $`i`. Because $`T = \lim Z_i` and
$`Y = \Spec (A^f_{\pi_0}) = \lim \Spec (A^f_{q_i})`, the space $`Y` fits into
the cartesian diagram
$$`\begin{CD} Y @>>> T \\ @VVV @VVV \\ X @>>> \pi_0(X) \end{CD}`
of topological spaces. By {bpref "thm:cartesian-profinite"}[] we conclude that
$`T = \pi_0(Y)`.
:::

:::lemma_ "thm:ff-identifies-local-rings-plus-c-has-retraction-if" (parent := "local-structure") (uses := "def:w-local-ring, def:extremally-disconnected, def:identify-local-rings") (lean := "exists_retraction_of_bijectiveOnStalks")
Let $`A` be a ring. If the following two conditions hold:

1. $`A` is w-local, and
2. $`\pi_0(\operatorname{Spec}(A))` is extremally disconnected.

Then every faithfully flat ring map $`A \to B` identifying local rings with
$`B` w-local and whose closed points of $`\Spec (B)` are exactly $`V(IB)` has a
retraction.
(Stacks Project, [Tag 09AZ](https://stacks.math.columbia.edu/tag/09AZ), second
part in the proof of (3) ⟹ (1))
:::

:::proof "thm:ff-identifies-local-rings-plus-c-has-retraction-if" (uses := "thm:closed-points-isom-pi0, thm:extremally-disconnected-projective, def:colim-open-closed-localizations, thm:colim-open-closed-localizations-surj-ind-zariski, thm:surjective-w-local-ring, thm:ind-Zariski-identifies-local-rings, thm:w-local-map-composition, thm:identifies-local-rings-composition, thm:isom-of-identifies-local-rings-w-local-isom-pi0")
Let $`A \to B` be faithfully flat and identifying local rings, with $`B`
w-local and whose closed points of $`\Spec (B)` are exactly $`V(IB)`. We will
show that $`A \to B` has a retraction.

Choose a continuous section to the surjective continuous map
$`V(IB) \to V(I)`. This is possible because
$`V(I) = \Spec(A)^c \cong \pi_0(\Spec(A))` (by
{bpref "thm:closed-points-isom-pi0"}[]) is extremally disconnected, see
{bpref "thm:extremally-disconnected-projective"}[]. The image is a closed
subspace $`T \subset \pi_0(\Spec(B)) \cong V(IB)` (being the continuous image of
the quasi-compact space $`V(I)`) that maps homeomorphically onto
$`\pi_0(\Spec(A))`.

Let $`B \to B_T` be the ring map from
{bpref "def:colim-open-closed-localizations"}[], which is surjective and
ind-Zariski by
{bpref "thm:colim-open-closed-localizations-surj-ind-zariski"}[]. It also
induces a homeomorphism $`\pi_0(\Spec(B_T)) \cong T \cong \pi_0(\Spec(A))`.
Moreover, by {bpref "thm:surjective-w-local-ring"}[], $`B_T` is w-local and
$`B \to B_T` is w-local. Since ind-Zariski maps identify local rings
({bpref "thm:ind-Zariski-identifies-local-rings"}[]), the composition
$`A \to B \to B_T` remains w-local ({bpref "thm:w-local-map-composition"}[])
and identifies local rings
({bpref "thm:identifies-local-rings-composition"}[]). Therefore, by
{bpref "thm:isom-of-identifies-local-rings-w-local-isom-pi0"}[], $`A \to B_T`
is an isomorphism.
:::

# w-contractible rings

:::definition "def:w-contractible-ring" (parent := "local-structure") (lean := "IsWContractibleRing")
A ring $`A` is *w-contractible* if it is w-strictly local and
$`\pi_0(\spec{A})` is extremally disconnected.
(Bhatt–Scholze, Definition 2.4.1)
:::

We will see that if a ring $`A` is w-contractible, every faithfully flat,
ind-étale map $`A \to B` has a retraction. To show this we will perform a series
of reductions.

:::lemma_ "thm:ind-etale-plus-c-has-retraction-if-w-contractible" (parent := "local-structure") (uses := "def:w-contractible-ring, def:extremally-disconnected, def:ind-etale") (lean := "IsWContractibleRing.exists_retraction_of_zeroLocus_map_eq_closedPoints")
Let $`A` be w-contractible and $`I \subseteq A` an ideal cutting out the set
$`X^c` of closed points in $`X = \spec{A}`. Then every faithfully flat
ind-étale map $`A \to B` with $`B` w-local and whose closed points of
$`\Spec (B)` are exactly $`V(IB)` has a retraction.
:::

:::proof "thm:ind-etale-plus-c-has-retraction-if-w-contractible" (uses := "thm:ind-etale-base-change, thm:ind-etale-strictly-henselian-localization-isom, thm:ff-identifies-local-rings-plus-c-has-retraction-if")
Let $`A \to B` be a faithfully flat ind-étale map with $`B` w-local and such
that the closed points of $`\Spec(B)` are exactly $`V(IB)`. In this case,
$`A \to B` identifies local rings. To justify this, it suffices to check the
condition at the maximal ideals of $`B`, which lie over maximal ideals of $`A`
since they map to $`V(I) = (\Spec(A))^c`. Since $`A` is w-strictly local, the
local rings of $`A` at its maximal ideals are strictly Henselian.

Now fix a maximal ideal $`\mathfrak{n}` of $`B` and let
$`\mathfrak{m} = \mathfrak{n} \cap A` be its preimage in $`A`, which is a
maximal ideal. By base change to $`A_{\mathfrak{m}}` and applying
{bpref "thm:ind-etale-base-change"}[], we reduce to the case where $`B` is
ind-étale over a strictly Henselian local ring $`A`, with a maximal ideal
$`\mathfrak{n}` lying over the maximal ideal $`\mathfrak{m}` of $`A`. We then
want to show $`B_{\mathfrak{n}} \cong A`. This follows from
{bpref "thm:ind-etale-strictly-henselian-localization-isom"}[].

Having established that $`A \to B` identifies local rings, we conclude by
{bpref "thm:ff-identifies-local-rings-plus-c-has-retraction-if"}[] that it
admits a retraction.
:::

:::proposition "thm:w-contractible-retraction" (parent := "local-structure") (uses := "def:w-contractible-ring, def:w-strictly-local-ring, def:extremally-disconnected") (lean := "IsWContractibleRing.exists_retraction")
If $`A` is w-contractible, every ind-étale, faithfully flat map $`A \to B` has
a retraction.
(Stacks Project, [Tag 0982](https://stacks.math.columbia.edu/tag/0982), (3) ⟹ (2))
:::

:::proof "thm:w-contractible-retraction" (uses := "def:henselization-along, thm:ind-Zariski-is-ind-etale, thm:ind-etale-comp, thm:ind-etale-plus-c-has-retraction-if-w-contractible")
With {bpref "thm:ind-etale-plus-c-has-retraction-if-w-contractible"}[], it
suffices to replace $`B` by an ind-Zariski $`B`-algebra $`C` that is faithfully
flat over $`A`, w-local, and whose closed points are $`V(IC)`. Take $`C` to be
the generalized Zariskization
$`H_{\mathrm{locIso}}(B \to \prod_{\mathfrak{q} \in V(IB)} \kappa(\mathfrak{q}))`.
:::

:::lemma_ "thm:ind-etale-w-contractible-cover-of-w-strictly-local" (parent := "local-structure") (uses := "def:w-contractible-ring, def:w-strictly-local-ring, def:ind-etale") (lean := "exists_isWContractibleRing_of_isWStrictlyLocal")
If a ring $`C` is w-strictly local, then there exists an ind-Zariski faithfully
flat $`C`-algebra $`D` with $`D` w-contractible.
:::

:::proof "thm:ind-etale-w-contractible-cover-of-w-strictly-local" (uses := "thm:extremally-disconnected-cover, def:modify-pi0-profinite, thm:modify-pi0-profinite-properties, thm:cartesian-profinite-w-local, thm:ind-Zariski-identifies-local-rings")
Choose an extremally disconnected space $`T` and a surjective continuous map
$`T \to \pi_0(\operatorname{Spec}(C))` by
{bpref "thm:extremally-disconnected-cover"}[]. ($`T` can be chosen as
$`\beta((\pi_0(\operatorname{Spec}(C)))^{\mathrm{disc}})`.) Note that $`T` is
profinite. By {bpref "thm:modify-pi0-profinite-properties"}[],
{bpref "def:modify-pi0-profinite"}[] gives an ind-Zariski ring map $`C \to D`
such that $`\pi_0(\Spec (D)) \to \pi_0(\Spec (C))` realizes
$`T \to \pi_0(\Spec (C))` and such that
$$`\begin{CD} \operatorname{Spec}(D) @>>> \pi_0(\operatorname{Spec}(D)) \\ @VVV @VVV \\ \operatorname{Spec}(C) @>>> \pi_0(\operatorname{Spec}(C)) \end{CD}`
is cartesian in the category of topological spaces.

Following {bpref "thm:cartesian-profinite-w-local"}[], we note that
$`\Spec (D)` is w-local, that $`\Spec (D) \to \Spec (C)` is w-local, and that
the set of closed points of $`\Spec (D)` is the inverse image of the set of
closed points of $`\Spec (C)`.

Thus it is still true that the local rings of $`D` at its maximal ideals are
strictly henselian (as they are isomorphic to the local rings at the
corresponding maximal ideals of $`C` by
{bpref "thm:ind-Zariski-identifies-local-rings"}[]). Hence $`D` is
w-contractible.
:::

:::theorem "thm:ind-etale-w-contractible-cover-exists" (parent := "local-structure") (uses := "def:w-contractible-ring, def:ind-etale") (lean := "exists_isWContractibleRing, HenselizationAlong.WContractibleCover")
For any ring $`A`, there exists an ind-étale faithfully flat $`A`-algebra $`D`
with $`D` w-contractible.
(Bhatt–Scholze, Theorem 2.4.9; Stacks Project,
[Tag 0983](https://stacks.math.columbia.edu/tag/0983))
:::

:::proof "thm:ind-etale-w-contractible-cover-exists" (uses := "thm:ind-etale-w-strictly-local-cover, cor:w-localization-w-local")
In the formalisation this is proved in a single step without modifying
$`\pi_0`: take
$$`D = H_{\text{ét}}\!\Bigl(A \to \prod_{\mathfrak{p} \in \spec{A}} \overline{\kappa(\mathfrak{p})}\Bigr)`
(`HenselizationAlong.WContractibleCover`). The canonical map
$`D \to \prod_{\mathfrak{p}} \overline{\kappa(\mathfrak{p})}` is étale-Henselian
(hence also Zariskian), so $`D` is simultaneously w-strictly local
({bpref "thm:ind-etale-w-strictly-local-cover"}[]) and has extremally
disconnected $`\pi_0(\spec{D})` ({bpref "cor:w-localization-w-local"}[]).
Faithful flatness follows because every prime of $`A` lifts via the
corresponding factor $`\overline{\kappa(\mathfrak{p})}`. (Alternatively,
{bpref "thm:ind-etale-w-contractible-cover-of-w-strictly-local"}[] also
upgrades any w-strictly local ring to a w-contractible one via an ind-Zariski
cover.)
:::

:::corollary "cor:ind-etale-retraction-cover-exists" (parent := "local-structure") (uses := "def:ind-etale") (lean := "exists_forall_exists_retraction, RingHom.IsHenselian.exists_retraction_of_indEtale_faithfullyFlat")
For any ring $`A`, there exists an ind-étale faithfully flat $`A`-algebra $`B`
such that every ind-étale faithfully flat map $`B \to C` has a retraction.
:::

:::proof "cor:ind-etale-retraction-cover-exists" (uses := "thm:ind-etale-w-contractible-cover-exists, thm:w-contractible-retraction")
This follows directly from {bpref "thm:ind-etale-w-contractible-cover-exists"}[]
and {bpref "thm:w-contractible-retraction"}[] (and even more directly from the
right lifting property of $`H_{\text{ét}}(A \to \prod_{\mathfrak{p}} \overline{\kappa(\mathfrak{p})})`
in `RingHom.IsHenselian.exists_retraction_of_indEtale_faithfullyFlat`).
:::
