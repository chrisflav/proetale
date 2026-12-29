import Verso
import VersoManual
import VersoBlueprint
import Proetale.Replete.Basic
import Proetale.Replete.WeaklyContractible
import Proetale.Replete.Abelian
import Proetale.Replete.Site
import Proetale.Replete.ExtLimit

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Replete categories" =>

Let $`\mathcal{C}` be a category with limits. By $`\mathrm{Ab}(\mathcal{C})`
we denote its abelian group objects.

:::group "replete"
Replete categories, coherent objects, and weakly contractible objects,
following Section 3 of Bhatt–Scholze.
:::

:::author "proetale_project" (name := "Proétale Project")
:::

:::definition "def:replete" (parent := "replete") (lean := "CategoryTheory.IsReplete")
We say $`\mathcal{C}` is *replete* if epimorphisms are stable under sequential
limits, i.e., if $`(F_n)_{n \in \mathbb{N}}` is an inverse system in
$`\mathcal{C}` such that $`F_{n+1} \to F_n` is an epimorphism for all
$`n \in \mathbb{N}`, then $`\lim F_n \to F_n` is an epimorphism for all
$`n \in \mathbb{N}`. (Bhatt–Scholze, Definition 3.1.1)
:::

The following examples are all not needed later, but are useful to gain some
intuition for {bpref "def:replete"}[repleteness].

* The category of sets is replete (Bhatt–Scholze, Example 3.1.4).
* Let $`k` be a field and $`\bar k` a separable closure of $`k`. Then the
  category of sheaves on the small étale site of $`\operatorname{Spec} k` is
  replete if and only if $`\bar k` is a finite extension of $`k`
  (Bhatt–Scholze, Example 3.1.5).
* The category of fpqc sheaves, i.e., sheaves on the big fpqc site, is replete
  (Bhatt–Scholze, Example 3.1.7).

:::lemma_ "lemma:replete-lim-lim-epi" (parent := "replete")
Let $`\mathcal{C}` be {uses "def:replete"}[replete] and let
$`(F_n)_{n \in \mathbb{N}} \to (G_n)_{n \in \mathbb{N}}` be a morphism of
inverse systems in $`\mathcal{C}`. If $`F_n \to G_n` and
$`F_{n+1} \to F_n \times_{G_n} G_{n+1}` are epimorphisms for each
$`n \in \mathbb{N}`, then $`\lim F_n \to \lim G_n` is an epimorphism.
(Bhatt–Scholze, Lemma 3.1.8)
:::

:::proposition "prop:replete-products-exact" (parent := "replete") (uses := "lemma:replete-lim-lim-epi") (lean := "CategoryTheory.EnoughProjectives.hasExactLimitsOfShape_discrete")
If $`\mathcal{C}` is replete, countable products are exact (AB4*). In the
formalisation, exactness of products in abelian categories is established
directly from `EnoughProjectives` (which applies to abelian pro-étale sheaves).
(Bhatt–Scholze, Proposition 3.1.9)
:::

:::proposition "prop:lim-exact-replete" (parent := "replete") (uses := "prop:replete-products-exact, lemma:replete-lim-lim-epi") (lean := "CategoryTheory.IsReplete.shortExact_limMap, CategoryTheory.IsReplete.shortExact_telescope")
Let $`\mathcal{B}` be a replete abelian category with exact countable products.
If $`0 \to (F_n) \to (G_n) \to (H_n) \to 0` is a levelwise short exact sequence
of inverse systems in $`\mathcal{B}` such that $`(F_n)` has epimorphic
transition maps, then
$$`0 \to \lim F_n \to \lim G_n \to \lim H_n \to 0`
is short exact (`IsReplete.shortExact_limMap`). Likewise, for any inverse
system $`(G_n)` with epimorphic transition maps, the Milnor telescope sequence
$$`0 \to \lim G_n \to \prod_n G_n \xrightarrow{\mathrm{id} - \mathrm{shift}} \prod_n G_n \to 0`
is short exact (`IsReplete.shortExact_telescope`), expressing
$`\lim G_n \cong \mathrm{R}\lim G_n`.
(Bhatt–Scholze, Proposition 3.1.10)
:::

# Coherent objects

:::definition "def:compact-object" (parent := "replete")
An object $`X` of $`\mathcal{C}` is *compact* if the top element of the poset
of subobjects of $`X` is a *compact element*.
:::

:::definition "def:stable-object" (parent := "replete")
An object $`X` of $`\mathcal{C}` is *stable* if for all compact $`Y` and
morphisms $`Y \to X`, the fiber product $`Y \times_X Y` is compact.
:::

:::definition "def:coherent-object" (parent := "replete") (uses := "def:stable-object, def:compact-object")
An object $`X` of $`\mathcal{C}` is *coherent* if it is compact and stable.
:::

# Weakly contractible categories

From now on, we assume that pullbacks in $`\mathcal{C}` preserve epimorphisms.
For example this holds in abelian categories and (pre)topoi.

:::definition "def:weakly-contractible" (parent := "replete") (lean := "CategoryTheory.WeaklyContractible")
An object $`F` of $`\mathcal{C}` is called *weakly contractible* if every
epimorphism $`G \to F` has a section. We say $`\mathcal{C}` has *enough weakly
contractible objects*, if every object admits an epimorphism from a weakly
contractible one. (Bhatt–Scholze, Definition 3.2.1)
:::

:::lemma_ "remark:wc-projective" (parent := "replete") (uses := "def:weakly-contractible") (lean := "CategoryTheory.Projective.iff_forall_isSplitEpi_of_hasPullbacks")
Under our assumptions on $`\mathcal{C}`, an object $`F` is weakly contractible
if and only if it is projective.
:::

:::definition "def:lwc" (parent := "replete") (uses := "def:coherent-object, def:weakly-contractible")
We say $`\mathcal{C}` is *locally weakly contractible*, if each $`X` in
$`\mathcal{C}` admits an epimorphism from the coproduct of $`Y_i`, where
$`Y_i` is coherent and weakly contractible.
(Bhatt–Scholze, Definition 3.2.1)
:::

If $`\mathcal{C}` is {bpref "def:lwc"}[locally weakly contractible], it has
enough weakly contractible objects: the coproduct of projective objects is
projective. For example, the category of sets is locally weakly contractible.

:::lemma_ "lemma:wc-epi-criterion" (parent := "replete") (uses := "def:weakly-contractible") (lean := "CategoryTheory.EnoughProjectives.epi_iff_forall_projective")
Let $`\mathcal{C}` have enough weakly contractible objects and $`F \to G` be a
morphism. Then $`F \to G` is an epimorphism if and only if for every weakly
contractible $`Y` in $`\mathcal{C}`, the induced map
$`F(Y) = \mathrm{Hom}(Y, F) \to \mathrm{Hom}(Y, G) = G(Y)` is surjective.
:::

:::proof "lemma:wc-epi-criterion"
Choose an epimorphism $`e \colon P \to G` where $`P` is weakly contractible
and lift that to $`P \to F`.
:::

:::proposition "prop:wc-replete" (parent := "replete") (uses := "def:weakly-contractible, def:replete") (lean := "CategoryTheory.EnoughProjectives.isReplete")
If $`\mathcal{C}` has enough weakly contractible objects, it is replete.
:::

:::proof "prop:wc-replete"
This follows from {uses "lemma:wc-epi-criterion"}[], the fact that
$`\mathrm{Hom}(Y, -)` commutes with limits and the corresponding statement in
the category of sets.
:::

# Enough projectives on sites and abstract $`\mathrm{Ext}` limits

The formalisation isolates two general categorical theorems in `Proetale.Replete`
that apply to arbitrary sites and abelian categories (and are compatible with
general pro-sites beyond the étale case):

:::proposition "prop:site-enough-projectives" (parent := "replete") (uses := "def:weakly-contractible") (lean := "CategoryTheory.Sheaf.projective_freeAbelianSheaf_iff, CategoryTheory.Sheaf.enoughProjectives_of_coverDense")
Let $`\iota \colon \mathcal{D}_0 \to \mathcal{D}` be a cover-dense functor into
a site $`(\mathcal{D}, K)` such that every object of $`\mathcal{D}_0` admits a
cover by an object $`W` whose free abelian sheaf $`\mathbb{Z}[W]` is projective
(equivalently, every epimorphism of abelian sheaves is surjective on sections
over $`W`). Then the category of abelian sheaves on $`(\mathcal{D}, K)` has
enough projectives, and is therefore replete and AB4*.
:::

:::theorem "thm:abstract-ext-limit" (parent := "replete") (uses := "prop:lim-exact-replete") (lean := "CategoryTheory.Abelian.Ext.nonempty_const_addEquiv_limit, CategoryTheory.Abelian.Ext.nonempty_const_addEquiv_limit_of_fullyFaithful, CategoryTheory.Abelian.Ext.bijective_extLimitToLimit_of_isMittagLeffler")
Let $`L \colon \mathcal{A} \to \mathcal{B}` be an exact functor between abelian
categories where $`\mathcal{A}` and $`\mathcal{B}` have enough injectives and
$`\mathcal{B}` is replete with exact countable products. Assume that $`L` is
fully faithful with $`L(Z) \cong Z'` and induces bijections on positive
$`\mathrm{Ext}` groups out of $`Z`. Then for every inverse system
$`F \colon \mathbb{N}^{\mathrm{op}} \to \mathcal{A}` with epimorphic transition
maps and every $`i \ge 0`:

1. there is an isomorphism of abelian groups
   $`\mathrm{Ext}^i(\Delta Z, F) \cong \mathrm{Ext}^i(Z', \lim_n L(F_n))`
   (`Ext.nonempty_const_addEquiv_limit_of_fullyFaithful`);
2. if the inverse systems $`(\mathrm{Ext}^m(Z', L(F_n)))_n` satisfy the
   Mittag–Leffler condition for $`m = i - 1` (and $`m = i`), then the canonical
   map $`\mathrm{Ext}^i(Z', \lim_n L(F_n)) \to \lim_n \mathrm{Ext}^i(Z', L(F_n))`
   is bijective (`Ext.bijective_extLimitToLimit_of_isMittagLeffler`).
:::

:::proof "thm:abstract-ext-limit"
Embed $`F \hookrightarrow I` into an injective inverse system in
$`\mathcal{A}^{\mathbb{N}^{\mathrm{op}}}`. The transition maps of $`I` are
split epimorphisms and each level $`I_n` is injective in $`\mathcal{A}`, so
$`L(I_n)` and $`\lim_n L(I_n)` are $`Z'`-acyclic via the Milnor telescope
sequence ({bpref "prop:lim-exact-replete"}[]). Dimension shifting along
$`0 \to \lim L(F) \to \lim L(I) \to \lim L(Q) \to 0` proves both (1) and (2).
:::
