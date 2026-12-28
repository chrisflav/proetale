/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Topology.Comparison.Affine

/-!
# Sections of the pullback of an étale sheaf over affine pro-étale objects

Let `S` be a scheme and `F` an abelian sheaf on the small étale site of `S`. If `U` is an
object of the small affine pro-étale site of `S`, presented as a cofiltered limit
`U = limⱼ Uⱼ` of affine étale `S`-schemes (a `RelativeLimitPresentation`), then the sections
of the pullback of `F` to the small pro-étale site over `U` are the filtered colimit of the
sections `F(Uⱼ)` at the stages of the presentation (Bhatt–Scholze, Lemma 5.1.1).

This file specializes the general pro-site sections comparison in `Proetale/Pro/SiteComparison.lean`
to the étale / pro-étale square of `S`.
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

namespace ProEt

variable (F : Sheaf S.smallEtaleTopology Ab.{u + 1})
variable {J : Type u} [SmallCategory J] {U : S.AffineProEt}
  (pres : RelativeLimitPresentation J (AffineEtale.toAffineProEt S) U)

/-- Given a presentation of an affine pro-étale object `U` as a cofiltered limit
`U = limⱼ Uⱼ` of affine étale `S`-schemes, the sections of `F` at the stages `Uⱼ` form a
cocone over the sections of the pullback of `F` at `U`. -/
noncomputable abbrev sheafPullbackSectionsCocone :
    Cocone ((pres.diag ⋙ AffineEtale.Spec S).op ⋙ (sheafToPresheaf _ _).obj F) :=
  ProSite.sheafPullbackSectionsCocone (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineProEt.topology S) S.smallEtaleTopology (ProEt.topology S)
    (fun G ↦ isSheaf_lan_toProEtale S G.obj G.property) F pres

/-- **Bhatt–Scholze, Lemma 5.1.1.** The sections of the pullback of an étale sheaf `F` over
an affine pro-étale object `U` are the filtered colimit of the sections of `F` at the stages
of a relative limit presentation `U = limⱼ Uⱼ` by affine étale `S`-schemes. -/
noncomputable def isColimitSheafPullbackSectionsCocone [IsCofiltered J] :
    IsColimit (sheafPullbackSectionsCocone F pres) :=
  ProSite.isColimitSheafPullbackSectionsCocone (AffineEtale.toAffineProEt S) (AffineEtale.Spec S)
    (AffineProEt.toProEt S) (toProEtale S) (AffineEtale.toAffineProEtCompToProEtIso S)
    (AffineProEt.topology S) S.smallEtaleTopology (ProEt.topology S)
    (fun G ↦ isSheaf_lan_toProEtale S G.obj G.property) F pres

end ProEt

end AlgebraicGeometry.Scheme
