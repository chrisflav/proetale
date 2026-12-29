import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Over

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category* C] [Category* D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (G : C ⥤ D) (A : Type*) [Category* A]

lemma IsCoverDense.restrictHomEquivHom_symm_apply [G.IsCoverDense K]
    [G.IsLocallyFull K] {F : Dᵒᵖ ⥤ A} {F' : Sheaf K A}
    (f : F ⟶ F'.obj) :
    restrictHomEquivHom (G := G).symm f = G.op.whiskerLeft f :=
  rfl

namespace IsDenseSubsite

variable [IsDenseSubsite J K G]
  [(G.sheafPushforwardContinuous A J K).IsEquivalence]
  [HasWeakSheafify J A]

@[reassoc (attr := simp)]
lemma toSheafify_sheafifyOfIsEquivalenceCompIso_inv_app_hom (F : Dᵒᵖ ⥤ A) :
    dsimp% toSheafify J (G.op ⋙ F) ≫
      ((sheafifyOfIsEquivalenceCompIso J K G A).inv.app F).hom =
      G.op.whiskerLeft ((sheafifyAdjunctionOfIsEquivalence _ _ _ _).unit.app _) := by
  have := isLocallyFull J K G
  have := isCoverDense J K G
  simp only [sheafifyOfIsEquivalenceCompIso, isoWhiskerLeft_trans, isoWhiskerLeft_twice,
    Iso.trans_assoc, Iso.trans_inv, isoWhiskerLeft_inv, Category.assoc, Iso.symm_inv,
    NatTrans.comp_app, comp_obj, whiskeringLeft_obj_obj, id_obj, whiskerLeft_app,
    rightUnitor_inv_app, associator_inv_app, associator_hom_app, Category.comp_id, Category.id_comp,
    sheafifyAdjunctionOfIsEquivalence, sheafifyHomEquivOfIsEquivalence, Equivalence.symm_functor,
    Equivalence.symm_inverse, asEquivalence_functor, ObjectProperty.ι_obj,
    Adjunction.mkOfHomEquiv_unit_app, Equiv.trans_apply]
  rw [← IsCoverDense.restrictHomEquivHom_symm_apply]
  erw [Equiv.symm_apply_apply]
  erw [CategoryTheory.Adjunction.homEquiv_id]
  rw [toSheafify]
  simp [Adjunction.homEquiv]

variable [HasWeakSheafify K A]

@[reassoc (attr := simp)]
lemma toSheafify_sheafEquivSheafificationCompatibility_hom_app_hom (F : Dᵒᵖ ⥤ A) :
    dsimp% toSheafify _ _ ≫ ((sheafEquivSheafificationCompatibility J K G A).hom.app F).hom =
      Functor.whiskerLeft G.op (toSheafify _ _) := by
  have := congr($(Adjunction.unit_leftAdjointUniq_hom (sheafifyAdjunctionOfIsEquivalence J K G A)
    (sheafificationAdjunction K A)).app F)
  simp [sheafPushforwardContinuous, sheafEquivSheafificationCompatibility,
    ← whiskerLeft_comp, dsimp% this]

end Functor.IsDenseSubsite

section CoverDense

open Limits Opposite

lemma Sieve.le_pullback_coverByImage {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : D} (f : X ⟶ Y) :
    Sieve.coverByImage F X ≤ Sieve.pullback f (Sieve.coverByImage F Y) := by
  simp only [Sieve.coverByImage]
  intro Z g
  rintro ⟨⟨W, b, c, heq⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · use W
  · use b
  · use c ≫ f
  · rw [reassoc_of% heq]

lemma Functor.IsCoverDense.of_coversTop {C D : Type*} [Category* C]
    [Category* D] (F : C ⥤ D) (J : GrothendieckTopology D) {ι : Type*} (X : ι → C)
    (hX : J.CoversTop (fun i ↦ F.obj (X i)))
    (H : ∀ i, (Over.post (X := X i) F).IsCoverDense (J.over _)) :
    F.IsCoverDense J := by
  constructor
  intro U
  let S := hX.cover U
  refine J.transitive S.property _ ?_
  rintro Y f ⟨i, ⟨g⟩⟩
  refine J.superset_covering (CategoryTheory.Sieve.le_pullback_coverByImage _ _) ?_
  have := (H i).is_cover (Over.mk g)
  rw [GrothendieckTopology.mem_over_iff] at this
  dsimp at this
  refine J.superset_covering ?_ this
  intro W a ha
  rw [dsimp% Sieve.overEquiv_iff (Y := Over.mk g) _ a] at ha
  obtain ⟨⟨Z, v, w, huv⟩⟩ := ha
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · use Z.left
  · use v.left
  · use w.left
  · exact congr($(huv).left)

lemma Functor.IsCoverDense.of_natIso {C D : Type*} [Category* C]
    [Category* D] {F G : C ⥤ D} {J : GrothendieckTopology D} (e : F ≅ G)
    [F.IsCoverDense J] : G.IsCoverDense J := by
  obtain ⟨hF⟩ := ‹F.IsCoverDense J›
  refine ⟨fun U => J.superset_covering ?_ (hF U)⟩
  rintro Y f ⟨⟨Z, ℓ, k, hfg⟩⟩
  refine ⟨⟨Z, ℓ ≫ e.hom.app Z, e.inv.app Z ≫ k, ?_⟩⟩
  simp [hfg]

lemma Functor.IsCoverDense.iff_of_natIso {C D : Type*} [Category* C]
    [Category* D] {F G : C ⥤ D} {J : GrothendieckTopology D} (e : F ≅ G) :
    F.IsCoverDense J ↔ G.IsCoverDense J :=
  ⟨fun _ => .of_natIso e, fun _ => .of_natIso e.symm⟩

lemma Functor.IsCoverDense.comp_iff_of_isCoverDense {C D E : Type*}
    [Category* C] [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ E} {J : GrothendieckTopology E}
    [G.IsCoverDense J] [G.Full] [G.Faithful] :
    (F ⋙ G).IsCoverDense J ↔ F.IsCoverDense (G.inducedTopology J) := by
  refine ⟨fun ⟨h⟩ => ⟨fun U => ?_⟩, fun ⟨h⟩ => ⟨fun U => ?_⟩⟩
  · rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine J.superset_covering ?_ (h (G.obj U))
    rintro Y f ⟨⟨Z, lift, map, rfl⟩⟩
    refine ⟨F.obj Z, G.preimage map, lift, ⟨⟨Z, 𝟙 _, G.preimage map, ?_⟩⟩, by simp⟩
    simp
  · apply J.transitive (G.is_cover_of_isCoverDense J U)
    rintro Y _ ⟨⟨X, lift_b, map_b, rfl⟩⟩
    have hX := (Functor.mem_inducedTopology_iff_of_isCoverDense G J _).mp (h X)
    refine J.superset_covering ?_ (J.pullback_stable lift_b hX)
    rintro V c ⟨T, k, h_c, ⟨⟨W, lift_a, map_a, hfac⟩⟩, hac⟩
    refine ⟨⟨W, h_c ≫ G.map lift_a, G.map map_a ≫ map_b, ?_⟩⟩
    rw [reassoc_of% hac, ← hfac, G.map_comp]
    simp

lemma Functor.IsCoverDense.comp_iff_of_isEquivalence {C D E : Type*}
    [Category* C] [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ E}
    {J : GrothendieckTopology E} [F.IsEquivalence] :
    (F ⋙ G).IsCoverDense J ↔ G.IsCoverDense J := by
  refine ⟨fun ⟨h⟩ => ⟨fun U => ?_⟩, fun ⟨h⟩ => ⟨fun U => ?_⟩⟩
  · refine J.superset_covering ?_ (h U)
    rintro Y f ⟨⟨Z, ℓ, k, hfg⟩⟩
    exact ⟨⟨F.obj Z, ℓ, k, hfg⟩⟩
  · refine J.superset_covering ?_ (h U)
    rintro Y f ⟨⟨Z, ℓ, k, hfg⟩⟩
    refine ⟨⟨F.objPreimage Z, ℓ ≫ G.map (F.objObjPreimageIso Z).inv,
      G.map (F.objObjPreimageIso Z).hom ≫ k, ?_⟩⟩
    simp [← G.map_comp_assoc, hfg]

end CoverDense

end CategoryTheory
