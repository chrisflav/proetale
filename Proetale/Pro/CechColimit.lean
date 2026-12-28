/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
import Proetale.Mathlib.CategoryTheory.Sites.SheafCohomology.CechColimit
import Proetale.Pro.SiteComparison

/-!
# Čech colimit vanishing for pro-sites

In the setting of a pro-site square
```
  (C₀, J₀) —i→ (D₀, K₀)
     |ι_C          |ι_D
     v             v
  (C,  J)  —u→ (D,  K)
```
with `[Functor.IsPro i]`, we build the inductive tower of iterated fibre products
`ProSite.CechTower` for any morphism `q : W ⟶ U₀` in `D₀` and prove `ProSite.exists_coboundary`:
for any injective abelian `J`-sheaf `I`, every positive-degree Čech cocycle of `u^* I` along
`ι_D.map q` is a coboundary.

Notice that **no covering or surjectivity hypothesis on `q` is needed**: exactness of the Čech
complex of free abelian sheaves at finite stages (`cechFree_exact_succ`) holds unconditionally,
so `Functor.IsPro i` alone suffices to descend the cocycle to a finite stage and lift it back.
-/

universe w' w v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory Limits Opposite Abelian AlgebraicTopology

open scoped Simplicial

namespace CategoryTheory.ProSite

variable {C₀ : Type u₀} [Category.{v₀} C₀] {D₀ : Type u₁} [Category.{v₁} D₀]
variable {C : Type u₂} [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D]
variable (i : C₀ ⥤ D₀) (ι_C : C₀ ⥤ C) (ι_D : D₀ ⥤ D)

section Tower

variable {W U₀ : D₀} (q : W ⟶ U₀)
variable {I : Type w} [SmallCategory I]
variable (presU : RelativeLimitPresentation I i U₀)
variable (presW : RelativeLimitPresentation I i W)
variable (fW : presW.Hom presU)
variable [HasFiniteWidePullbacks C] [HasFiniteWidePullbacks D]

/-- The `n`-th level of the tower of iterated fibre products of `q : W ⟶ U₀`: an object
`M : D₀` with a relative limit presentation whose stages carry Čech nerve data in `C` for
the level maps `ι_C.map (fW.natTrans.app a)`, and whose image `ι_D.obj M` carries Čech
nerve data in `D` for `ι_D.map q`. -/
structure CechTower (n : ℕ) where
  /-- The `n`-th iterated fibre product of `W` over `U₀` in `D₀`. -/
  M : D₀
  /-- The relative limit presentation of `M`. -/
  presM : RelativeLimitPresentation I i M
  /-- The base morphism of presentations. -/
  bM : presM.Hom presU
  /-- The projections of `M` to `W`. -/
  πM : Fin (n + 1) → (M ⟶ W)
  /-- The stage-wise projections to the stages of `W`. -/
  πSt : ∀ a : I, Fin (n + 1) → (presM.diag.obj a ⟶ presW.diag.obj a)
  πM_π : ∀ (j : Fin (n + 1)) (a : I), πM j ≫ presW.π.app a =
    presM.π.app a ≫ i.map (πSt a j)
  πSt_nat : ∀ {a a' : I} (α : a ⟶ a') (j : Fin (n + 1)),
    presM.diag.map α ≫ πSt a' j = πSt a j ≫ presW.diag.map α
  /-- The Čech nerve data at the finite stages in `C`. -/
  stage : ∀ a : I, IsCechNerveAt (ι_C.map (fW.natTrans.app a)) n (ι_C.obj (presM.diag.obj a))
  stage_π : ∀ (a : I) (j : Fin (n + 1)), (stage a).π j = ι_C.map (πSt a j)
  stage_base : ∀ a : I, (stage a).base = ι_C.map (bM.natTrans.app a)
  /-- The Čech nerve data in `D`. -/
  pro : IsCechNerveAt (ι_D.map q) n (ι_D.obj M)
  pro_π : ∀ j : Fin (n + 1), pro.π j = ι_D.map (πM j)
  pro_base : pro.base = ι_D.map bM.map

namespace CechTower

variable {i ι_C ι_D q presU presW fW}

/-- The zeroth level of the tower: `W` itself. -/
noncomputable def zero (hfW : fW.map = q) : CechTower i ι_C ι_D q presU presW fW 0 where
  M := W
  presM := presW
  bM := fW
  πM _ := 𝟙 W
  πSt _ _ := 𝟙 _
  πM_π _ _ := by simp
  πSt_nat _ _ := by simp
  stage _ := .zero _
  stage_π _ _ := by rw [IsCechNerveAt.zero_π, Functor.map_id]
  stage_base _ := rfl
  pro := .zero _
  pro_π _ := by rw [IsCechNerveAt.zero_π, Functor.map_id]
  pro_base := by rw [IsCechNerveAt.zero_base, hfW]

variable {n : ℕ}

section Succ

variable [HasPullbacks C₀] [HasPullbacks D₀]
variable [PreservesLimitsOfShape WalkingCospan i]

/-- The presentation of the next level of the tower, by stage-wise pullbacks. -/
noncomputable def presNext (T : CechTower i ι_C ι_D q presU presW fW n) (hfW : fW.map = q) :
    RelativeLimitPresentation I i (pullback T.bM.map q) :=
  RelativeLimitPresentation.pullback (F := i) T.bM.map q
    (IsPullback.of_hasPullback T.bM.map q).cone (IsPullback.of_hasPullback T.bM.map q).isLimit
    T.presM presW presU T.bM fW rfl hfW

variable (T : CechTower i ι_C ι_D q presU presW fW n) (hfW : fW.map = q)

lemma presNext_π_app_fst (a : I) :
    (T.presNext hfW).π.app a ≫ i.map (pullback.fst (T.bM.natTrans.app a) (fW.natTrans.app a)) =
      pullback.fst T.bM.map q ≫ T.presM.π.app a :=
  IsPullback.lift_fst _ _ _ _

lemma presNext_π_app_snd (a : I) :
    (T.presNext hfW).π.app a ≫ i.map (pullback.snd (T.bM.natTrans.app a) (fW.natTrans.app a)) =
      pullback.snd T.bM.map q ≫ presW.π.app a :=
  IsPullback.lift_snd _ _ _ _

lemma presNext_diag_map {a a' : I} (α : a ⟶ a') :
    (T.presNext hfW).diag.map α =
      pullback.map (T.bM.natTrans.app a) (fW.natTrans.app a) (T.bM.natTrans.app a')
        (fW.natTrans.app a') (T.presM.diag.map α) (presW.diag.map α) (presU.diag.map α)
        (by simp) (by simp) :=
  rfl

/-- The base morphism of presentations of the next level. -/
noncomputable def bMNext : (T.presNext hfW).Hom presU where
  natTrans :=
    { app a := pullback.snd (T.bM.natTrans.app a) (fW.natTrans.app a) ≫ fW.natTrans.app a
      naturality a a' α := by
        rw [presNext_diag_map, pullback.lift_snd_assoc, Category.assoc, fW.natTrans.naturality,
          Category.assoc] }

@[simp]
lemma bMNext_app (a : I) :
    (T.bMNext hfW).natTrans.app a =
      pullback.snd (T.bM.natTrans.app a) (fW.natTrans.app a) ≫ fW.natTrans.app a :=
  rfl

lemma bMNext_map : (T.bMNext hfW).map = pullback.snd T.bM.map q ≫ q := by
  apply presU.isLimit.hom_ext
  intro a
  rw [RelativeLimitPresentation.Hom.map_π, bMNext_app, Functor.map_comp, ← Category.assoc,
    presNext_π_app_snd, Category.assoc, ← RelativeLimitPresentation.Hom.map_π fW a, hfW,
    Category.assoc]

/-- The projections of the next level of the tower. -/
noncomputable def πMNext : Fin (n + 2) → (pullback T.bM.map q ⟶ W) :=
  Fin.snoc (fun j ↦ pullback.fst T.bM.map q ≫ T.πM j) (pullback.snd T.bM.map q)

/-- The stage-wise projections of the next level of the tower. -/
noncomputable def πStNext (a : I) :
    Fin (n + 2) → ((T.presNext hfW).diag.obj a ⟶ presW.diag.obj a) :=
  Fin.snoc (fun j ↦ pullback.fst (T.bM.natTrans.app a) (fW.natTrans.app a) ≫ T.πSt a j)
    (pullback.snd (T.bM.natTrans.app a) (fW.natTrans.app a))

lemma πMNext_π (j : Fin (n + 2)) (a : I) :
    T.πMNext j ≫ presW.π.app a = (T.presNext hfW).π.app a ≫ i.map (T.πStNext hfW a j) := by
  induction j using Fin.lastCases with
  | last =>
    rw [πMNext, πStNext, Fin.snoc_last, Fin.snoc_last]
    exact (T.presNext_π_app_snd hfW a).symm
  | cast j =>
    rw [πMNext, πStNext, Fin.snoc_castSucc, Fin.snoc_castSucc, Category.assoc, T.πM_π,
      Functor.map_comp, ← Category.assoc, ← presNext_π_app_fst, Category.assoc]

lemma πStNext_nat {a a' : I} (α : a ⟶ a') (j : Fin (n + 2)) :
    (T.presNext hfW).diag.map α ≫ T.πStNext hfW a' j =
      T.πStNext hfW a j ≫ presW.diag.map α := by
  induction j using Fin.lastCases with
  | last =>
    rw [πStNext, πStNext, Fin.snoc_last, Fin.snoc_last, presNext_diag_map, pullback.lift_snd]
  | cast j =>
    rw [πStNext, πStNext, Fin.snoc_castSucc, Fin.snoc_castSucc, presNext_diag_map,
      pullback.lift_fst_assoc, Category.assoc, T.πSt_nat, Category.assoc]

/-- The finite-stage Čech nerve data of the next level of the tower. -/
noncomputable def stageNext [PreservesLimitsOfShape WalkingCospan ι_C] (a : I) :
    IsCechNerveAt (ι_C.map (fW.natTrans.app a)) (n + 1)
      (ι_C.obj ((T.presNext hfW).diag.obj a)) := by
  have sq : IsPullback
      (ι_C.map (pullback.fst (T.bM.natTrans.app a) (fW.natTrans.app a)))
      (ι_C.map (pullback.snd (T.bM.natTrans.app a) (fW.natTrans.app a)))
      (T.stage a).base (ι_C.map (fW.natTrans.app a)) := by
    rw [T.stage_base a]
    exact (IsPullback.of_hasPullback (T.bM.natTrans.app a) (fW.natTrans.app a)).map ι_C
  refine (T.stage a).succ sq (fun j ↦ ι_C.map (T.πStNext hfW a j))
    (ι_C.map ((T.bMNext hfW).natTrans.app a)) ?_ ?_ ?_
  · intro j
    simp only [πStNext, Fin.snoc_castSucc, Functor.map_comp, T.stage_π a j]
  · simp only [πStNext, Fin.snoc_last]
  · rw [bMNext_app, Functor.map_comp]

/-- The pro-site Čech nerve data of the next level of the tower. -/
noncomputable def proNext [PreservesLimitsOfShape WalkingCospan ι_D] :
    IsCechNerveAt (ι_D.map q) (n + 1) (ι_D.obj (pullback T.bM.map q)) := by
  have sq : IsPullback
      (ι_D.map (pullback.fst T.bM.map q)) (ι_D.map (pullback.snd T.bM.map q))
      T.pro.base (ι_D.map q) := by
    rw [T.pro_base]
    exact (IsPullback.of_hasPullback T.bM.map q).map ι_D
  refine T.pro.succ sq (fun j ↦ ι_D.map (T.πMNext j))
    (ι_D.map (T.bMNext hfW).map) ?_ ?_ ?_
  · intro j
    simp only [πMNext, Fin.snoc_castSucc, Functor.map_comp, T.pro_π j]
  · simp only [πMNext, Fin.snoc_last]
  · rw [bMNext_map, Functor.map_comp]

/-- The next level of the tower. -/
noncomputable def succ [PreservesLimitsOfShape WalkingCospan ι_C]
    [PreservesLimitsOfShape WalkingCospan ι_D] : CechTower i ι_C ι_D q presU presW fW (n + 1) where
  M := pullback T.bM.map q
  presM := T.presNext hfW
  bM := T.bMNext hfW
  πM := T.πMNext
  πSt := T.πStNext hfW
  πM_π := T.πMNext_π hfW
  πSt_nat := T.πStNext_nat hfW
  stage := T.stageNext hfW
  stage_π _ _ := rfl
  stage_base _ := rfl
  pro := T.proNext hfW
  pro_π _ := rfl
  pro_base := rfl

end Succ

section FaceMaps

variable (T' : CechTower i ι_C ι_D q presU presW fW (n + 1))
variable (T : CechTower i ι_C ι_D q presU presW fW n)

lemma stage_π_nat {a a' : I} (α : a ⟶ a') (j : Fin (n + 1)) :
    ι_C.map (T.presM.diag.map α) ≫ (T.stage a').π j =
      (T.stage a).π j ≫ ι_C.map (presW.diag.map α) := by
  rw [T.stage_π a', T.stage_π a, ← Functor.map_comp, ← Functor.map_comp, T.πSt_nat α]

lemma stage_base_nat {a a' : I} (α : a ⟶ a') :
    ι_C.map (T.presM.diag.map α) ≫ (T.stage a').base =
      (T.stage a).base ≫ ι_C.map (presU.diag.map α) := by
  rw [T.stage_base a', T.stage_base a, ← Functor.map_comp, ← Functor.map_comp,
    T.bM.natTrans.naturality α]

/-- The stage-wise face maps assemble into a morphism of presentations when `ι_C` is full
and faithful. -/
noncomputable def faceHom [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) : T'.presM.Hom T.presM where
  natTrans :=
    { app a := ι_C.preimage ((T'.stage a).face (T.stage a) k)
      naturality a a' α := by
        apply ι_C.map_injective
        rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
        apply (T.stage a').hom_ext
        · intro j
          have hL : (ι_C.map (T'.presM.diag.map α) ≫ (T'.stage a').face (T.stage a') k) ≫
              (T.stage a').π j =
                (T'.stage a).π ((SimplexCategory.δ k).toOrderHom j) ≫
                  ι_C.map (presW.diag.map α) := by
            rw [Category.assoc, IsCechNerveAt.face_π, T'.stage_π_nat α]
          have hR : ((T'.stage a).face (T.stage a) k ≫ ι_C.map (T.presM.diag.map α)) ≫
              (T.stage a').π j =
                (T'.stage a).π ((SimplexCategory.δ k).toOrderHom j) ≫
                  ι_C.map (presW.diag.map α) := by
            rw [Category.assoc, T.stage_π_nat α, ← Category.assoc, IsCechNerveAt.face_π]
          rw [hL, hR]
        · have hL : (ι_C.map (T'.presM.diag.map α) ≫ (T'.stage a').face (T.stage a') k) ≫
              (T.stage a').base =
                (T'.stage a).base ≫ ι_C.map (presU.diag.map α) := by
            rw [Category.assoc, IsCechNerveAt.face_base, T'.stage_base_nat α]
          have hR : ((T'.stage a).face (T.stage a) k ≫ ι_C.map (T.presM.diag.map α)) ≫
              (T.stage a').base =
                (T'.stage a).base ≫ ι_C.map (presU.diag.map α) := by
            rw [Category.assoc, T.stage_base_nat α, ← Category.assoc, IsCechNerveAt.face_base]
          rw [hL, hR] }

@[simp]
lemma faceHom_app [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) (a : I) :
    ι_C.map ((T'.faceHom T k).natTrans.app a) = (T'.stage a).face (T.stage a) k :=
  Functor.map_preimage _ _

lemma faceHom_app_comp_πSt [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) (a : I) (j : Fin (n + 1)) :
    (T'.faceHom T k).natTrans.app a ≫ T.πSt a j =
      T'.πSt a ((SimplexCategory.δ k).toOrderHom j) := by
  apply ι_C.map_injective
  rw [Functor.map_comp, faceHom_app, ← T.stage_π, IsCechNerveAt.face_π, T'.stage_π]

lemma faceHom_app_comp_bM [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) (a : I) :
    (T'.faceHom T k).natTrans.app a ≫ T.bM.natTrans.app a = T'.bM.natTrans.app a := by
  apply ι_C.map_injective
  rw [Functor.map_comp, faceHom_app, ← T.stage_base, IsCechNerveAt.face_base, T'.stage_base]

lemma faceHom_map_comp_πM [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) (j : Fin (n + 1)) :
    (T'.faceHom T k).map ≫ T.πM j = T'.πM ((SimplexCategory.δ k).toOrderHom j) := by
  apply presW.isLimit.hom_ext
  intro a
  rw [Category.assoc, T.πM_π j a, T'.πM_π ((SimplexCategory.δ k).toOrderHom j) a,
    ← Category.assoc, (T'.faceHom T k).map_π a, Category.assoc, ← Functor.map_comp,
    faceHom_app_comp_πSt]

lemma faceHom_map_comp_bM [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) :
    (T'.faceHom T k).map ≫ T.bM.map = T'.bM.map := by
  apply presU.isLimit.hom_ext
  intro a
  rw [Category.assoc, T.bM.map_π a, ← Category.assoc, (T'.faceHom T k).map_π a,
    Category.assoc, ← Functor.map_comp, faceHom_app_comp_bM, T'.bM.map_π a]

lemma map_faceHom_map [ι_C.Full] [ι_C.Faithful] (k : Fin (n + 2)) :
    ι_D.map ((T'.faceHom T k).map) = T'.pro.face T.pro k := by
  apply IsCechNerveAt.eq_face
  · intro j
    rw [T.pro_π, T'.pro_π, ← Functor.map_comp, faceHom_map_comp_πM]
  · rw [T.pro_base, T'.pro_base, ← Functor.map_comp, faceHom_map_comp_bM]

end FaceMaps

section Differentials

variable {J : GrothendieckTopology C}
variable (T' : CechTower i ι_C ι_D q presU presW fW (n + 1))
variable (T : CechTower i ι_C ι_D q presU presW fW n)
variable (F : Sheaf J AddCommGrpCat.{max w' v₂ v₃})

/-- The Čech differential at the finite stages of the tower. -/
noncomputable def stageD (a : I) :
    F.obj.obj (op (ι_C.obj (T.presM.diag.obj a))) ⟶
      F.obj.obj (op (ι_C.obj (T'.presM.diag.obj a))) :=
  (T'.stage a).faceD (T.stage a) F.obj

lemma map_comp_stageD [ι_C.Full] [ι_C.Faithful] {a a' : I} (α : a ⟶ a') :
    F.obj.map (ι_C.map (T.presM.diag.map α)).op ≫ T'.stageD T F a =
      T'.stageD T F a' ≫ F.obj.map (ι_C.map (T'.presM.diag.map α)).op := by
  rw [stageD, stageD, IsCechNerveAt.faceD, IsCechNerveAt.faceD, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  rw [← faceHom_app T' T k a, ← faceHom_app T' T k a', ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun t ↦ F.obj.map (ι_C.map t).op)
    ((T'.faceHom T k).natTrans.naturality α).symm

lemma stageD_eq (a : I) :
    T'.stageD T F a = F.obj.map ((T.stage a).iso.inv.op) ≫
      cechPresheafD (ι_C.map (fW.natTrans.app a)) F.obj n ≫
        F.obj.map ((T'.stage a).iso.hom.op) :=
  IsCechNerveAt.faceD_eq _ _ _

variable (u : C ⥤ D) (K : GrothendieckTopology D)
variable [u.IsContinuous J K]
variable [(u.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} J K).IsRightAdjoint]

/-- The Čech differential on the sections of the pullback sheaf over the tower. -/
noncomputable def proD :
    ((sheafToPresheaf K _).obj ((u.sheafPullback _ J K).obj F)).obj (op (ι_D.obj T.M)) ⟶
      ((sheafToPresheaf K _).obj ((u.sheafPullback _ J K).obj F)).obj (op (ι_D.obj T'.M)) :=
  T'.pro.faceD T.pro ((u.sheafPullback _ J K).obj F).obj

lemma proD_eq :
    T'.proD T F u K =
      ((u.sheafPullback _ J K).obj F).obj.map (T.pro.iso.inv.op) ≫
        cechPresheafD (ι_D.map q) ((u.sheafPullback _ J K).obj F).obj n ≫
          ((u.sheafPullback _ J K).obj F).obj.map (T'.pro.iso.hom.op) :=
  IsCechNerveAt.faceD_eq _ _ _

lemma stageD_comp_ι (e : i ⋙ ι_D ≅ ι_C ⋙ u) (K₀ : GrothendieckTopology D₀)
    [ι_D.IsContinuous K₀ K] [ι_D.IsDenseSubsite K₀ K]
    [u.Full] [u.Faithful] [ι_C.Full] [ι_C.Faithful]
    [HasWeakSheafify K AddCommGrpCat.{max w' v₂ v₃}]
    [HasWeakSheafify K₀ AddCommGrpCat.{max w' v₂ v₃}]
    [∀ G : Cᵒᵖ ⥤ AddCommGrpCat.{max w' v₂ v₃}, u.op.HasPointwiseLeftKanExtension G]
    [(ι_D.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} K₀ K).IsEquivalence]
    (hlan : ∀ F : Sheaf J AddCommGrpCat.{max w' v₂ v₃},
      Presheaf.IsSheaf K₀ (ι_D.op ⋙ u.op.lan.obj F.obj))
    (a : I) :
    T'.stageD T F a ≫ sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F T'.presM a =
      sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F T.presM a ≫ T'.proD T F u K := by
  rw [stageD, proD, IsCechNerveAt.faceD, IsCechNerveAt.faceD, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  congr 1
  rw [← faceHom_app, ← map_faceHom_map]
  exact sheafPullbackSectionsι_naturality i ι_C ι_D u e K₀ J K hlan F (T'.faceHom T k) a

end Differentials

end CechTower

variable {i ι_C ι_D q presU presW fW} in
/-- The tower of iterated fibre products of `q`. -/
noncomputable def cechTower [HasPullbacks C₀] [HasPullbacks D₀]
    [PreservesLimitsOfShape WalkingCospan i] [PreservesLimitsOfShape WalkingCospan ι_C]
    [PreservesLimitsOfShape WalkingCospan ι_D]
    (hfW : fW.map = q) : ∀ n, CechTower i ι_C ι_D q presU presW fW n :=
  fun n ↦ Nat.rec (CechTower.zero hfW) (fun _ T ↦ T.succ hfW) n

end Tower

section Coboundary

variable (u : C ⥤ D) (e : i ⋙ ι_D ≅ ι_C ⋙ u)
variable (K₀ : GrothendieckTopology D₀) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasPullbacks C₀] [HasPullbacks D₀]
variable [HasFiniteWidePullbacks C] [HasFiniteWidePullbacks D]
variable [PreservesLimitsOfShape WalkingCospan i]
variable [PreservesLimitsOfShape WalkingCospan ι_C]
variable [PreservesLimitsOfShape WalkingCospan ι_D]
variable [u.IsContinuous J K] [ι_D.IsContinuous K₀ K] [ι_D.IsDenseSubsite K₀ K]
variable [u.Full] [u.Faithful] [ι_C.Full] [ι_C.Faithful]
variable [Functor.IsPro.{w} i]

include ι_C e in
/-- **Abstract Čech colimit vanishing.** In a pro-site square with `[Functor.IsPro i]`, for
**any** morphism `q : W ⟶ U₀` in `D₀` (no covering hypothesis needed) and any injective
abelian `J`-sheaf `I`, every positive-degree Čech cocycle of `u^* I` along `ι_D.map q` is a
coboundary. -/
lemma exists_coboundary
    [HasSheafify J AddCommGrpCat.{max w' v₂ v₃}]
    [HasSheafify K AddCommGrpCat.{max w' v₂ v₃}]
    [HasWeakSheafify K₀ AddCommGrpCat.{max w' v₂ v₃}]
    [∀ G : Cᵒᵖ ⥤ AddCommGrpCat.{max w' v₂ v₃}, u.op.HasPointwiseLeftKanExtension G]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} J K).IsRightAdjoint]
    [(ι_D.sheafPushforwardContinuous AddCommGrpCat.{max w' v₂ v₃} K₀ K).IsEquivalence]
    [PreservesFilteredColimitsOfSize.{w, w}
      (CategoryTheory.forget AddCommGrpCat.{max w' v₂ v₃})]
    (hlan : ∀ F : Sheaf J AddCommGrpCat.{max w' v₂ v₃},
      Presheaf.IsSheaf K₀ (ι_D.op ⋙ u.op.lan.obj F.obj))
    (hpres : ∀ F : Sheaf J AddCommGrpCat.{max w' v₂ v₃},
      Functor.PreservesRelativeFilteredColimits.{w} i (ι_D.op ⋙ u.op.lan.obj F.obj))
    {W U₀ : D₀} (q : W ⟶ U₀)
    (F : Sheaf J AddCommGrpCat.{max w' v₂ v₃}) (hF : Injective F) (m : ℕ)
    (φ : cechFree.{max w' v₂} K (ι_D.map q) (m + 1) ⟶ (u.sheafPullback _ J K).obj F)
    (hφ : cechFreeD.{max w' v₂} K (ι_D.map q) (m + 1) ≫ φ = 0) :
    ∃ ψ : cechFree.{max w' v₂} K (ι_D.map q) m ⟶ (u.sheafPullback _ J K).obj F,
      φ = cechFreeD.{max w' v₂} K (ι_D.map q) m ≫ ψ := by
  classical
  have := hpres F
  -- Step 1: a relative limit presentation of `q` from `Functor.IsPro i`.
  obtain ⟨A, instA, instAcof, presW, presU, fW, hq⟩ := Functor.IsPro.hom_exists (F := i) q
  have hfW : fW.map = q := hq.symm
  let T : ∀ n, CechTower i ι_C ι_D q presU presW fW n := cechTower hfW
  -- Step 2: the cocycle as a section of the pullback sheaf.
  set x := freeAbelianSheafHomEquiv φ with hx
  have hcoc : cechPresheafD (ι_D.map q) ((u.sheafPullback _ J K).obj F).obj (m + 1) x = 0 := by
    rw [hx, ← freeAbelianSheafHomEquiv_cechFreeD_comp, hφ, freeAbelianSheafHomEquiv_zero]
  -- Step 3: descend the cocycle to a finite stage in `C₀`.
  set x' := ((u.sheafPullback _ J K).obj F).obj.map ((T (m + 1)).pro.iso.hom.op) x with hx'
  obtain ⟨aop, xa, hxa⟩ := Types.jointly_surjective _
    (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{max w' v₂ v₃})
      (isColimitSheafPullbackSectionsCocone i ι_C ι_D u e K₀ J K hlan F (T (m + 1)).presM)) x'
  set a₀ := aop.unop with ha₀
  have hxa' : sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 1)).presM a₀ xa = x' :=
    hxa
  have hdie : sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 2)).presM a₀
      ((T (m + 2)).stageD (T (m + 1)) F a₀ xa) = 0 := by
    have h1 := ConcreteCategory.congr_hom
      ((T (m + 2)).stageD_comp_ι (T (m + 1)) F u K e K₀ hlan a₀) xa
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    have h2 := ConcreteCategory.congr_hom ((T (m + 2)).proD_eq (T (m + 1)) F u K)
      (sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 1)).presM a₀ xa)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
    rw [h1, h2, hxa', hx']
    have hcancel := map_op_hom_inv_apply (F := ((u.sheafPullback _ J K).obj F).obj)
      ((T (m + 1)).pro.iso) x
    refine (congrArg (fun t ↦ ((u.sheafPullback _ J K).obj F).obj.map
        ((T (m + 2)).pro.iso.hom.op) (cechPresheafD (ι_D.map q)
          ((u.sheafPullback _ J K).obj F).obj (m + 1) t)) hcancel).trans
      ((congrArg (fun t ↦ ((u.sheafPullback _ J K).obj F).obj.map
        ((T (m + 2)).pro.iso.hom.op) t) hcoc).trans (map_zero _))
  -- Step 4: the cocycle condition holds at a later stage `a₁`.
  obtain ⟨kop, α, hα⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{max w' v₂ v₃})
      (isColimitSheafPullbackSectionsCocone i ι_C ι_D u e K₀ J K hlan F (T (m + 2)).presM))
    ((T (m + 2)).stageD (T (m + 1)) F a₀ xa)
    (0 : F.obj.obj (op (ι_C.obj ((T (m + 2)).presM.diag.obj a₀))))).mp
    (by
      have h0 : sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 2)).presM a₀
          (0 : F.obj.obj (op (ι_C.obj ((T (m + 2)).presM.diag.obj a₀)))) = 0 :=
        map_zero _
      exact hdie.trans h0.symm)
  set a₁ := kop.unop with ha₁
  set β : a₁ ⟶ a₀ := α.unop with hβ
  set xa₁ := F.obj.map (ι_C.map ((T (m + 1)).presM.diag.map β)).op xa with hxa₁def
  have hxa₁ : sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 1)).presM a₁ xa₁ = x' := by
    have h3 := ConcreteCategory.congr_hom
      (map_sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T (m + 1)).presM β) xa
    rw [ConcreteCategory.comp_apply] at h3
    exact h3.trans hxa'
  have hα' : F.obj.map (ι_C.map ((T (m + 2)).presM.diag.map β)).op
      ((T (m + 2)).stageD (T (m + 1)) F a₀ xa) = 0 := by
    have h5 : F.obj.map (ι_C.map ((T (m + 2)).presM.diag.map β)).op
        ((T (m + 2)).stageD (T (m + 1)) F a₀ xa) =
          F.obj.map (ι_C.map ((T (m + 2)).presM.diag.map β)).op 0 := hα
    rw [map_zero] at h5
    exact h5
  have hcoc₁ : (T (m + 2)).stageD (T (m + 1)) F a₁ xa₁ = 0 := by
    have h4 := ConcreteCategory.congr_hom ((T (m + 2)).map_comp_stageD (T (m + 1)) F β) xa
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h4
    exact h4.trans hα'
  -- Step 5: solve the cocycle at stage `a₁`, using injectivity of `F`.
  set xst := F.obj.map (((T (m + 1)).stage a₁).iso.inv.op) xa₁ with hxst
  have hcocst : cechPresheafD (ι_C.map (fW.natTrans.app a₁)) F.obj (m + 1) xst = 0 := by
    have h6 := ConcreteCategory.congr_hom ((T (m + 2)).stageD_eq (T (m + 1)) F a₁) xa₁
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hcoc₁] at h6
    have h7 := congrArg (F.obj.map (((T (m + 2)).stage a₁).iso.inv.op)) h6
    rw [map_zero, map_op_hom_inv_apply] at h7
    exact h7.symm
  obtain ⟨yst, hyst⟩ := exists_cechPresheafD_eq.{max w' v₃}
    (ι_C.map (fW.natTrans.app a₁)) F hF m xst hcocst
  set ya := F.obj.map (((T m).stage a₁).iso.hom.op) yst with hya
  have hstep : (T (m + 1)).stageD (T m) F a₁ ya = xa₁ := by
    have h8 := ConcreteCategory.congr_hom ((T (m + 1)).stageD_eq (T m) F a₁) ya
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hya,
      map_op_hom_inv_apply, hyst, hxst, map_op_inv_hom_apply] at h8
    exact h8
  -- Step 6: push the coboundary back up to `D`.
  set y' := sheafPullbackSectionsι i ι_C ι_D u e K₀ J K hlan F (T m).presM a₁ ya with hy'
  have hxy : x' = (T (m + 1)).proD (T m) F u K y' := by
    have h9 := ConcreteCategory.congr_hom
      ((T (m + 1)).stageD_comp_ι (T m) F u K e K₀ hlan a₁) ya
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hstep, hxa₁] at h9
    rw [hy']
    exact h9
  set y := ((u.sheafPullback _ J K).obj F).obj.map ((T m).pro.iso.inv.op) y' with hy
  refine ⟨freeAbelianSheafHomEquiv.symm y, ?_⟩
  apply freeAbelianSheafHomEquiv.injective
  rw [freeAbelianSheafHomEquiv_cechFreeD_comp, Equiv.apply_symm_apply, ← hx]
  have h10 : x = ((u.sheafPullback _ J K).obj F).obj.map ((T (m + 1)).pro.iso.inv.op) x' := by
    rw [hx', map_op_hom_inv_apply]
  have h11 := ConcreteCategory.congr_hom ((T (m + 1)).proD_eq (T m) F u K) y'
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h11
  rw [h10, hxy, h11]
  refine (map_op_hom_inv_apply (F := ((u.sheafPullback _ J K).obj F).obj)
      ((T (m + 1)).pro.iso) _).trans ?_
  exact congrArg (fun t ↦ cechPresheafD (ι_D.map q) ((u.sheafPullback _ J K).obj F).obj m t)
    hy.symm

end Coboundary

end CategoryTheory.ProSite
