module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Purity
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarFromWeil
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp

/-!
# Projective Lefschetz and polarizations

From analytic Kähler theory and comparison:

* hard Lefschetz for Betti cohomology;
* polarization assuming the given operator has the prescribed action
  on Betti classes represented by forms of pure type.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry PSpace TopologicalSpace
open Betti Analytic Form Kahler
open scoped ComplexOrder

namespace Analytic.Kahler.KForm

variable [DrCmp] {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
  [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [Plots Y]
  [CManifold Y] [CompactSpace Y] [MetrizableSpace Y] {i : ℤ}
  {d : ℕ} (τ : KForm X)

def bettiIso (i : ℤ) : τ.harm i ≃ₗ[ℂ] cohom ℂ X i :=
  (τ.classIso i).trans (drIso X i)

def betti : cohom ℂ X 2 := τ.bettiIso 2 τ.ω

lemma bettiIso_apply (x : τ.harm i) :
    τ.bettiIso i x = drIso X i (cls i x.val) := by
  rw [bettiIso, LinearEquiv.trans_apply, classIso_apply]

lemma betti_eq : τ.betti = drIso X 2 (cls 2 τ.form) :=
  τ.bettiIso_apply τ.ω

set_option backward.isDefEq.respectTransparency false in
lemma pull_betti (f : C(Y,X)) (hf : HolImmersion f) :
    (τ.pull f hf).betti = pullH ℂ f 2 τ.betti := by
  rw [betti_eq, betti_eq, ← drIso_pull f (fun x => (hf.holAt x).smoothAt),
    pullGlobalCx, pullCx_cls _ _ _ _ τ.closed]
  rfl

lemma scale_betti {c : ℂ} (hc : 0 < c) :
    (τ.scale c hc).betti = c • τ.betti := by
  rw [betti_eq, betti_eq, ← map_smul, ← cls_smul _ _ τ.closed]
  rfl

lemma bettiIso_real (x : τ.harm i) :
    τ.bettiIso i (τ.realH x) = conjH _ _ (τ.bettiIso i x) := by
  unfold bettiIso
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, classIso_real, drIso_bar]
  rfl

lemma real_betti : conjH X 2 τ.betti = τ.betti := by
  rw [betti, ← τ.bettiIso_real, show τ.realH τ.ω = τ.ω from Subtype.ext τ.real]

lemma bettiIso_cup :
    τ.cup.Maps (cupOp ℂ X) (fun i => τ.bettiIso i) := by
  intro j k l h x y
  dsimp only [bettiIso, LinearEquiv.trans_apply]
  exact (congrArg (drIso X l) (τ.classIso_cup h x y)).trans (drIso_cup ..)

lemma hardLefschetz_betti (hd : PureDim X d) :
    (cupOp ℂ X).HardLefschetz d τ.betti :=
  (τ.hardLefschetz hd).of_maps τ.bettiIso_cup (fun i => (τ.bettiIso i).bijective)

variable {C : ∀ i, Module.End ℂ (cohom ℂ X i)}

lemma bettiIso_weil (h : IsWeil X C) (x : τ.harm i) :
    τ.bettiIso i (τ.weilH x) = C i (τ.bettiIso i x) := by
  induction x using induction_type with
  | type y p q hi hy =>
    subst i
    have : (restrictSmooth ℂ X).H _ (τ.bettiIso _ y) = integralClass _ y.val := by
      rw [bettiIso_apply, restrictSmooth_drIso_cls _ (τ.harm_closed y)]
    rw [τ.weilH_of_type y hy, map_smul, h p q _ hy (τ.harm_closed y) _ this]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]

lemma betti_positive (hd : PureDim X d) (h : IsWeil X C) (i) :
    ∃ B, (cupOp ℂ X).LefForm d τ.betti i B ∧
      ∀ z, z ≠ 0 → 0 < B (conjH X i z) (C i z) := by
  obtain ⟨A,hA,hp⟩ := τ.positive_lefForm hd i
  obtain ⟨B,hB,he⟩ := τ.bettiIso_cup.exists_lefForm_equiv τ.negative hA
  refine ⟨B,hB,fun z hz => ?_⟩
  obtain ⟨x,rfl⟩ := (τ.bettiIso i).surjective z
  rw [← τ.bettiIso_real, ← τ.bettiIso_weil h, he]
  exact hp x ((τ.bettiIso i).map_ne_zero_iff.mp hz)

end Analytic.Kahler.KForm

namespace Betti

attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

theorem ProjectiveLefschetz.assemblyStep [DrCmp] : ProjectiveLefschetz := by
  intro K _ s ι _ X e d _ hd _
  have := projective_of_rel e
  have := (pureDim_rel (Sp.pt s) ι).cManifold
  let τ := relForm (Sp.pt s) ι
  refine ⟨τ.betti, ?_⟩
  rw [← τ.pull_betti _ (holImmersion_an (Sp.pt s) e)]
  exact KForm.hardLefschetz_betti _ (pureDim_pt _ hd)

theorem PolarFromWeil.assemblyStep [DrCmp] [Cell.HBFinite] (hr : ProjectiveRanks) :
    PolarFromWeil := by
  intro S s C hC ι _
  have := (pureDim_rel s ι).cManifold
  let τ := relForm s ι
  obtain ⟨b,hb,x,hx⟩ := (hr s).exists_positive_scale 2 _ τ.real_betti
  rw [← τ.scale_betti hb] at hx
  refine ⟨x, ?_⟩
  intro X e d hs hd _
  have hp := projective_of_rel e
  refine ⟨finite_pt ℚ X s, fun i => isBaseChange_extendH_pt ℚ ℂ X s i, fun i => ?_⟩
  rw [extendH_pullH, ← hx, ← KForm.pull_betti _ _ (holImmersion_an s e)]
  exact KForm.betti_positive _ (pureDim_pt _ hd) (hC X hs hp) i

end Betti
end OAI.NumberTheory.Transcendence
