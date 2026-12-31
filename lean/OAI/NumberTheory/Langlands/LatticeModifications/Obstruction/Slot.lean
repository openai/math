module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Amounts
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Toll
public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# A single slot

We will work on blocks with many lifts (to a possibly different category than
the one in which we keep scores), indexed by slots. We assess a toll per slot:
a Lipschitz replacement for working with actual lifted cuts in that slot.
This file establishes basic properties of that toll.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open scoped Ac

variable {C M D : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel M] [Abel D] [Measured D]
variable {W : Backstage C M} {f : TFun C D}

/-- Permitted degree rates and Lipschitz budget. -/
structure Permit (W : Backstage C M) (f : TFun C D) (d : M → ℝ) (R : ℝ) : Prop
    extends Studio f W where
  charge : Functional W (wt f) d
  nonneg : 0 ≤ R

namespace Stage

/-- The degree respects the bounds, even under padding by arbitrary passive objects. -/
structure Paid (X : Stage f) (A : W.Lift X.raw) (d : M → ℝ) (R : ℝ) : Prop
    extends Permit W f d R where
  bounds (Y : C) : Between (activeWt f W) d R R (W.act Y A.obj)

def rent [LengthComplete D] (X : Stage f) (A : W.Lift X.raw) (d : M → ℝ) (R : ℝ) :
    Sb X.out → ℝ :=
  toll (X.project A) (fun U => d U.obj) R

variable (X : Stage f)

omit [Abel C] in
lemma wt_eq : wt f X.raw = len D X.out :=
  ((len D).iso X.frame.iso).symm

lemma rk_present (hf : f.Exact) (U : Sb X.raw) :
    rk (X.present U) = wt f U.obj := by
  change len D (X.present U).obj = _
  rw [present, len_add.push X.frame.iso.inv_monic, len_add.image hf]
  rfl

variable (A : W.Lift X.raw)

omit [Abel C] [Abel M] in
lemma activeWt_eq : activeWt f W A.obj = len D X.out :=
  (wt_iso f A.iso).trans X.wt_eq

lemma rk_project (h : Studio f W) (U : Sb A.obj) :
    rk (X.project A U) = activeWt f W U.obj := by
  rw [show X.project A U = X.present (A.cut U) by rfl, rk_present X h.exact, Backstage.Lift.cut,
    (wt_add f h.exact).push A.iso.hom_monic, (wt_add f h.exact).image h.good.see_exact]
  rfl

lemma rk_quot (h : Studio f W) (U : Sb A.obj) :
    rk (⊤ : Sb X.out) - rk (X.project A U) = activeWt f W U.quot := by
  rw [rk_project X A h, Sb.rk_top, ← X.activeWt_eq A, activeWt_add _ _ h.exact h.good U.short]
  ring

namespace Paid

variable {X A} {d : M → ℝ} {R : ℝ}

lemma pad (h : X.Paid A d R) (Y : Stage f) : (Y.tensor X).Paid (A.pad Y.raw) d R :=
  ⟨h.toPermit, fun Z =>
    (h.bounds (Z ⊗ₒ Y.raw)).iso (activeWt_add _ _ h.exact h.good) h.charge.add
      (h.good.assoc Z Y.raw A.obj).choose⟩

lemma ofIso (h : X.Paid A d R) {Y : Stage f} {B : W.Lift Y.raw} (e : IsoA A.obj B.obj) :
    Y.Paid B d R :=
  ⟨h.toPermit, fun Z =>
    (h.bounds Z).iso (activeWt_add _ _ h.exact h.good) h.charge.add ((W.act.left Z).iso e)⟩

lemma between (h : X.Paid A d R) : Between (activeWt f W) d R R A.obj :=
  (h.bounds _).iso (activeWt_add _ _ h.exact h.good) h.charge.add (h.good.unit _).choose

lemma sum {I : Type} [Finite I] {S : I → Stage f} {L : ∀ i, W.Lift (S i).raw}
    (hp : Permit W f d R) (h : ∀ i, (S i).Paid (L i) d R) :
    (Stage.sum S).Paid (Backstage.Lift.sum L) d R := by
  have ha := activeWt_add _ _ hp.exact hp.good
  exact ⟨hp, fun Z =>
    (Between.sum (fun i => (h i).bounds Z) ha hp.charge.add).iso ha hp.charge.add
      ((W.act.left Z).biproIso _).symm⟩

variable [LengthComplete D]

lemma sound (h : X.Paid A d R) :
    Sound (X.project A) (fun U => d U.obj) R where
  nonneg := h.nonneg
  bot := h.charge.add.bot _
  supermod U V := (h.charge.add.modular U V).symm.le
  upper U := by
    rw [rk_project X A h.toStudio]
    exact h.between.upper U
  lower U := by
    rw [X.rk_quot A h.toStudio, h.charge.add.top, h.charge.add U.short]
    linarith only [h.between.lower U]
  cut_top := project_top ..
  cut_bot := project_bot ..
  cut_sup := X.project_sup A h.toStudio
  cut_inf := X.project_inf A h.toStudio

lemma regular (h : X.Paid A d R) : Regular (X.rent A d R) R :=
  h.sound.regular

lemma top (h : X.Paid A d R) : X.rent A d R ⊤ = d A.obj :=
  h.sound.toll_top.trans (h.charge.add.top _)

lemma hit (h : X.Paid A d R) (U : Sb A.obj) : d U.obj ≤ X.rent A d R (X.project A U) :=
  h.sound.hit U

end Paid

end Stage

/-! ## Empty charges; mirror lifts -/

lemma Permit.zero (h : Studio f W) {R : ℝ} (hR : 0 ≤ R) :
    Permit W f (fun _ => 0) R :=
  ⟨h, ⟨fun _ _ _ _ _ _ => (zero_add _).symm, fun _ _ => (mul_zero _).symm⟩, hR⟩

lemma Stage.Paid.zero (X : Stage f) (A : W.Lift X.raw) (h : Studio f W) {R : ℝ} (hR : 0 ≤ R) :
    X.Paid A (fun _ => 0) R :=
  ⟨Permit.zero h hR, fun _ =>
    ⟨fun _ => mul_nonneg hR (activeWt_nonneg ..),
     fun _ => neg_nonpos.mpr (mul_nonneg hR (activeWt_nonneg ..))⟩⟩

@[instance_reducible]
def mirror (C : Ac.{0}) [Tensor C] : Backstage C C where
  see := AF.id C
  act := tensorBi C
  over _ _ := .refl _

lemma mirror_good [TensorExact C] : (mirror C).Good where
  see_exact := fun _ _ _ _ _ h => h
  act_exact := ⟨tLeft_exact, tRight_exact⟩
  natural _ _ := by simp [mirror, tensorBi]
  assoc X Y B := ⟨tAssoc X Y B, by simp [mirror, tensorBi]⟩
  unit B := ⟨tLUnit B, by simp [mirror, tensorBi]⟩

omit [Abel C] in
lemma has_mirror {X Y : C} (A : (mirror C).Lift X) (B : (mirror C).Lift Y) (e : IsoA X Y) :
    A.Has B e :=
  ⟨(A.iso.trans e).trans B.iso.symm, by simp [mirror]⟩

namespace Stage

variable (X : Stage f)

@[instance_reducible]
def selfLift : (mirror C).Lift X.raw :=
  (mirror C).plain X.raw

omit [Measured D] in
lemma project_selfLift : X.project X.selfLift = X.present := by
  funext U
  simp [project, selfLift, Backstage.plain, Backstage.Lift.cut, mirror, present]

lemma paid_selfLift [TensorExact C] (hf : f.Exact) {R : ℝ} (hR : 0 ≤ R) :
    X.Paid X.selfLift (fun _ => 0) R :=
  Paid.zero _ _ ⟨hf,mirror_good⟩ hR

variable [LengthComplete D]

def barrier (R : ℝ) : Sb X.out → ℝ :=
  toll X.present (fun _ => 0) R

lemma rent_selfLift (R : ℝ) : X.rent X.selfLift (fun _ => 0) R = X.barrier R := by
  rw [rent, project_selfLift]; rfl

lemma barrier_sound [TensorExact C] (hf : f.Exact) {R : ℝ} (hR : 0 ≤ R) :
    Sound X.present (fun _ => 0) R := by
  have s := (X.paid_selfLift hf hR).sound
  rw [project_selfLift] at s
  exact s

end Stage

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
