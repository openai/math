module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.SlotOps
public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageMore

/-!
# Blocks with one lift per slot

Elementary energy ingredients: fee degree (summing all the slot tolls)
and its compatibilities with block operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac
open Backstage

variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
variable {W : Backstage C M} {f : TFun C D}
variable {I J K : Type}

/-- A block in a given backstage/realization setup. We bundle the stage (raw and realized
coordinates) with lifts, indexed by a slot type. -/
structure Block (W : Backstage C M) (f : TFun C D) (J : Type) extends Stage f where
  lift : J → W.Lift raw

namespace Block

@[instance_reducible]
def pad (X : Block W f J) (Z : Stage f) : Block W f J :=
  ⟨Z.tensor X.toStage, fun j => (X.lift j).pad Z.raw⟩

@[instance_reducible]
def right (X : Block W f J) (Z : Stage f) : Block W f J :=
  ⟨X.toStage.tensor Z, fun j => (X.lift j).padRight Z.raw⟩

@[instance_reducible]
def sum [Finite I] (X : I → Block W f J) : Block W f J :=
  ⟨Stage.sum (fun i => (X i).toStage), fun j => Lift.sum (fun i => (X i).lift j)⟩

@[instance_reducible]
def tensor (X : Block W f J) (Y : Block W f K) : Block W f (J ⊕ K) :=
  ⟨X.toStage.tensor Y.toStage,
    Sum.elim (X.right Y.toStage).lift (Y.pad X.toStage).lift⟩

/-- An iso, with designated bijection on slots, also realized on lifts along this bijection. -/
structure Wire (X : Block W f J) (Y : Block W f K) (σ : J ≃ K)
    extends X.toStage.Link Y.toStage where
  has (j : J) : (X.lift j).Has (Y.lift (σ j)) raw

namespace Wire

variable {X : Block W f J} {Y : Block W f K} {Z : Block W f I}
variable {σ : J ≃ K} {τ : K ≃ I}

@[instance_reducible]
def refl (X : Block W f J) : Wire X X (.refl J) :=
  ⟨.refl _, fun _ => Lift.has_refl _⟩

@[instance_reducible]
def symm (e : Wire X Y σ) : Wire Y X σ.symm :=
  ⟨e.toLink.symm, fun i => by simpa only [Equiv.apply_symm_apply] using! (e.has (σ.symm i)).symm⟩

@[instance_reducible]
def trans (e : Wire X Y σ) (g : Wire Y Z τ) : Wire X Z (σ.trans τ) :=
  ⟨e.toLink.trans g.toLink, fun j => (e.has j).trans (g.has _)⟩

end Wire

@[instance_reducible]
def braid (X : Block W f J) (Z : Stage f) :
    (X.pad Z).Wire (X.right Z) (.refl J) :=
  ⟨Z.braid X.toStage, fun j => (X.lift j).has_braid _⟩

variable [Abel C] [Abel M]

@[instance_reducible]
def Wire.pad {X : Block W f J} {Y : Block W f K} {σ : J ≃ K} (e : X.Wire Y σ)
    (hw : W.Good) {Z T : Stage f} (k : Z.Link T) :
    (X.pad Z).Wire (Y.pad T) σ :=
  ⟨k.tensor e.toLink, fun j => (e.has j).pad hw _⟩

@[instance_reducible]
def unit (X : Block W f J) (hw : W.Good) :
    (X.pad (Stage.unit f)).Wire X (.refl J) :=
  ⟨X.lUnit, fun _ => hw.has_unit _⟩

@[instance_reducible]
def assoc (X : Block W f J) (hw : W.Good) (Z T : Stage f) :
    (X.pad (Z.tensor T)).Wire ((X.pad T).pad Z) (.refl J) :=
  ⟨Z.assoc .., fun _ => hw.has_assoc ..⟩

@[instance_reducible]
def assocMid (X : Block W f J) (hw : W.Good) (Z T : Stage f) :
    ((X.pad Z).right T).Wire ((X.right T).pad Z) (.refl J) :=
  ⟨Z.assoc .., fun _ => Lift.has_assoc_mid hw ..⟩

@[instance_reducible]
def tensorPad (X : Block W f J) (Y : Block W f K) (hw : W.Good) (Z : Stage f) :
    ((X.pad Z).tensor Y).Wire ((X.tensor Y).pad Z) (.refl _) :=
  ⟨Z.assoc .., by
    rintro (j|k)
    · exact Lift.has_assoc_mid hw _ (X.lift j) _
    · exact hw.has_assoc _ _ (Y.lift k)⟩

@[instance_reducible]
def distrib [Finite I] (X : I → Block W f J) (hw : W.Good) (Z : Stage f) :
    ((sum X).pad Z).Wire (sum fun i => (X i).pad Z) (.refl J) :=
  ⟨Z.distrib _, fun _ => Lift.has_distribute hw ..⟩

variable [Abel D] [Measured D]

/-- The slots are paid for these charges. -/
structure Fair (X : Block W f J) (d : J → M → ℝ) (R : ℝ) : Prop extends Studio f W where
  nonneg : 0 ≤ R
  paid (j : J) : X.Paid (X.lift j) (d j) R

namespace Fair

variable {X : Block W f J} {Y : Block W f K} {R : ℝ} {d : J → M → ℝ} {g : K → M → ℝ}

lemma permit (h : X.Fair d R) (j) : Permit W f (d j) R :=
  (h.paid j).toPermit

lemma move {σ : J ≃ K} (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ j, d j = g (σ j)) :
    Y.Fair g R := by
  refine ⟨h.toStudio, h.nonneg, fun k => ?_⟩
  obtain ⟨j,rfl⟩ := σ.surjective k
  rw [← hd]
  exact (h.paid j).ofIso (e.has j).choose

lemma pad (h : X.Fair d R) (Z : Stage f) :
    (X.pad Z).Fair d R :=
  ⟨h.toStudio, h.nonneg, fun j => (h.paid j).pad Z⟩

lemma right (h : X.Fair d R) (Z : Stage f) :
    (X.right Z).Fair d R :=
  (h.pad Z).move (X.braid Z) (fun _ => rfl)

lemma tensor (h : X.Fair d R) (k : Y.Fair g R) :
    (X.tensor Y).Fair (Sum.elim d g) R := by
  refine ⟨h.toStudio, h.nonneg, ?_⟩
  rintro (i|i)
  · exact (h.right _).paid i
  · exact (k.pad _).paid i

lemma sum [Finite I] {S : I → Block W f J} (hs : Studio f W) (hr : 0 ≤ R)
    (p : ∀ j, Permit W f (d j) R) (h : ∀ i, (S i).Fair d R) : (sum S).Fair d R :=
  ⟨hs, hr, fun j => Stage.Paid.sum (p j) (fun i => (h i).paid j)⟩

end Fair

variable [LengthComplete D] [Fintype J]

def fees (X : Block W f J) (d : J → M → ℝ) (R : ℝ) (x : Sb X.out) : ℝ :=
  ∑ j, X.rent (X.lift j) (d j) R x

namespace Fair

open CategoryTheory.Langlands

variable {X : Block W f J} {R : ℝ} {d : J → M → ℝ}

lemma regular (h : X.Fair d R) : Regular (X.fees d R) (Fintype.card J * R) := by
  simpa using! Regular.sum (fun j => (h.paid j).regular)

lemma fees_top (h : X.Fair d R) : X.fees d R ⊤ = ∑ j, d j (X.lift j).obj :=
  Finset.sum_congr rfl fun j _ => (h.paid j).top

lemma fees_wire [Fintype K] {Y : Block W f K} {g : K → M → ℝ} {σ : J ≃ K}
    (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ j, d j = g (σ j)) (x : Sb X.out) :
    Y.fees g R (e.out.sub x) = X.fees d R x := by
  symm
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  rw [← hd]
  exact (Stage.rent_link (h.permit j) e.toLink (e.has j) _).symm

lemma fees_splits [Fintype I] {S : I → Block W f J}
    (hS : (Block.sum S).Fair d R) (h : ∀ i, (S i).Fair d R) :
    Splits (X := fun i => (S i).out) ((Block.sum S).fees d R) (fun i => (S i).fees d R) :=
  Splits.sum fun j => Stage.rent_splits (hS.permit j) (fun i => (h i).paid j)

variable [TensorExact C] [TensorMeasured D]

lemma fees_pad (h : X.Fair d R) (Z : Stage f) :
    Pads (Y := Z.out) (X.fees d R) ((X.pad Z).fees d R) :=
  Pads.sum fun j => Stage.rent_pad (h.paid j) Z

lemma fees_lower (h : X.Fair d R) (Z : Stage f) {T : ℝ} (hT : 1 ≤ T)
    (z : Sb Z.out) (hz : Z.barrier T z = 0) :
    rk z * X.fees d R ⊤ ≤ (X.pad Z).fees d R ((tRight X.out).sub z) := by
  rw [h.fees_top, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Stage.rent_lower (h.paid j) hT z hz

end Fair

lemma fees_tensor [Fintype K] (X : Block W f J) (Y : Block W f K)
    (d : J → M → ℝ) (g : K → M → ℝ) (R : ℝ) (u : Sb (X.out ⊗ₒ Y.out)) :
    (X.tensor Y).fees (Sum.elim d g) R u =
      (X.right Y.toStage).fees d R u + (Y.pad X.toStage).fees g R u := by
  rw [fees, Fintype.sum_sum_type]
  rfl

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
