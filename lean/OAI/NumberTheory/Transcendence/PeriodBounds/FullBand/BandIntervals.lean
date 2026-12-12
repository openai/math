module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-!
# Intervals seen on bands

*Arithmetic estimates* E8/G8 and *p-adic Schanuel*. If length gain is preserved after restriction,
the D8 interval lemma applies. Here first consequences about
macroscopic quantities and lattice operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open Filter LimitStates Set
open scoped Alphabet

section

variable [Digit] [Arena.Facts] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]

/-- Retains the length difference. Same as `Resolved` but for any ribbons. -/
def Retains (a b : FullBand B t I) (J : α → DigitBand I) :=
  (b.restrict J).length - (a.restrict J).length = b.length - a.length

/-- Length on restriction relative to cold. -/
def excess (a : FullBand B t I) (J : α → DigitBand I) :=
  (a.restrict J).length - (Obj.anchor B (fun i => Labels (J i)) t.l).length

def gain (a : FullBand B t I) (J : α → Region) :=
  a.excess (fun i => (J i).all I)

/-- A comparison seen through restriction. -/
structure Focus (x y : FullBand B t I) (J : α → DigitBand I) : Prop where
  length : x.Retains y J
  D : (x.restrict J).D (y.restrict J) = x.D y
  Dshift {s : ℝ} (hs : 0 ≤ s) :
    ((x.restrict J).shift (-s)).D (y.restrict J) = x.Dshift s y
  sq : x.Local y → (x.restrict J).sq (y.restrict J) = x.sq y
  le_iff : x.restrict J ≤ y.restrict J ↔ x ≤ y
  inf : (x ⊓ y).restrict J = x.restrict J ⊓ y.restrict J
  sup : (x ⊔ y).restrict J = x.restrict J ⊔ y.restrict J

class Zoom (B : Batch α) (t : Therm) (I : Type) [Finite I] : Prop where
  focus {a b : FullBand B t I} {J} (h : a.Retains b J) {x y}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : x.Focus y J
  restrict_Dshift_le (a b : FullBand B t I) (J) {s : ℝ} (hs : 0 ≤ s) :
    ((a.restrict J).shift (-s)).D (b.restrict J) ≤ a.Dshift s b
  restrict_D_mono (a b : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    (a.restrict J).D (b.restrict J) ≤ (a.restrict K).D (b.restrict K)
  restrict_sq_mono (a b : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    (a.restrict J).sq (b.restrict J) ≤ (a.restrict K).sq (b.restrict K)
  excess_mono (a : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    a.excess J ≤ a.excess K
  excess_sub_le (a : FullBand B t I) {J K : α → DigitBand I} (h : J ≤ᶠ[B.U] K) :
    a.excess K - a.excess J ≤ algebraMap ℝ _ t.width *
      (B.mass (fun i => Labels (K i)) - B.mass (fun i => Labels (J i)))

end

class Lens : Prop extends Core where
  zoom [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    Zoom B t I

attribute [instance] Lens.zoom

export Zoom (restrict_Dshift_le restrict_D_mono restrict_sq_mono excess_mono excess_sub_le)

namespace Retains
export Zoom (focus)
end Retains

variable [Digit] {α : Type} {B : Batch α} {t : Therm}
variable {I : Type} [Finite I] {J K : α → DigitBand I}

section

variable [Arena.Facts] {a b c : FullBand B t I}

lemma excess_eq (a : FullBand B t I) (J) :
    a.excess J = (a.restrict J).length - algebraMap ℝ _ t.l * B.mass (fun i => Labels (J i)) := by
  rw [excess, Obj.length_anchor]

lemma retains_excess :
    a.Retains b J ↔ b.excess J - a.excess J = b.length - a.length := by
  rw [Retains, excess, excess, sub_sub_sub_cancel_right]

lemma resolved_iff {U} :
    a.Resolved b U ↔ a.Retains b (fun i => (U i).all I) := Iff.rfl

lemma resolved_gain {U} :
    a.Resolved b U ↔ b.gain U - a.gain U = b.length - a.length :=
  retains_excess

lemma gain_eq (a : FullBand B t I) (U) :
    a.gain U = (a.onBand U).length - algebraMap ℝ _ t.l *
      B.mass (fun i => Labels ((U i).all I)) := excess_eq ..

namespace Retains

lemma refl (a : FullBand B t I) (J) : a.Retains a J := by simp [Retains]

lemma symm (h : a.Retains b J) : b.Retains a J :=
  Eq.symm (by rw [← neg_sub, ← h, neg_sub])

lemma trans (h : a.Retains b J) (g : b.Retains c J) : a.Retains c J := by
  simpa only [Retains, sub_add_sub_cancel] using congrArg₂ (· + ·) g h

end Retains

namespace Resolved

lemma refl (a : FullBand B t I) (U) : a.Resolved a U := Retains.refl ..

lemma symm {U} (h : a.Resolved b U) : b.Resolved a U := Retains.symm h

lemma trans {U} (h : a.Resolved b U) (g : b.Resolved c U) : a.Resolved c U :=
  Retains.trans h g

end Resolved
end

section

variable [Lens] [B.VanishingBatch] {a b x y : FullBand B t I}

lemma retains_iff_D (h : a ≤ b) :
    a.Retains b J ↔ (b.restrict J).D (a.restrict J) = b.D a := by
  rw [D_of_le h, Obj.D_of_le (restrict_mono J h)]
  exact Iff.rfl

lemma restrict_length_sub_le (h : a ≤ b) (J) :
    (b.restrict J).length - (a.restrict J).length ≤ b.length - a.length := by
  rw [← D_of_le h, ← Obj.D_of_le (restrict_mono J h)]
  exact restrict_D_le ..

lemma Retains.enlarge (r : a.Retains b J) (h : a ≤ b) (e : J ≤ᶠ[B.U] K) :
    a.Retains b K := by
  rw [retains_iff_D h] at *
  exact (restrict_D_le ..).antisymm (r.symm.trans_le (restrict_D_mono b a e))

lemma Retains.sub (r : a.Retains b J) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x.Retains y J := (r.focus hx hy).length

lemma onBand_D_le (a b : FullBand B t I) (U) :
    (a.onBand U).D (b.onBand U) ≤ a.D b :=
  restrict_D_le ..

lemma onBand_sq_le (a b : FullBand B t I) (U) :
    (a.onBand U).sq (b.onBand U) ≤ a.sq b :=
  restrict_sq_le ..

lemma onBand_length_sub_le (h : a ≤ b) (U) :
    (b.onBand U).length - (a.onBand U).length ≤ b.length - a.length :=
  restrict_length_sub_le h _

variable {U V : α → Region}

lemma band_onBand (a : FullBand B t I) (U) :
    (a.onBand U).Band t.l t.u := band_restrict ..

namespace Resolved

lemma enlarge (r : a.Resolved b U) (h : a ≤ b) (e : U ≤ᶠ[B.U] V) : a.Resolved b V :=
  (resolved_iff.mp r).enlarge h (e.mono fun _ k _ => k)

lemma focus (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x.Focus y (fun i => (U i).all I) :=
  (resolved_iff.mp r).focus hx hy

lemma sub (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x.Resolved y U :=
  (r.focus hx hy).length

lemma D (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x.onBand U).D (y.onBand U) = x.D y :=
  (r.focus hx hy).D

lemma Dshift (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {s : ℝ} (hs : 0 ≤ s) :
    ((x.onBand U).shift (-s)).D (y.onBand U) = x.Dshift s y :=
  (r.focus hx hy).Dshift hs

lemma sq (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x.Local y → (x.onBand U).sq (y.onBand U) = x.sq y :=
  (r.focus hx hy).sq

lemma le_iff (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    x.onBand U ≤ y.onBand U ↔ x ≤ y :=
  (r.focus hx hy).le_iff

lemma inf (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x ⊓ y).onBand U = x.onBand U ⊓ y.onBand U :=
  (r.focus hx hy).inf

lemma sup (r : a.Resolved b U) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x ⊔ y).onBand U = x.onBand U ⊔ y.onBand U :=
  (r.focus hx hy).sup

end Resolved

end

section

variable [Core] [B.VanishingBatch] {P : Type} [Finite P] {U : α → Region}

section

variable [StateSpace.TensorFacts]

lemma length_onBand_reindex (a : FullBand B t I) (e : I ≃ P) (U) :
    ((a.reindex e).onBand U).length = (a.onBand U).length := by
  rw [onBand_reindex, Obj.length_relabel (.addEquiv _)]

lemma length_onBand_tensor (a : FullBand B t I) (b : FullBand B t P) (U) :
    ((a.tensor b).onBand U).length = (a.onBand U).length + (b.onBand U).length := by
  rw [onBand_tensor, Obj.length_relabel (.addEquiv _), Obj.length_pack]

lemma length_onBand_pile {Q : Type} [Fintype Q] (a : Q → FullBand B t I) (U) :
    ((pile a).onBand U).length = ∑ j, ((a j).onBand U).length := by
  rw [onBand_pile, Obj.length_relabel (.addEquiv _), Obj.length_packPi]

lemma length_onBand_ctensor (a : ComplexBand B t I) (b : ComplexBand B t P) (U) :
    ((a.ctensor b).onBand U).length = (a.onBand U).length + (b.onBand U).length := by
  rw [ctensor_eq, length_onBand_reindex, length_onBand_tensor]

lemma length_onBand_cfamily {Q : Type} [Fintype Q] (a : Q → ComplexBand B t Unit) (U) :
    ((cfamily a).onBand U).length = ∑ j, ((a j).onBand U).length := by
  rw [cfamily_eq, creindex_eq, cpile_eq, length_onBand_reindex, length_onBand_reindex,
    length_onBand_pile]

end

lemma Local.reindex {a b : FullBand B t I} (h : a.Local b) (e : I ≃ P) :
    (a.reindex e).Local (b.reindex e) := by
  simpa only [Local, D_reindex] using h

lemma Local.tensor {a b : FullBand B t I} {c d : FullBand B t P}
    (h : a.Local b) (k : c.Local d) :
    (a.tensor c).Local (b.tensor d) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨r+s,?_⟩
  rw [map_add, D_tensor, D_tensor, add_add_add_comm]
  exact add_le_add hr hs

lemma Local.pile [StateSpace.TensorFacts] {a b : P → FullBand B t I} (h : ∀ j, (a j).Local (b j)) :
    (pile a).Local (pile b) := by
  let := Fintype.ofFinite P
  unfold Local at h
  choose r hr using h
  refine ⟨∑ j, r j, ?_⟩
  rw [map_sum, D_pile, D_pile, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hr j

lemma Local.ctensor {a b : ComplexBand B t I} {c d : ComplexBand B t P}
    (h : a.Local b) (k : c.Local d) :
    (a.ctensor c).Local (b.ctensor d) := by
  rw [ctensor_eq, ctensor_eq]
  exact (h.tensor k).reindex _

lemma Local.cfamily [StateSpace.TensorFacts] {a b : P → ComplexBand B t Unit} (h : ∀ j, (a j).Local (b j)) :
    (cfamily a).Local (cfamily b) := by
  simp only [cfamily_eq, creindex_eq, cpile_eq]
  exact ((Local.pile h).reindex _).reindex _

variable [StateSpace.TensorFacts]

lemma Resolved.reindex {a b : FullBand B t I} (h : a.Resolved b U) (e : I ≃ P) :
    (a.reindex e).Resolved (b.reindex e) U := by
  simpa only [Resolved, length_onBand_reindex, length_reindex] using h

lemma Resolved.tensor {a b : FullBand B t I} {c d : FullBand B t P}
    (h : a.Resolved b U) (k : c.Resolved d U) :
    (a.tensor c).Resolved (b.tensor d) U := by
  simp only [Resolved, length_onBand_tensor, length_tensor, add_sub_add_comm]
  exact congrArg₂ (· + ·) h k

lemma Resolved.pile {a b : P → FullBand B t I} (h : ∀ j, (a j).Resolved (b j) U) :
    (pile a).Resolved (pile b) U := by
  let := Fintype.ofFinite P
  simp only [Resolved, length_onBand_pile, length_pile, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => h j)

lemma Resolved.ctensor {a b : ComplexBand B t I} {c d : ComplexBand B t P}
    (h : a.Resolved b U) (k : c.Resolved d U) :
    (a.ctensor c).Resolved (b.ctensor d) U := by
  rw [ctensor_eq, ctensor_eq]
  exact (h.tensor k).reindex _

lemma Resolved.cfamily {a b : P → ComplexBand B t Unit} (h : ∀ j, (a j).Resolved (b j) U) :
    (cfamily a).Resolved (cfamily b) U := by
  simp only [cfamily_eq, creindex_eq, cpile_eq]
  exact ((Resolved.pile h).reindex _).reindex _

lemma Saturated.reindex {a b : FullBand B t I} (h : a.Saturated b) (e : I ≃ P) :
    (a.reindex e).Saturated (b.reindex e) := by
  refine ⟨(reindex_le_reindex ..).mpr h.le, h.finite.reindex _, ?_⟩
  rw [length_reindex, length_reindex, sq_reindex, h.sq]

lemma Saturated.tensor {a b : FullBand B t I} {c d : FullBand B t P}
    (h : a.Saturated b) (k : c.Saturated d) :
    (a.tensor c).Saturated (b.tensor d) := by
  refine ⟨(tensor_le_iff ..).mpr ⟨h.le,k.le⟩, h.finite.tensor k.finite, ?_⟩
  rw [length_tensor, length_tensor, sq_tensor, h.sq, k.sq, add_sub_add_comm, mul_add]

lemma Saturated.pile {a b : P → FullBand B t I} (h : ∀ j, (a j).Saturated (b j)) :
    (pile a).Saturated (pile b) := by
  let := Fintype.ofFinite P
  refine ⟨pile_le_iff.mpr (fun j => (h j).le), .pile (fun j => (h j).finite), ?_⟩
  rw [length_pile, length_pile, sq_pile, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (h j).sq)

lemma Saturated.ctensor {a b : ComplexBand B t I} {c d : ComplexBand B t P}
    (h : a.Saturated b) (k : c.Saturated d) :
    (a.ctensor c).Saturated (b.ctensor d) := by
  rw [ctensor_eq, ctensor_eq]
  exact (h.tensor k).reindex _

lemma Saturated.cfamily {a b : P → ComplexBand B t Unit} (h : ∀ j, (a j).Saturated (b j)) :
    (cfamily a).Saturated (cfamily b) := by
  simp only [cfamily_eq, creindex_eq, cpile_eq]
  exact ((Saturated.pile h).reindex _).reindex _

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand
