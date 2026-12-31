module

public import OAI.NumberTheory.Langlands.TimeMultLemmas
public import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.FixedHom
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsCharacter

/-!
# The polar multiplicities

Paper 2, orthogonality of first traces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Orthog

open Analysis.Langlands

open URep

variable {G : Type*} [Group G] [TopologicalSpace G]
  (X Y : Class (TimeGroup G))

/-- Frequencies occurring as pure-time constituents. -/
def modes : Finset ℝ := X.finite_timeMult_support.toFinset

lemma mem_modes {t : ℝ} : t ∈ modes X ↔ X.timeMult t ≠ 0 :=
  Set.Finite.mem_toFinset _

/-- Sum with multiplicities. -/
def multSum (f : ℝ → ℂ) : ℂ := ∑ t ∈ modes X, X.timeMult t * f t

lemma multSum_subset (f : ℝ → ℂ) {s : Finset ℝ} (h : modes X ⊆ s) :
    multSum X f = ∑ t ∈ s, X.timeMult t * f t := by
  apply Finset.sum_subset h
  intro t _ ht
  simp [not_not.mp (mt (mem_modes _).mpr ht)]

lemma multSum_zero (f : ℝ → ℂ) : multSum (0 : Class (TimeGroup G)) f = 0 := by
  simp [multSum]

lemma multSum_add (f : ℝ → ℂ) : multSum (X + Y) f = multSum X f + multSum Y f := by
  have h : modes (X + Y) ⊆ modes X ∪ modes Y := by
    intro t ht
    simp only [Finset.mem_union, mem_modes, Class.timeMult_add] at *
    omega
  rw [multSum_subset _ _ h, multSum_subset X f (Finset.subset_union_left (s₂ := modes Y)),
    multSum_subset Y f (Finset.subset_union_right (s₁ := modes X))]
  simp_rw [Class.timeMult_add, Nat.cast_add, add_mul, Finset.sum_add_distrib]

open scoped Classical in
lemma multSum_irred (p : TimeMode G) (f : ℝ → ℂ) :
    multSum p.irred.val f = if p.1 = 1 then f (-p.2) else 0 := by
  have h : modes p.irred.val ⊆ {-p.2} := by
    intro t ht
    simp [mem_modes, Class.timeMult_irred] at ht
    simpa using ht.2
  rw [multSum_subset _ _ h, Finset.sum_singleton]
  simp [Class.timeMult_irred]

set_option backward.isDefEq.respectTransparency.types false in
lemma irred_unit :
    TimeMode.irred ((1, 0) : TimeMode G) = 1 := by
  apply UDual.char_injective
  funext z
  simp [TimeMode.irred_char, TimeMode.char_apply]

open scoped Classical in
lemma timeMult_one (t : ℝ) :
    (1 : Class (TimeGroup G)).timeMult t = if t = 0 then 1 else 0 := by
  erw [← UDual.val_one, ← irred_unit, Class.timeMult_irred]
  simp

lemma zero_frequency :
    (X * Y.dual).timeMult 0 = Y.homDim X := by
  rw [Class.timeMult_eq, neg_zero, irred_unit, Class.mult, UDual.val_one,
    mul_comm X, Class.homDim_mul_right, one_mul, Class.dual_dual]

variable (G) in
/-- Copy of G at time zero. -/
abbrev atZero : Subgroup (TimeGroup G) := (MonoidHom.fst _ _).ker

open scoped Classical in
lemma fixedDim_irred (p : TimeMode G) :
    p.irred.rep.fixedDim (atZero G) = if p.1 = 1 then 1 else 0 := by
  have eq : atZero G =
      (⊤ : Subgroup G).map (MonoidHom.inr (Multiplicative ℝ) G) := by
    ext ⟨t,g⟩
    change t = 1 ↔ ∃ x ∈ (⊤ : Subgroup G), ((1,x) : TimeGroup G) = (t,g)
    exact ⟨fun h ↦ ⟨g, trivial, by rw [h]⟩,
      fun ⟨_,_,e⟩ ↦ congrArg Prod.fst e.symm⟩
  rw [p.irred_iso.fixedDim, eq, ← FRep.fixedDim_comp, p.rep_comp_inr, ← FRep.homDim_one_left]
  have k : (1 : FRep ℂ G).homDim p.1.rep = p.1.val.mult 1 :=
    (UDual.rep_one.symm.trans (1 : UDual G).val.rep_iso).homDim p.1.val.rep_iso
  rw [k, Class.mult_val]

omit [TopologicalSpace G] in
lemma fixed_char_zero (R : FRep ℂ (TimeGroup G)) (h : R.fixedDim (atZero G) = 0) :
    (R.fixed (atZero G)).char = 0 := by
  have iso : (R.fixed (atZero G)).Iso 0 := by
    rwa [FRep.iso_zero_iff, FRep.dim_fixed]
  rw [iso.char, FRep.char_zero]

/-- Trace expansion on time-zero invariants. -/
theorem trace_expansion (z : TimeGroup G) :
    (X.rep.fixed (atZero G)).char z = multSum X (fun t ↦ timeChar t z.1) := by
  induction X using Class.mode_induction with
  | zero =>
    have hz : ((0 : Class (TimeGroup G)).rep).dim = 0 :=
      (URep.dim_rep _).trans Class.dim_zero
    rw [fixed_char_zero, multSum_zero, Pi.zero_apply]
    exact Nat.eq_zero_of_le_zero (hz ▸ FRep.fixedDim_le _ _)
  | add X Y hx hy =>
    rw [((X.rep_add Y).fixed _).char, (FRep.fixed_prod ..).char, FRep.char_prod,
      Pi.add_apply, hx, hy, multSum_add]
  | mode p =>
    classical
    change (p.irred.rep.fixed (atZero G)).char z = _
    rw [multSum_irred]
    split
    · next hp =>
      have h : p.irred.rep.fixedDim (atZero G) = p.irred.rep.dim := by
        rw [fixedDim_irred, ite_eq_left hp]
        symm
        apply Eq.trans (URep.dim_rep p.irred.urep)
        change p.irred.dim = 1
        rw [TimeMode.irred_dim]
        change p.1.dim = _
        rw [hp, UDual.dim_one]
      rw [(p.irred.rep.fixed_iso_of_le _ ((FRep.fixedDim_eq_dim ..).mp h)).char]
      have hchar : p.irred.rep.char = p.irred.char := URep.char_rep _
      rw [hchar, TimeMode.irred_char, TimeMode.char_apply, hp,
        UDual.char_one, Pi.one_apply, mul_one]
    · next hp =>
      rw [fixed_char_zero, Pi.zero_apply]
      rw [fixedDim_irred, ite_eq_right hp]
/-- So finite expansions have unambiguous coefficients (extend by zero). -/
lemma independent_time :
    LinearIndependent ℂ (fun t : ℝ ↦ (timeChar t : Multiplicative ℝ → ℂ)) :=
  (linearIndependent_monoidHom _ _).comp (fun t : ℝ ↦ (timeChar t).toMonoidHom) <| by
    intro t u h
    apply timeChar_injective
    ext x
    exact DFunLike.congr_fun h x

end OAI.NumberTheory.Langlands.FundamentalCurve.Orthog
