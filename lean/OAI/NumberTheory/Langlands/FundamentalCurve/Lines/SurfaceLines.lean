module

public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Lines indexed by profiles

For diagonal places, in a fixed arithmetic. Also used implicitly for
fresh-variable and selected-prime shifts. We will need the negative lines
for twisted vertical categories; in the realization we have both signs.

Profiles are bounded measurable of bounded support, nonnegative. The
order means pointwise; in statements about unit forms often one can
relax to a.e. by equality for zero mass changes.

See fc:axes:surface.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup

open scoped NNReal

/-- Unit line shifts indexed by profiles. We use positive profiles with
their gains and losses. All lattice requirements imposed on losses. -/
structure Lines (G : Type) [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    (R : Arith) where
  /-- Path at profile. -/
  path : Profile G → ℝ → R.UnitForm
  mono (p) : Monotone (path p)
  path_zero (p) : path p 0 = 0
  path_add (p s t) : path p (s+t) = path p s + path p t
  deg (p t) : (path p t).deg = p.mass * t
  /-- Factors through the actual scaled profile. -/
  scale (c : ℝ≥0) (p : Profile G) (t) : path (c • p) t = path p (c*t)
  add (p q t) : path (p + q) t = path p t + path q t
  /-- Join preservation: lattice movement by negative profiles. -/
  lub (p q) : IsLUB {path p (-1), path q (-1)} (path (p ⊓ q) (-1))

namespace Lines

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
    {R : Arith} (L : Lines G R)

variable {p q : Profile G}

@[simp]
theorem zero (t) : L.path 0 t = 0 := by
  simpa [L.path_zero] using L.scale 0 0 t

/-- Negative line. -/
def negative (p : Profile G) := L.path p (-1)

theorem negative_anti : Antitone L.negative := by
  intro p q h
  have r : L.negative q ≤ L.negative (p ⊓ q) :=
    (L.lub p q).1 (by simp [negative])
  rwa [inf_eq_left.mpr h] at r

theorem negative_le (p) : L.negative p ≤ 0 :=
  (L.mono p (by norm_num : (-1 : ℝ) ≤ 0)).trans_eq (L.path_zero p)

@[simp]
theorem negative_zero : L.negative 0 = 0 := L.zero _

theorem negative_add (p q) : L.negative (p + q) = L.negative p + L.negative q :=
  L.add p q _

@[simp]
theorem deg_negative (p) : (L.negative p).deg = -p.mass := by simp [negative, L.deg]

theorem negative_inf (p q) :
    IsLUB {L.negative p, L.negative q} (L.negative (p ⊓ q)) := L.lub p q

theorem negative_sup (p q) :
    IsGLB {L.negative p, L.negative q} (L.negative (p ⊔ q)) := by
  obtain ⟨m, hm⟩ := Form.exists_glb (L.negative_le p) (L.negative_le q)
  have h : L.negative (p ⊔ q) ≤ m := hm.2 (by
    rintro x (rfl|rfl)
    · exact L.negative_anti le_sup_left
    · exact L.negative_anti le_sup_right)
  rcases h.eq_or_lt with h|h
  · rwa [h]
  exfalso
  have hl := Form.deg_lt_of_lt h
  have he := Form.deg_lub_add_deg_glb (L.negative_inf ..) hm
  simp only [deg_negative] at hl he
  linarith [Profile.mass_sup_add_mass_inf p q]

theorem negative_le_iff :
    L.negative q ≤ L.negative p ↔ p.toFun ≤ᵐ[kappa G] q.toFun := by
  rw [← Profile.mass_sub_eq_zero_iff, Profile.mass_sub, sub_eq_zero]
  have hp := L.negative_anti (a := p ⊓ q) (b := p) inf_le_left
  constructor
  · intro h
    have hi : L.negative (p ⊓ q) ≤ L.negative p :=
      (L.negative_inf ..).2 (by rintro x (rfl|rfl); exact le_rfl; exact h)
    simpa using congrArg Form.deg (hp.antisymm hi)
  · intro e
    rcases hp.eq_or_lt with h|h
    · rw [h]
      exact L.negative_anti inf_le_right
    · exfalso
      simpa [e] using Form.deg_lt_of_lt h

theorem path_opposite (p s) : L.path p s + L.path p (-s) = 0 := by
  rw [← L.path_add, add_neg_cancel, L.path_zero]

theorem path_neg (p) {s : ℝ} (hs : 0 ≤ s) :
    L.path p (-s) = L.negative (s.toNNReal • p) := by
  rw [negative, L.scale, Real.coe_toNNReal _ hs, mul_neg_one]

/-- Place on profile of positive mass. -/
def place (p : Profile G) (hp : 0 < p.mass) : R.Place where
  path := L.path p
  weight := p.mass
  weight_pos := hp
  path_mono := L.mono p
  path_zero := L.path_zero p
  path_add := L.path_add p
  path_deg := L.deg p

theorem path_place (hp : 0 < p.mass) : (L.place p hp).path = L.path p := rfl
theorem weight_place (hp : 0 < p.mass) : (L.place p hp).weight = p.mass := rfl

/-- Place of duration-depth on a cell. -/
def box (U : Profile.Cell G) (hU : 0 < U.size) : R.Place :=
  L.place (U.layer 1) (by rwa [U.mass_layer zero_le_one, mul_one])

theorem weight_box (U : Profile.Cell G) (hU : 0 < U.size) :
    (L.box U hU).weight = U.size := by
  rw [box, weight_place, U.mass_layer zero_le_one, mul_one]

theorem negative_box (U : Profile.Cell G) (hU : 0 < U.size) {s : ℝ} (hs : 0 ≤ s) :
    (L.box U hU).path (-s) = L.negative (U.layer s) := by
  rw [box, path_place, L.path_neg _ hs]
  congr 1
  ext x
  by_cases hx : x ∈ U
  · rw [Profile.smul_apply, Real.coe_toNNReal _ hs,
      Profile.Cell.layer_mem' hx hs, Profile.Cell.layer_mem' hx zero_le_one, mul_one]
  rw [Profile.smul_apply, Profile.Cell.layer_notMem hx, mul_zero, Profile.Cell.layer_notMem hx]

end Lines
end OAI.NumberTheory.Langlands.FundamentalCurve
