module

public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.CutTilt

/-!
# Section degree: data and surface inequality

See Paper 2 and cited reference BSDRank, Lemma 10.22. Here we work over
an arbitrary abelian group of probes; no real interpolation is required
for this step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped NNReal

/-- A family of degrees on one cut lattice, indexed by probes, with an
Euler term for pairs of probes. -/
structure MirrorData (L V : Type) [CompleteLattice L] [Ranked L] where
  d : V → Degree L
  e : V → V → ℝ

namespace MirrorData

variable {L V : Type} [CompleteLattice L] [Ranked L] (M : MirrorData L V)

/-- Basic hypotheses: bounded slopes, and homogeneity. -/
structure Basic [AddCommGroup V] : Prop where
  bounded : ∀ x, (M.d x).hn.Bounded
  scale (m : ℕ) (x : V) (hm : 0 < m) : M.d (m • x) = ((m : ℝ≥0)^2) • M.d x
  e_scale (m : ℕ) (x y : V) (hm : 0 < m) : M.e x (m • y) = (m : ℝ)^2 * M.e x y

/-- Regular cut: all degrees finite. -/
def regular (u : L) : Prop := ∀ x, M.d x u ≠ ⊥

/-- Degree, as a real number (only used where finite). -/
def val (x : V) (u : L) : ℝ := (M.d x u).toReal


theorem val_eq {x : V} {u : L} (h : M.d x u ≠ ⊥) :
    (M.val x u : EReal) = M.d x u :=
  EReal.coe_toReal (M.d x |>.ne_top _) h

theorem regular_bot : M.regular ⊥ := fun x => by simp

theorem regular_top : M.regular ⊤ := fun x => (M.d x).top_ne_bot

/-- Polarization, used on regular cuts. -/
def cross [AddCommGroup V] (x y : V) (u : L) : ℝ :=
  (M.val (x+y) u - M.val x u - M.val y u) / 2

/-- Tilt by rank-intersection charges. -/
def tilted [CutOK L] {I : Type} [Fintype I] (x : V) (s : I → ℝ≥0) (F : I → L) :
    Degree L :=
  M.d x + ∑ i, s i • Degree.cut (F i)

/-- Euler term with general charges at regular cuts. -/
def tiltedEuler [AddCommGroup V] {I : Type} [Fintype I] (x y : V) (s t : I → ℝ≥0)
    (h : I → ℝ) (F : I → L) : ℝ :=
  M.e x y +
    (∑ i, (s i * M.val y (F i) + t i * M.val x (F i) - 2 * h i * M.cross x y (F i))) +
    (∑ i, ∑ j, ((s i : ℝ)*t j + (s j : ℝ)*t i - 2*h i*h j) * rk (F i ⊓ F j)) / 2

/-- Weights contributed on the second axis by integral graph biases. -/
def rear {I : Type} (s : I → ℝ≥0) (r : I → ℤ) (i : I) : ℝ≥0 :=
  s i * ((r i).natAbs : ℝ≥0)^2

theorem coe_rear {I : Type} (s : I → ℝ≥0) (r : I → ℤ) (i : I) :
    (rear s r i : ℝ) = s i * (r i : ℝ)^2 := by
  simp [rear]

variable [AddCommGroup V]

/-- Euler term with graph charges. This can make sense even for
nonregular cuts. -/
def graphEuler {I : Type} [Fintype I] (x y : V) (s : I → ℝ≥0) (r : I → ℤ) (F : I → L) : ℝ :=
  M.e x y + (∑ i, s i * M.val (y + r i • x) (F i)) +
    (∑ i, ∑ j, (s i : ℝ)*s j*((r i : ℝ)-r j)^2 * rk (F i ⊓ F j)) / 2

/-- Extended parallelogram law, without regularity. -/
def QuadLaw : Prop :=
  ∀ (x y : V) u, M.d (x+y) u + M.d (x-y) u =
    (M.d x u + M.d y u) + (M.d x u + M.d y u)

theorem val_add (x y : V) (u : L) :
    M.val (x+y) u = M.val x u + M.val y u + 2 * M.cross x y u := by
  unfold cross; ring

theorem cross_comm (x y : V) (u : L) :
    M.cross x y u = M.cross y x u := by
  rw [cross, cross, add_comm]; ring

namespace QuadLaw

variable {M} (h : M.QuadLaw) {u : L} (hu : M.regular u)
include h

theorem finite_pair {x y : V} :
    (M.d (x+y) u ≠ ⊥ ∧ M.d (x-y) u ≠ ⊥) ↔
    (M.d x u ≠ ⊥ ∧ M.d y u ≠ ⊥) := by
  rw [← EReal.add_ne_bot_iff, h, EReal.add_ne_bot_iff, and_self, EReal.add_ne_bot_iff]

theorem finite_add {x y : V} (hx : M.d x u ≠ ⊥) (hy : M.d y u ≠ ⊥) :
    M.d (x+y) u ≠ ⊥ :=
  (h.finite_pair.mpr ⟨hx,hy⟩).1

theorem finite_sub {x y : V} (hx : M.d x u ≠ ⊥) (hy : M.d y u ≠ ⊥) :
    M.d (x-y) u ≠ ⊥ :=
  (h.finite_pair.mpr ⟨hx,hy⟩).2

theorem finite_zero {x : V} (hx : M.d x u ≠ ⊥) : M.d 0 u ≠ ⊥ :=
  sub_self x ▸ h.finite_sub hx hx

theorem finite_neg {x : V} (hx : M.d x u ≠ ⊥) : M.d (-x) u ≠ ⊥ :=
  zero_sub x ▸ h.finite_sub (h.finite_zero hx) hx

theorem regular_of_span {s : Set V} (hs : AddSubgroup.closure s = ⊤)
    (hz : M.d 0 u ≠ ⊥) (hu : ∀ x ∈ s, M.d x u ≠ ⊥) : M.regular u :=
  fun _ => AddSubgroup.closure_induction (p := fun y _ => M.d y u ≠ ⊥)
    hu hz (fun _ _ _ _ => h.finite_add) (fun _ _ => h.finite_neg) (by simp [hs])

include hu

theorem reg (x y : V) :
    M.val (x+y) u + M.val (x-y) u = 2 * M.val x u + 2 * M.val y u := by
  rw [← mul_add, two_mul, ← EReal.coe_eq_coe_iff]
  simp only [EReal.coe_add, M.val_eq (hu _)]
  exact h x y u

theorem val_zero : M.val 0 u = 0 := by
  have hp := h.reg hu 0 0
  rw [add_zero, sub_zero] at hp
  linarith

theorem val_neg (x : V) : M.val (-x) u = M.val x u := by
  have hp := h.reg hu 0 x
  rw [zero_add, zero_sub, h.val_zero hu] at hp
  linarith

theorem cross_self (x : V) : M.cross x x u = M.val x u := by
  have hp := h.reg hu x x
  rw [sub_self, h.val_zero hu] at hp
  unfold cross
  linarith

theorem cross_symmetric_step (x y z : V) :
    M.cross (x+y) z u + M.cross (x-y) z u = 2 * M.cross x z u := by
  unfold cross
  rw [add_right_comm x y z, sub_add_eq_add_sub]
  linarith only [h.reg hu x y, h.reg hu (x+z) y]

theorem cross_zero_left (z : V) : M.cross 0 z u = 0 := by
  rw [cross, zero_add, h.val_zero hu]; ring

theorem cross_neg_left (x z : V) : M.cross (-x) z u = -M.cross x z u := by
  have hp := h.cross_symmetric_step hu 0 x z
  rw [zero_add, zero_sub, h.cross_zero_left hu] at hp
  linarith

theorem cross_add_left (x y z : V) :
    M.cross (x+y) z u = M.cross x z u + M.cross y z u := by
  have hp := h.cross_symmetric_step hu y x z
  rw [add_comm y x, ← neg_sub x y, h.cross_neg_left hu] at hp
  linarith only [hp, h.cross_symmetric_step hu x y z]

theorem cross_add_right (x y z : V) :
    M.cross x (y+z) u = M.cross x y u + M.cross x z u := by
  rw [M.cross_comm, h.cross_add_left hu, M.cross_comm, M.cross_comm z]

theorem cross_zsmul_left (m : ℤ) (x z : V) :
    M.cross (m • x) z u = m * M.cross x z u := by
  let f : V →+ ℝ :=
    ⟨⟨fun y => M.cross y z u, h.cross_zero_left hu z⟩, fun a b => h.cross_add_left hu a b z⟩
  rw [← zsmul_eq_mul]
  exact map_zsmul f m x

theorem cross_zsmul_right (m : ℤ) (x z : V) :
    M.cross x (m • z) u = m * M.cross x z u := by
  rw [M.cross_comm, h.cross_zsmul_left hu, M.cross_comm]

theorem val_zsmul (m : ℤ) (x : V) :
    M.val (m • x) u = (m : ℝ)^2 * M.val x u := by
  rw [← h.cross_self hu, h.cross_zsmul_left hu, h.cross_zsmul_right hu, h.cross_self hu]
  ring

end QuadLaw

theorem graphEuler_eq {I : Type} [Fintype I] (h : M.QuadLaw)
    (x y : V) (s : I → ℝ≥0) (r : I → ℤ) (F : I → L) (hF : ∀ i, M.regular (F i)) :
    M.graphEuler x y s r F =
      M.tiltedEuler x y s (rear s r) (fun i => -((s i : ℝ)*r i)) F := by
  unfold graphEuler tiltedEuler
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [M.val_add, h.val_zsmul (hF i), h.cross_zsmul_right (hF i), M.cross_comm, coe_rear]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [coe_rear, coe_rear]
    ring

end MirrorData
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
