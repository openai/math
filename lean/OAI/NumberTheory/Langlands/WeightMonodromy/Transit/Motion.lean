module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Transit.Frame
public import OAI.NumberTheory.Langlands.WeightMonodromy.Transit.Range
import Mathlib.Tactic.Group

/-!
# Conjugating near a torus element to get block form

Claim (`large` below): the conjugates of clean elements form a `Large` set.
For this we approximate near `t`, a torus element separating the different
weights. In the coordinate ring of the ambient group let `I` be the maximal
ideal at `t`. We conjugate the generic matrix by regular functions so that
the resulting `z` has off-block entries in any prescribed `I^n`. Here is the
step raising the order:

Conjugate `z` again, by `za` where `a` is any element of the torus. This
adds `zΔz⁻¹`, where `Δ=aza⁻¹-z` already has order n. To that order this is
`tΔt⁻¹`, so in each position we are just scaling the entry by a constant
depending on a weight ratio and `a`. Off-block means nontrivial ratio; we
can choose `a` to kill such an entry. Then we repeat for all off-block
positions, one at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Transit

set_option autoImplicit false

open Set Function Module Langlands LAG Langlands.WeightMonodromy Degree

variable {k G : Type} [Field k] [Group G] [Coord k G]
  {X : FRep k G} {T : Subgroup G} {ι : Type}

namespace Frame

variable (F : Frame X T ι)

def I : Ideal (coord k G) := RingHom.ker (point k (F.t : G))

/-- Multiplier upon conjugating by `za`. -/
def scale (i j : ι) (a : T) : k :=
  1 + F.ratio i j F.t * (F.ratio i j a - 1)

theorem exists_kill [IsAlgClosed k] [Affine k G] [RegularGroup k G]
    {i j} (h : F.w i ≠ F.w j) :
    ∃ a, F.scale i j a = 0 := by
  let r := F.ratio i j F.t
  have h0 : r ≠ 0 := ((Group.isUnit F.t).map (F.ratio i j)).ne_zero
  obtain ⟨a, ha⟩ := F.ratio_surj h (div_ne_zero (sub_ne_zero.mpr (F.ratio_sep h)) h0)
  refine ⟨a, ?_⟩
  rw [scale, ha, mul_sub, mul_div_cancel₀ _ h0, mul_one]
  change 1 + (r - 1 - r) = 0
  ring

/-- Conjugation by `y`, preserving `t`. -/
structure Motion where
  y : G → G
  reg : Regular k y
  at_t : Commute (y F.t) (F.t : G)

section Expansion

variable [Fintype ι] [DecidableEq ι]

private def coeff (i j r s : ι) (w : G) : k :=
  F.mat w i r * F.mat w⁻¹ s j

private theorem diff_conj (w u v : G) (i j) :
    F.mat (w * u * w⁻¹) i j - F.mat (w * v * w⁻¹) i j =
    ∑ s, ∑ r, F.coeff i j r s w * (F.mat u r s - F.mat v r s) := by
  simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  unfold coeff
  ring

private theorem error_formula (z : G) (a : T) (i j) :
    F.mat (z * ((a : G) * z * (a : G)⁻¹) * z⁻¹) i j - F.scale i j a * F.mat z i j =
    ∑ s, ∑ r, (F.coeff i j r s z - F.coeff i j r s F.t) *
      ((F.ratio r s a - 1) * F.mat z r s) := by
  let u := (a : G) * z * (a : G)⁻¹
  have hu (r s) : (F.ratio r s a - 1) * F.mat z r s =
      F.mat u r s - F.mat z r s := by
    rw [sub_mul, one_mul, F.mat_conj]
  simp only [hu]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← diff_conj, ← diff_conj, mul_inv_cancel_right, F.mat_conj, F.mat_conj,
    F.mat_conj, scale]
  unfold u
  ring

end Expansion

namespace Motion

variable {F} (m : Motion F)

def z (x : G) : G := m.y x * x * (m.y x)⁻¹

theorem z_t : m.z F.t = F.t := by
  rw [z, m.at_t.eq, mul_inv_cancel_right]

variable [RegularGroup k G]

theorem regular_z : Regular k m.z := (m.reg.mul regular_id).mul m.reg.inv

variable [Fintype ι] [DecidableEq ι]

/-- The entries as coordinates on G. -/
def entry (i j : ι) : coord k G :=
  ⟨_, ((F.regular_mat.comp m.regular_z).matrix_elem i j).mem⟩

def Order (n : ℕ) : Prop := ∀ i j, F.w i ≠ F.w j → m.entry i j ∈ F.I ^ n

def step (a : T) : Motion F where
  y x := m.z x * (a : G) * m.y x
  reg := (m.regular_z.mul regular_const).mul m.reg
  at_t := by
    rw [m.z_t]
    exact ((Commute.refl _).mul_left (F.commute_block (F.block_diag a) F.t)).mul_left m.at_t

theorem step_z (a : T) (x) :
    (m.step a).z x = m.z x * ((a : G) * m.z x * (a : G)⁻¹) * (m.z x)⁻¹ := by
  simp only [z, step]
  group

local notation "C" => algebraMap k (coord k G)

/-- The error is of strictly higher order. -/
theorem step_error {n} (h : m.Order n) (a : T) (i j) :
    (m.step a).entry i j - C (F.scale i j a) * m.entry i j ∈ F.I ^ (n + 1) := by
  let c (r s : ι) : coord k G :=
    ⟨fun x => F.coeff i j r s (m.z x) - F.coeff i j r s F.t,
      ((((F.regular_mat.comp m.regular_z).matrix_elem _ _).mul
        ((F.regular_mat.comp m.regular_z.inv).matrix_elem _ _)).sub regular_const).mem⟩
  have eq : (m.step a).entry i j - C (F.scale i j a) * m.entry i j =
      ∑ s, ∑ r, c r s * (C (F.ratio r s a - 1) * m.entry r s) := by
    refine Subtype.ext (funext fun x => ?_)
    rw [← point_apply, ← point_apply]
    simp only [map_sum]
    change F.mat ((m.step a).z x) i j - _ = _
    rw [step_z]
    exact F.error_formula (m.z x) a i j
  rw [eq, pow_succ']
  refine Ideal.sum_mem _ (fun s _ => Ideal.sum_mem _ fun r _ => Ideal.mul_mem_mul ?_ ?_)
  · refine RingHom.mem_ker.mpr ?_
    change F.coeff _ _ _ _ (m.z F.t) - _ = 0
    rw [m.z_t, sub_self]
  · by_cases hrs : F.w r = F.w s
    · rw [F.ratio_same hrs, sub_self, map_zero, zero_mul]
      exact Ideal.zero_mem _
    exact Ideal.mul_mem_left _ _ (h _ _ hrs)

theorem step_keep {n} (h : m.Order n) (a : T) {e i j} (he : e ≤ n + 1)
    (hij : m.entry i j ∈ F.I ^ e) :
    (m.step a).entry i j ∈ F.I ^ e :=
  (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ hij)).mp
    (Ideal.pow_le_pow_right he (m.step_error h a i j))

end Motion

variable [RegularGroup k G] [Affine k G] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]

abbrev Off := {p : ι × ι // F.w p.1 ≠ F.w p.2}

theorem approximate (n : ℕ) : ∃ m : Motion F, m.Order n := by
  induction n with
  | zero =>
    exact ⟨⟨_, regular_const, Commute.one_left _⟩, fun _ _ _ => by simp⟩
  | succ n ih =>
    suffices ∀ s : Finset F.Off, ∃ m : Motion F, m.Order n ∧
        ∀ p ∈ s, m.entry p.val.1 p.val.2 ∈ F.I ^ (n + 1) by
      classical
      obtain ⟨m, -, hm⟩ := this Finset.univ
      exact ⟨m, fun i j hij => hm ⟨(i, j), hij⟩ (Finset.mem_univ _)⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m, hm, by simp⟩
    | insert p s _ ih' =>
      obtain ⟨m, hm, hs⟩ := ih'
      obtain ⟨a, ha⟩ := F.exists_kill p.property
      refine ⟨m.step a, fun _ _ h => m.step_keep hm a n.le_succ (hm _ _ h), fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa only [ha, map_zero, zero_mul, sub_zero] using
          m.step_error hm a q.val.1 q.val.2
      · exact m.step_keep hm a le_rfl (hs q hq)

end Frame

variable [RegularGroup k G] [Affine k G] [IsAlgClosed k]

theorem large (hf : Injective X.ρ) (hx : X.Algebraic) (ht : Torus X T)
    (hirr : ZIrred k (univ : Set G)) :
    Large k {x | ∃ y : G, Clean T (MulAut.conj y x)} := by
  classical
  obtain ⟨ι, _, ⟨F⟩⟩ := frame_exists hf hx ht
  obtain ⟨q, reg, ne, good⟩ := F.clean_open
  let Z (p : G × G × k) := MulAut.conj p.2.1 p.1
  have hz : Regular k Z :=
    (regular_snd.fst.mul regular_fst).mul regular_snd.fst.inv
  let entry (ij : F.Off) : coord k (G × G × k) :=
    ⟨_, ((F.regular_mat.comp hz).matrix_elem ij.val.1 ij.val.2).mem⟩
  let invert : coord k (G × G × k) :=
    ⟨fun p => 1 - q (Z p) * p.2.2,
     (regular_const.sub ((reg.comp hz).mul regular_snd.snd)).mem⟩
  refine Large.of_approx hirr regular_fst (insert invert (range entry)) ?_ F.t ?_
  · intro p hp
    refine ⟨p.2.1, good (Z p) (fun i j h => hp _ (.inr ⟨⟨(i, j), h⟩, rfl⟩)) (fun h => ?_)⟩
    have eq : 1 - q (Z p) * p.2.2 = 0 := hp invert (.inl rfl)
    rw [h, zero_mul, sub_zero] at eq
    exact one_ne_zero eq
  · intro n
    obtain ⟨m, hm⟩ := F.approximate n
    let r : coord k G := ⟨_, (reg.comp m.regular_z).mem⟩
    have nr : point k (F.t : G) r ≠ 0 := by
      change q (m.z F.t) ≠ 0
      rwa [m.z_t]
    obtain ⟨s, hs⟩ := approx_inv _ n nr
    refine ⟨_, regular_id.prodMk (m.reg.prodMk (regular_iff_mem.mpr s.property)),
      fun _ => rfl, ?_⟩
    rintro _ (rfl | ⟨ij, rfl⟩)
    · exact hs
    · exact hm _ _ ij.property
