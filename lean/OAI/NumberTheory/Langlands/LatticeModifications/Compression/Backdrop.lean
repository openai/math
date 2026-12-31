module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Snapshot
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Patch

/-!
# The grid for a short patch

* Side grid fitted to lattice with small distortion.
* Sufficiently many peels fit under the log-size budget.

We allow a depth multiplier `l`, e.g. to have prescribed divisibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

namespace Budget

variable (b : Budget)

def k : ℕ+ := ⟨⌈b.δ⁻¹⌉₊, Nat.ceil_pos.mpr (inv_pos.mpr b.δ_pos)⟩

lemma k_lower : 1 ≤ b.δ * b.k.val := by
  rw [←div_le_iff₀' b.δ_pos, one_div]
  exact Nat.le_ceil _

lemma k_upper : b.δ * b.k.val ≤ 2 := by
  apply (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (inv_pos.mpr b.δ_pos).le).le b.δ_pos.le).trans
  rw [mul_add, mul_inv_cancel₀ b.δ_pos.ne']
  linarith [b.δ_le]

lemma k_upper_sq : (b.k.val:ℝ) ^ 2 * b.ε ≤ 4 * b.δ ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg b.δ_pos.le (by positivity)) b.k_upper 2
  rw [←b.δ_four]
  linear_combination b.δ ^ 2 * h

/-- Smallness for the grid. -/
structure Fits : Prop where
  small : b.δ ≤ 1 / 2
  fits : 4 * b.L * b.δ ≤ 1

lemma eventually_fits : ∀ᶠ b in sharp, b.Fits := by
  filter_upwards [tiny_δ.against (1 / 2),
    (tiny_δ.mul_left ((Tame.const 4).mul tame_L)).against 1] with b h k
  exact ⟨h, k⟩

lemma eventually_k (l : ℕ+) : ∀ᶠ b in sharp, l ≤ b.k := by
  filter_upwards [(tiny_δ.const_mul l.val).against 1] with b hb
  have h := hb.trans b.k_lower
  rw [mul_comm _ b.δ, mul_le_mul_iff_right₀ b.δ_pos] at h
  exact_mod_cast (show l.val ≤ _ by exact_mod_cast h)

end Budget

structure PatchKit (ι B : Type) [Fintype ι] [AddCommGroup B] (M : Lab finiteKit) where
  b : Budget
  fits : b.Fits
  m : Msg ι B M
  R : ℝ
  S : ℝ
  msg : PatchMsg m R S b.ε
  size : S ≤ b.L
  l : ℕ+
  le : l ≤ b.k

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit}

namespace PatchKit
variable (p : PatchKit ι B M)

lemma dim : (Nat.card ι : ℝ) ≤ p.b.L := p.msg.dim.trans p.size

abbrev σ := p.m.σ
lemma pos : Vpos p.σ := p.msg.valid.pos

def dq : ℕ+ := match p.m.smooth with
  | none => 1
  | some s => s.scale.d * s.scale.q

def cell : Cell := ⟨p.b.k * p.b.k, p.dq * (p.b.k * p.l)⟩

abbrev box : Box ι := fun _ => p.cell

lemma supports : p.box.Supports p.m.smooth := by
  rintro s hs
  rw [box, cell, dq, hs]
  exact dvd_mul_right _ _

lemma squares : p.box.Squares p.b.δ :=
  fun _ => ⟨p.b.k, rfl, p.b.k_lower⟩

lemma depth_dvd : p.l.val ∣ p.cell.depth.val :=
  dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma good : p.box.Good p.b.δ := by
  intro i
  have h {n : ℕ+} (hd : p.b.k.val ∣ n.val) : 1 ≤ p.b.δ * n.val :=
    p.b.k_lower.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_dvd n.pos hd)) p.b.δ_pos.le)
  exact ⟨h (dvd_mul_left _ _), h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)⟩

lemma tiny_side : p.cell.bins.val * p.b.ε ≤ 4 * p.b.δ ^ 2 := by
  change ((p.b.k.val * p.b.k.val:ℕ):ℝ) * _ ≤ _
  rw [Nat.cast_mul, ←sq]
  exact p.b.k_upper_sq

lemma mesh_le (i) : p.box.mesh p.σ i ≤ p.b.δ * p.σ i := by
  rw [Box.mesh, Cell.mesh, div_le_iff₀ (by positivity)]
  have := p.pos i
  linear_combination p.σ i * (p.good i).2

abbrev E := Real.exp p.S

lemma E_lower : 3 ≤ p.E := by
  have := p.msg.size
  linarith [Real.add_one_le_exp p.S]

lemma E_pos : 0 < p.E := Real.exp_pos _

lemma depth_le : (p.cell.depth.val : ℝ) ≤ p.E ^ 5 := by
  have dq : (p.dq.val:ℝ) ≤ p.E := by
    unfold dq
    cases hs : p.m.smooth with
    | none => simpa using (show 1 ≤ p.E from by linarith [p.E_lower])
    | some s =>
      have h := p.msg.log_step hs
      rw [Scale.η, one_div, Real.log_inv, neg_neg, Real.log_le_iff_le_exp (by positivity)] at h
      simpa using h
  have k : (p.b.k.val:ℝ) ≤ p.E ^ 2 := by
    have h := p.msg.log_tol
    rw [←Real.log_inv, Real.log_le_iff_le_exp (inv_pos.mpr p.b.positive)] at h
    calc
      _ ≤ p.b.δ⁻¹ * 2 := by rw [le_inv_mul_iff₀ p.b.δ_pos];exact p.b.k_upper
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul ((inv_anti₀ p.b.positive p.b.ε_le).trans h)
          (by linarith [p.E_lower]) (by norm_num) p.E_pos.le
  have := p.E_pos
  rw [show p.E ^ 5 = p.E * (p.E ^ 2 * p.E ^ 2) by ring]
  change ((p.dq.val * (p.b.k.val * p.l.val):ℕ):ℝ) ≤ _
  rw [Nat.cast_mul, Nat.cast_mul]
  have l := (Nat.cast_le (α:=ℝ)).mpr (show p.l.val ≤ _ from p.le)
  gcongr;exact l.trans k

end PatchKit

structure Backdrop (p : PatchKit ι B M) (D : ALab finiteKit) where
  J : Mark ι B D
  pm : PatchMark p.σ J p.R p.b.ε
  A : V ι ≃ₗ[ℝ] V ι
  near : NearId p.σ A p.b.δ
  le : (J.push A (.refl B)).J ≤ p.box.outer p.σ B
  o : Catalyst ι B
  model : o.Models (J.push A (.refl B)).J0 (p.box.outer p.σ B)

lemma PatchKit.backdrop [Finite B] (p : PatchKit ι B M)
    (J : Mark ι B D) (h : PatchMark p.σ J p.R p.b.ε) :
    ∃ a : Backdrop p D, a.J = J := by
  have bound : (Nat.card ι : ℝ) * p.cell.bins.val * p.b.ε ≤ p.b.δ := by
    have := p.b.pos
    have := p.b.positive
    have := p.b.δ_pos
    rw [mul_assoc]
    apply (mul_le_mul p.dim p.tiny_side (by positivity) (by positivity)).trans
    linear_combination p.b.δ * p.fits.fits
  obtain ⟨A, near, le⟩ := h.wide.round_grid p.pos (p.box.side_pos p.pos)
    (by positivity) (fun _ => le_rfl) bound (p.fits.small.trans_lt (by norm_num))
  obtain ⟨o, ho⟩ := (h.mark.push A (.refl B)).exists_models (p.box.side_pos p.pos) le
  exact ⟨⟨J, h, A, near, le, o, ho⟩, rfl⟩

namespace Backdrop
variable {p : PatchKit ι B M} (a : Backdrop p D)

abbrev mark := a.J.push a.A (.refl B)

lemma valid : a.mark.Valid := a.pm.mark.push ..

abbrev Address := a.o.C × p.box.Noise

abbrev Has (y : G ι B) (i : a.Address) :=
  p.box.Address p.σ a.o (move a.A (.refl B) y) i.1 i.2

lemma unique {y : G ι B} {i j : a.Address} (hi : a.Has y i) (hj : a.Has y j) :
    i = j := by
  have e : i.2 = j.2 := by
    apply (p.box.trans_node (B:=B) p.pos).inj
    exact Cong.of_mem (by simpa using sub_mem hi.mem hj.mem)
  exact Prod.ext (by rw [←hi.eq, ←hj.eq, e]) e

abbrev A' := move a.A (.refl B)

lemma period {y : G ι B} (hy : y ∈ a.J.J0) : a.A' y ∈ a.mark.J0 := by
  rwa [mark, A', Mark.push_J0, ML.move_mem_push]

lemma add_period {y z : G ι B} {i} (hy : a.Has y i) (hz : z ∈ a.J.J0) :
    a.Has (y + z) i := by
  have hm := a.model.le (a.period hz)
  rw [Has, map_add]
  constructor
  · rw [add_right_comm]; exact add_mem hy.mem hm
  · rw [add_right_comm, a.model.add _ hy.mem _ hm, hy.eq,
      (a.model.zero_iff hm).2 (a.period hz), add_zero]

lemma lift (i : a.Address) : ∃ y, a.Has y i ∧ ‖y.1‖ ≤ p.R / 8 := by
  obtain ⟨r, hr, he⟩ := a.model.surj i.1
  obtain ⟨x, hx⟩ := a.A'.surjective (r - p.box.node p.σ i.2)
  have hi : a.Has x i := by
    constructor <;> rw [show move a.A _ x = _ from hx, sub_add_cancel] <;> assumption
  obtain ⟨z, hz, close⟩ := a.pm.net x.1
  exact ⟨x - z, by rw [sub_eq_add_neg]; exact a.add_period hi (neg_mem hz), close⟩

private lemma int_pos {y : G ι B} (hy : ‖y.1‖ ≤ p.R / 8) {i} (hi : a.Has y i) (j : ι) :
    ∃ n : ℤ, a.A y.1 j = n * p.box.mesh p.σ j ∧ |(n:ℝ)| ≤ p.E ^ 7 := by
  obtain ⟨n, e⟩ := mem_grid.mp hi.inner j
  rw [move_fst] at e
  refine ⟨n, e, ?_⟩
  have h1 : ‖scaled p.σ y.1‖ ≤ p.E := by
    refine scaled_le p.pos p.E_pos.le fun j => (norm_le_pi_norm y.1 j).trans ?_
    refine (hy.trans (show p.R / 8 ≤ p.R by linarith [p.msg.pos])).trans ?_
    rw [←div_le_iff₀ (p.pos j)]
    exact (Real.log_le_iff_le_exp (div_pos p.msg.pos (p.pos j))).mp (p.msg.log_ratio j)
  have h2 : |a.A y.1 j / p.σ j| ≤ p.E ^ 2 := by
    rw [sq]
    exact ((scaled_abs_le ..).trans (a.near.upper _)).trans
      (mul_le_mul (by linarith [p.E_lower, p.b.δ_le]) h1 (norm_nonneg _) p.E_pos.le)
  have hs := p.pos j
  rw [show (n:ℝ) = a.A y.1 j / p.σ j * p.cell.depth.val by
      rw [e, Box.mesh, PatchKit.box, Cell.mesh]
      field_simp, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ p.cell.depth.val by positivity),
    show 7=2 + 5 from rfl, pow_add]
  exact mul_le_mul h2 p.depth_le (by positivity) (sq_nonneg _)

lemma log_card [Subsingleton B] :
    Real.log (Nat.card a.Address) ≤ p.S ^ 5 := by
  let N : ℤ := ⌊p.E ^ 7⌋
  let z := Finset.Icc (-N) N
  have nonneg : 0 ≤ N := Int.floor_nonneg.mpr (pow_nonneg p.E_pos.le _)
  have size : (Nat.card z : ℝ) ≤ p.E ^ 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have h := congrArg (Int.cast (R:=ℝ)) (Int.card_Icc_of_le (-N) N (by omega))
    push_cast at h
    rw [h, pow_succ]
    have he : 1 ≤ p.E ^ 7 := one_le_pow₀ (by linarith [p.E_lower])
    nlinarith [p.E_lower, show (N:ℝ) ≤ p.E ^ 7 from Int.floor_le _]
  choose y hi hy using a.lift
  have ex i j : ∃ n : z, a.A (y i).1 j = (n.val:ℝ) * p.box.mesh p.σ j := by
    obtain ⟨n, e, h⟩ := a.int_pos (hy i) (hi i) j
    exact ⟨⟨n, Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by simpa using h)))⟩, e⟩
  choose n hn using ex
  have inj : Function.Injective n := by
    intro i k h
    have he : y i = y k := Prod.ext (a.A.injective
      (funext fun j => by rw [hn, hn, h])) (Subsingleton.elim ..)
    exact a.unique (hi i) (he.symm ▸ hi k)
  have count : (Nat.card a.Address : ℝ) ≤ (p.E ^ 8) ^ Nat.card ι := by
    have bound := Nat.card_le_card_of_injective n inj
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, ←Nat.card_eq_fintype_card] at bound
    refine (Nat.cast_le (α:=ℝ) |>.mpr bound).trans ?_
    rw [Nat.cast_pow]
    gcongr
  have s0 : 0 ≤ p.S := by linarith [p.msg.size]
  have s3 : 8 ≤ p.S ^ 3 := by
    simpa [show (2:ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) p.msg.size 3
  apply (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) count).trans
  rw [Real.log_pow, Real.log_pow, PatchKit.E, Real.log_exp]
  push_cast
  linear_combination 8 * p.S * p.msg.dim + p.S ^ 2 * s3

end Backdrop
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
