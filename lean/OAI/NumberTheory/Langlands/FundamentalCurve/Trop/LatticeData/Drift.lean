module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique
import Mathlib.Order.Sublattice

/-!
# Relative drift of two exact systems

If two systems `X` and `Y` attain their infimal gains at a lattice `A`,
we can recover the price of the difference of their terms by
comparing the lattices `X ^ n A, Y ^ n A`. Indeed:

* At any lattice where both infima are attained, both are still
  attained after applying either system (finite joins of unit translates).
  Each action even preserves directed distance there.
* We can restrict to that sublattice to compute the price even
  for X⊔Y, by uniqueness of the functional.
* Thus can test near the infimum even while X, Y stay exact.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData

open Filter Topology

variable {k R : Type} {L : Type*} [Field k] [CommRing R] [Algebra k R] [Lattice L]
variable (w : LatticeData k R L)

/-- The system attains its infimal gain. -/
@[expose] public def Tight (X : System k R) (A : L) : Prop :=
  w.gain X A = w.low X

variable {w} {X Y : System k R} {A B C D : L}

public lemma Exact.tight [Nonempty L] (h : w.Exact X A B) : w.Tight X A :=
  le_antisymm (by rw [gain, ← w.alpha_term, h.2]; exact sub_le_sub_right (w.mono h.1) _)
    (w.low_le ..)

lemma Tight.perm (h : w.Tight X A) (u : Rˣ) : w.Tight X (w.perm u A) :=
  (w.gain_perm ..).trans h

lemma Tight.both (h : w.Tight X A) (i : w.Tight X B) :
    w.Tight X (A ⊔ B) ∧ w.Tight X (A ⊓ B) := by
  have t := w.gain_lattice X A B
  unfold Tight at *
  constructor <;> linarith [w.low_le X (A ⊔ B), w.low_le X (A ⊓ B)]

lemma act_closed (s : Sublattice L) (p : ∀ A ∈ s, ∀ u, w.perm u A ∈ s) (h : A ∈ s) :
    w.act X A ∈ s := by
  obtain ⟨_, u, hu⟩ := w.manyUnits.exists_fin_units X
  rw [show w.act X A =
    Finset.univ.sup' Finset.univ_nonempty (fun i => w.perm (u i) A) from
      eq_of_forall_ge_iff fun _ => by simp [w.act_le_gens u hu, Finset.sup'_le_iff]]
  exact Finset.sup'_induction _ _ (fun _ h _ i => s.supClosed h i) (fun _ _ => p A h _)

def scope (w : LatticeData k R L) (X : System k R) : Sublattice L where
  carrier := {A | w.Tight X A}
  supClosed' _ h _ i := (Tight.both h i).1
  infClosed' _ h _ i := (Tight.both h i).2

public lemma Tight.act (h : w.Tight X A) (Y : System k R) : w.Tight X (w.act Y A) :=
  act_closed (X := Y) (w.scope X) (fun _ h' => Tight.perm h') h

public lemma Tight.pow (h : w.Tight X A) (n : ℕ) : w.Tight (X ^ n) A := by
  have : Nonempty L := ⟨A⟩
  induction n with
  | zero => simp [Tight]
  | succ n ih =>
    unfold Tight at *
    rw [pow_succ, low_mul, gain_mul, show w.gain (X ^ n) _ = _ from Tight.act ih X, h]

public lemma Tight.preserve (h : w.Tight X A) (i : w.Tight X B) :
    w.δ (w.act X A) (w.act X B) = w.δ A B := by
  rw [δ, δ, ← act_sup]
  have h' := (h.both i).1
  unfold Tight gain at h h'
  linarith

section
variable [Nonempty L]

public lemma Exact.δ_act (h : w.Exact X A B) :
    w.δ (w.act X A) B = 0 ∧ w.δ B (w.act X A) = 0 := by
  rw [δ, δ, sup_of_le_right h.1, sup_of_le_left h.1]
  refine ⟨?_, sub_self _⟩
  have t := h.tight
  rw [Tight, gain, ← w.alpha_term, h.2] at t
  exact sub_eq_zero.mpr (sub_left_inj.mp t).symm

public lemma Exact.patch (h : w.Exact X A B) (i : w.Exact Y C D) :
    w.δ B D = w.δ (w.act X A) (w.act Y C) := by
  obtain ⟨h, h'⟩ := h.δ_act
  obtain ⟨i, i'⟩ := i.δ_act

  linarith [w.triangle B (w.act X A) D, w.triangle (w.act X A) B D,
    w.triangle (w.act X A) D (w.act Y C), w.triangle (w.act X A) (w.act Y C) D]

public lemma Exact.preserve (h : w.Exact X A B) (i : w.Exact X C D) :
    w.δ B D = w.δ A C := by
  rw [h.patch i, h.tight.preserve i.tight]
end

section
variable (w) (s : Sublattice L) (p : ∀ A ∈ s, ∀ u, w.perm u A ∈ s)

def restrict (p : ∀ A ∈ s, ∀ u, w.perm u A ∈ s) : LatticeData k R s where
  deg A := w.deg A
  perm u := {
    toFun A := ⟨_, p _ A.property u⟩
    invFun A := ⟨_, p _ A.property u⁻¹⟩
    left_inv A := Subtype.ext (by simp [← perm_mul])
    right_inv A := Subtype.ext (by simp [← perm_mul])
    map_rel_iff' := (w.perm u).le_iff_le }
  binds A B := w.binds A B
  manyUnits := w.manyUnits
  mono _ _ h := w.mono h
  modular _ _ := w.modular ..
  shift _ _ _ := w.shift ..
  perm_mul _ _ _ := Subtype.ext (w.perm_mul ..)
  unit_binds _ _ _ := w.unit_binds ..

lemma same_gain (A : s) :
    (w.restrict s p).gain X A = w.gain X A := by
  rw [gain, show (w.restrict s p).act X A = ⟨_, act_closed (X := X) s p A.property⟩ from
    eq_of_forall_ge_iff fun _ => ((w.restrict s p).act_le ..).trans (w.act_le ..).symm]
  rfl

include p in
lemma restrict_hit {r : ℝ} (ha : A ∈ s) (hr : w.low X < r) :
    ∃ B ∈ s, w.gain X B < r := by
  let v := w.restrict s p
  have : Nonempty L := ⟨A⟩
  have : Nonempty s := ⟨⟨A, ha⟩⟩
  rw [← w.alpha_term, w.manyUnits.unique w.alpha v.alpha
    (fun u => tendsto_nhds_unique (w.tendsto_alpha u A)
      (v.tendsto_alpha u ⟨A, ha⟩)), v.alpha_term] at hr
  obtain ⟨B, hB : (w.restrict s p).gain _ _ < _⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨_, B.property, (w.same_gain ..).symm.trans_lt hB⟩

end

/-- Compare trajectories at step n. -/
@[expose] public def drift (w : LatticeData k R L) (X Y : System k R) (A : L) (n : ℕ) :=
  w.δ (w.act (X ^ n) A) (w.act (Y ^ n) A)

public lemma drift_zero : w.drift X Y A 0 = 0 := by simp [drift, δ]

public lemma drift_add (h : w.Tight X A) (i : w.Tight Y A) (m n : ℕ) :
    w.drift X Y A (m+n) ≤ w.drift X Y A m + w.drift X Y A n := by
  unfold drift
  apply (w.triangle _ (w.act ((X ^ n) * (Y ^ m)) A) _).trans
  apply add_le_add
  · rw [add_comm, pow_add, act_mul, act_mul,
      ((h.pow n).act _).preserve ((h.pow n).act _)]
  · rw [pow_add, mul_comm (X ^ n), act_mul, act_mul,
      ((i.pow m).act _).preserve ((i.pow m).act _)]

lemma drift_dist (h : w.Tight X A) (i : w.Tight Y A) (hx : w.Tight X B) (hy : w.Tight Y B)
    (n : ℕ) :
    w.drift X Y A n ≤ w.drift X Y B n + w.δ A B + w.δ B A := by
  have a := w.triangle (w.act (X ^ n) A) (w.act (X ^ n) B) (w.act (Y ^ n) A)
  have b := w.triangle (w.act (X ^ n) B) (w.act (Y ^ n) B) (w.act (Y ^ n) A)
  rw [(h.pow n).preserve (hx.pow n)] at a
  rw [(hy.pow n).preserve (i.pow n)] at b
  unfold drift
  linarith

lemma pair_offset (h : w.Tight X A) :
    w.δ (w.act X A) (w.act Y A) = w.gain (X ⊔ Y) A - w.low X := by
  rw [← h, gain, gain, sup_act, δ]
  abel

variable [Nonempty L]

lemma under_drift (h : w.Tight X A) (n : ℕ) :
    n • w.alpha ((X.term ⊔ Y.term) - X.term) ≤ w.drift X Y A n := by
  rw [drift, pair_offset (h.pow n)]
  refine le_trans ?_ (sub_le_sub (w.low_le _ _) le_rfl)
  rw [← map_nsmul, smul_sub, ← alpha_term, ← alpha_term, System.term_sup, System.term_pow,
    System.term_pow]
  have e : n • (X.term ⊔ Y.term) = n • X.term ⊔ n • Y.term := by
    ext t
    rw [map_nsmul, eval_sup, eval_sup, map_nsmul, map_nsmul]
    rcases le_total (eval t X.term) (eval t Y.term) with e|e
    · rw [sup_of_le_right e, sup_of_le_right (nsmul_le_nsmul_right e n)]
    · rw [sup_of_le_left e, sup_of_le_left (nsmul_le_nsmul_right e n)]
  rw [e, map_sub]

lemma above_drift (h : w.Tight X A) (i : w.Tight Y A) {r}
    (hr : w.alpha ((X.term ⊔ Y.term) - X.term) < r) :
    ∃ C, ∀ n : ℕ, w.drift X Y A n ≤ n • r + C := by
  rw [map_sub, ← System.term_sup, alpha_term, alpha_term, sub_lt_iff_lt_add] at hr
  obtain ⟨B, ⟨h', i'⟩, be⟩ := w.restrict_hit (w.scope X ⊓ w.scope Y)
    (fun _ j u => ⟨Tight.perm j.1 _, Tight.perm j.2 _⟩)
    (A := A) ⟨h, i⟩ hr
  change w.Tight X B at h'
  change w.Tight Y B at i'
  refine ⟨w.δ A B + w.δ B A, fun n => (drift_dist h i h' i' n).trans ?_⟩
  rw [← add_assoc]
  gcongr
  induction n with
  | zero => rw [drift_zero, zero_smul]
  | succ n ih =>
    rw [succ_nsmul]
    apply (drift_add h' i' n 1).trans (add_le_add ih ?_)
    rw [drift, pow_one, pow_one, pair_offset h']
    exact sub_le_iff_le_add.mpr be.le

public theorem tendsto_drift (h : w.Tight X A) (i : w.Tight Y A) :
    Tendsto (fun n => w.drift X Y A n / n) atTop
      (𝓝 (w.alpha ((X.term ⊔ Y.term) - X.term))) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply hb.trans_le
    rw [le_div_iff₀ (by positivity), mul_comm, ← nsmul_eq_mul]
    exact under_drift h n
  · intro b hb
    obtain ⟨r, h₁, h₂⟩ := exists_between hb
    obtain ⟨C, hC⟩ := above_drift h i h₁
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/(b-r))),
      eventually_gt_atTop 0] with n hn hp
    rw [div_lt_iff₀ (by positivity)]
    apply (hC n).trans_lt
    rw [nsmul_eq_mul]
    rw [div_lt_iff₀ (sub_pos.mpr h₂)] at hn
    linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData
