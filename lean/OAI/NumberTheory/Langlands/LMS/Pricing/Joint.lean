module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Kernel
public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.LMS.Binary
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Synchronization: balancing the relation

Given seed pairs as in `SyncAPI`, extend to an LMS-compatible relation
preserving the agreement of pairings against tests.

Price on the binary product. Charge the discrepancy in pairing against
a centered test. The seeds are free, and the balanced-sum formula
for the price then allows direct sums while still paying zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {S T P : LMS C} {A B : Row C}

def cov (x m : S A) : ℝ := pairing x m - rk x * rk m

def CovAdd (S : LMS C) : Prop :=
  ∀ {A B} (x : S A) (y : S B) {m n}, S.Split m → S.Split n →
    cov (S.mul x y) (S.mul m n) = cov x m + cov y n

private theorem cov_act (e : A.Iso B) (x m : S A) :
    cov (S.act e x) (S.act e m) = cov x m := by
  simp only [cov, pairing, ← S.act_zero e, S.dist_act, S.rk_act]

theorem scalar_plus (x m : S A) (t : ℝ) :
    pairing x (shift m t) = pairing x m + t * rk x := by
  unfold pairing
  rw [BTMetric.dist_shift_left_sq, BTMetric.dist_shift_right_sq, S.rk_zero]
  ring

private theorem cov_eq (x m : S A) : cov x m = pairing x (shift m (-rk m)) := by
  rw [cov, scalar_plus]
  ring

namespace Joint

def Match (S T : LMS C) : Prop :=
  ∀ {A} (m : Test A), rk (m.eval S) = rk (m.eval T)

variable (b : Binary S T P)

theorem pair_exists (z : P A) : ∃ w : S A × T A, b.pair w.1 w.2 = z := by
  obtain ⟨x, y, rfl⟩ := b.onto z
  exact ⟨(x, y), rfl⟩

def unpair (z : P A) := (pair_exists b z).choose

private theorem unpair_pair (x : S A) (y : T A) :
    unpair b (b.pair x y) = (x, y) := by
  have h : b.pair (unpair b (b.pair x y)).1 (unpair b (b.pair x y)).2 = b.pair x y :=
    (pair_exists b _).choose_spec
  exact Prod.ext ((b.eq_iff ..).mp h).1 ((b.eq_iff ..).mp h).2

def gapFee (z m : P A) : ℝ :=
  cov (unpair b z).1 (unpair b m).1 - cov (unpair b z).2 (unpair b m).2

theorem fee_pair (x a : S A) (y c : T A) :
    gapFee b (b.pair x y) (b.pair a c) = cov x a - cov y c := by
  rw [gapFee, unpair_pair, unpair_pair]

theorem test_pair (m : Test A) :
    m.eval P = b.pair (m.eval S) (m.eval T) := by
  induction m with
  | zero => exact b.zero _
  | shift m t ih => simp only [Test.eval, ih, b.shift_pair]
  | sum h m n i j => simp only [Test.eval, i, j, b.sum_pair]
  | act e m i => simp only [Test.eval, i, b.act_pair]

private theorem price_form (a : S A) (c : T A) (z : P A) :
    gapFee b z (b.pair a c) =
      2 * (pairing z (b.pair (shift a (-rk a)) 0) -
          pairing z (b.pair 0 (shift c (-rk c)))) := by
  obtain ⟨x, y, rfl⟩ := b.onto z
  rw [fee_pair, b.pairing_pair, b.pairing_pair, cov_eq, cov_eq]
  simp only [pairing, dist_self]
  ring

private theorem lip (r : Match S T) (z w : P A) {m} (hm : P.Split m) :
    gapFee b z m - gapFee b w m ≤ 2 * dist z w * spread m := by
  obtain ⟨m, rfl⟩ := hm.exists_test
  rw [test_pair b]
  set a := m.eval S
  set c := m.eval T
  have rc : rk a = rk c := r m
  let u := b.pair (shift a (-rk a)) 0
  let v := b.pair 0 (shift c (-rk c))
  have d : spread (b.pair a c) = dist u v := by
    unfold spread u v
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [b.rk_pair, rc, add_self_div_two, b.shift_pair, b.dist_zero_sq, b.dist_sq,
      dist_comm 0]
  rw [price_form, price_form, d]
  change 2 * (pairing z u - pairing z v) - 2 * (pairing w u - pairing w v) ≤ _
  unfold pairing
  linarith only [CAT0.quadrilateral z w u v]

def kernel (r : Match S T) (cs : CovAdd S) (ct : CovAdd T) : Kernel P where
  fee := gapFee b
  L := 2
  lip := by exact lip b r
  zero z := by
    obtain ⟨x, y, rfl⟩ := b.onto z
    rw [b.zero, fee_pair]
    simp [cov, pairing]
  act e z m _ := by
    obtain ⟨x, y, rfl⟩ := b.onto z
    obtain ⟨a, c, rfl⟩ := b.onto m
    rw [b.act_pair, b.act_pair, fee_pair, fee_pair, cov_act, cov_act]
  mul z w m n hm hn := by
    obtain ⟨m, rfl⟩ := hm.exists_test
    obtain ⟨n, rfl⟩ := hn.exists_test
    obtain ⟨x, y, rfl⟩ := b.onto z
    obtain ⟨a, c, rfl⟩ := b.onto w
    rw [test_pair b, test_pair b, b.mul_pair, b.mul_pair, fee_pair, fee_pair, fee_pair,
      cs _ _ (m.split S) (n.split S), ct _ _ (m.split T) (n.split T)]
    ring

end Joint

theorem Det.act {x : S A} (h : Det x) (e : A.Iso B) : Det (S.act e x) := by
  rw [Det, rk_act, ← S.act_shift, Centered, ← S.act_mul, ← S.act_zero (e.mul e),
    S.dist_act, ← S.act_zero e, S.dist_act]
  exact h

theorem Det.move {x : S A} (h : Det x) (t : ℝ) : Det (shift x t) := by
  rw [Det, rk_shift, S.mass, one_mul, shift_shift, show t + -(rk x + t) = -rk x by ring]
  exact h

private theorem det_pair (b : Binary S T P) {x : S A} {y : T A}
    (hx : Det x) (hy : Det y) (hr : rk x = rk y) :
    Det (b.pair x y) := by
  unfold Det Centered at *
  rw [hr] at hx
  rw [b.rk_pair, hr, add_self_div_two, b.shift_pair, b.mul_pair,
    b.dist_zero_sq, b.dist_zero_sq, hx, hy]
  ring

def Kernel.range (k : Kernel S) : Range S Unit where
  k _ := k
  nonempty := inferInstance
  directed := by
    have h : k ≤ k := by intro A x m hm; exact le_rfl
    exact fun _ _ => ⟨(), h, h⟩

namespace Joint

variable (b : Binary S T P) {p : ∀ {A}, S A → T A → Prop}

theorem rank (h : Synchronized S T p) {x : S A} {y : T A} (hx : p x y) :
    rk x = rk y := by
  have := h.eq hx ((Test.zero A).shift 1)
  simp only [Test.eval, scalar_plus] at this
  simpa [pairing] using this

private theorem gap_discrepancy (r : Match S T) (m : Test A)
    {x : S A} {y : T A} (hr : rk x = rk y) :
    gapFee b (b.pair x y) (m.eval P) = pairing x (m.eval S) - pairing y (m.eval T) := by
  rw [test_pair b, fee_pair, cov, cov, r m, hr, sub_sub_sub_cancel_right]

section One

variable [Geometry P]

private def free {k : Kernel P} (M : k.range.Model) : S.Rel T where
  has x y := rk x = rk y ∧ Det (b.pair x y) ∧ M.price (b.pair x y) = 0
  zero A := by
    rw [← b.zero, S.rk_zero, T.rk_zero]
    exact ⟨rfl, Geometry.split (.zero _), M.price_split (.zero _)⟩
  act h e := by
    rw [← b.act_pair, S.rk_act, T.rk_act, M.price_act]
    exact ⟨h.1, h.2.1.act e, h.2.2⟩
  shift h t := by
    rw [← b.shift_pair, rk_shift, rk_shift, S.mass, T.mass, h.1, M.price_shift]
    exact ⟨rfl, h.2.1.move t, h.2.2⟩
  sum hx hy h := by
    rw [← b.sum_pair]
    refine ⟨?_, Geometry.sum hx.2.1 hy.2.1 h, ?_⟩
    · apply mul_left_cancel₀ h.sum.dim_ne_zero
      rw [S.rk_sum, T.rk_sum, hx.1, hy.1]
    · rw [M.price_sum h hx.2.1 hy.2.1, hx.2.2, hy.2.2, mul_zero, mul_zero, add_zero]
  mul hx hy := by
    rw [← b.mul_pair, S.rk_mul, T.rk_mul, hx.1, hy.1,
      M.price_mul, hx.2.2, hy.2.2, add_zero]
    exact ⟨rfl, Geometry.mul hx.2.1 hy.2.1, rfl⟩

include b in
theorem one_side (cs : CovAdd S) (ct : CovAdd T) (h : Synchronized S T p) :
    ∃ F : S.Rel T, (∀ {A} {x : S A} {y}, p x y → F.has x y) ∧
      ∀ {A} {x : S A} {y}, F.has x y →
        ∀ m : Test A, pairing x (m.eval S) ≤ pairing y (m.eval T) := by
  have r : Match S T := fun m => rank h (h.test m)
  let k := kernel b r cs ct
  let cap {A} (z : P A) (c : ℝ) := ∃ x y, p x y ∧ z = b.pair x y ∧ c = 0
  refine Exists.elim (k.range.exists_model cap ?_ ?_ ?_) (fun M hm => ?_)
  · intro A m hm
    obtain ⟨m, rfl⟩ := hm.exists_test
    exact ⟨_, _, h.test m, test_pair b m, rfl⟩
  · rintro _ _ _ _ _ _ ⟨_, _, hx, rfl, rfl⟩ ⟨_, _, hy, rfl, rfl⟩
    exact ⟨_, _, h.tensor hx hy, b.mul_pair .., add_zero _⟩
  · rintro _ _ _ ⟨x, y, hx, rfl, rfl⟩ _ m hm
    obtain ⟨m, rfl⟩ := hm.exists_test
    change gapFee b (b.pair x y) (m.eval P) ≤ 0
    rw [gap_discrepancy b r m (rank h hx), h.eq hx m, sub_self]
  · refine ⟨free b M, ?_, ?_⟩
    · intro A x y hx
      have le : M.price (b.pair x y) ≤ 0 := by
        rw [← EReal.coe_zero]
        exact hm _ _ ⟨x, y, hx, rfl, rfl⟩
      have hr := rank h hx
      exact ⟨hr, det_pair b (h.fst hx) (h.snd hx) hr, le.antisymm (M.nonneg _)⟩
    · rintro A x y ⟨hr, _, hz⟩ m
      have le : ↑(gapFee b (b.pair x y) (m.eval P)) ≤ M.price (b.pair x y) :=
        M.fee_le () _ (m.split P)
      rwa [gap_discrepancy b r m hr, hz, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        sub_nonpos] at le

end One

def both (f : S.Rel T) (g : T.Rel S) : S.Rel T where
  has x y := f.has x y ∧ g.has y x
  zero _ := ⟨f.zero _, g.zero _⟩
  act h e := ⟨f.act h.1 e, g.act h.2 e⟩
  shift h t := ⟨f.shift h.1 t, g.shift h.2 t⟩
  sum hx hy k := ⟨f.sum hx.1 hy.1 k, g.sum hx.2 hy.2 k⟩
  mul hx hy := ⟨f.mul hx.1 hy.1, g.mul hx.2 hy.2⟩

def Complete (F : S.Rel T) : Prop :=
  ∀ {A} {x : S A} {y}, F.has x y → ∀ m : Test A, pairing x (m.eval S) = pairing y (m.eval T)

theorem extends_complete [HaveBinary.{u}] (geom : ∀ P : LMS C, Geometry P)
    (cs : CovAdd S) (ct : CovAdd T) (h : Synchronized S T p) :
    ∃ F : S.Rel T, Complete F ∧ ∀ {A} {x : S A} {y}, p x y → F.has x y := by
  obtain ⟨P, ⟨b⟩⟩ := exists_binary S T
  obtain ⟨P', ⟨b'⟩⟩ := exists_binary T S
  let := geom P
  let := geom P'
  have h' : Synchronized T S (fun y x => p x y) :=
    ⟨h.test, fun hx hy => h.tensor hx hy, fun hx => h.snd hx,
      fun hx => h.fst hx, fun hx m => (h.eq hx m).symm⟩
  obtain ⟨f, hf, le⟩ := one_side b cs ct h
  obtain ⟨g, hg, ge⟩ := one_side b' ct cs h'
  exact ⟨both f g, fun hx m => (le hx.1 m).antisymm (ge hx.2 m),
    fun hx => ⟨hf hx, hg hx⟩⟩

end Joint
end OAI.NumberTheory.Langlands.LMS.Pricing
