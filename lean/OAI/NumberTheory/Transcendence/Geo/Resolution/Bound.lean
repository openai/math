module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Problem

/-!
# Bounded problems

Assign weights to border labels, zero on the frozen ones.
A problem with bound r has a factorization with this border
monomial, the residual ideal having order at most r on the
cosupport.

Suitably controlled moves update this factorization, with the
residual ideal transforming at any marking subject to compatibility.
We will use this calculation both when lowering the bound and
later when stripping off monomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

def weight (w : ℕ → ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, w i

/-- Weight condition on frozen labels. -/
def NullWeights (w : ℕ → ℕ) (F : Finset ℕ) : Prop := ∀ i ∈ F, w i = 0

def reweight (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) (m a : ℕ) : ℕ → ℕ :=
  Function.update w n (weight w S + a - m)

def Border.mon (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  ∏ i ∈ B.labels, B.wall i ^ w i

lemma weight_union (w : ℕ → ℕ) (hd : Disjoint S T) :
    weight w (S ∪ T) = weight w S + weight w T :=
  Finset.sum_union hd

lemma weight_mono (w : ℕ → ℕ) (h : S ⊆ T) : weight w S ≤ weight w T :=
  Finset.sum_le_sum_of_subset h

lemma weight_zero_iff : weight w F = 0 ↔ NullWeights w F := Finset.sum_eq_zero_iff

lemma weight_ite (w : ℕ → ℕ) (hs : S ⊆ T) :
    weight w S = ∑ i ∈ T, if i ∈ S then w i else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]; rfl

lemma exists_pos_of_weight (hw : 0 < weight w S) : ∃ i ∈ S, 0 < w i := by
  by_contra! h
  exact hw.ne' (weight_zero_iff.mpr fun i hi => Nat.eq_zero_of_le_zero (h i hi))

section

variable {n m a : ℕ}

lemma reweight_old (hi : i ≠ n) : reweight w n S m a i = w i :=
  Function.update_of_ne hi ..

lemma reweight_new : reweight w n S m a n = weight w S + a - m :=
  Function.update_self ..

lemma weight_reweight (h : n ∉ T) : weight (reweight w n S m a) T = weight w T :=
  Finset.sum_congr rfl fun i hi => reweight_old (by rintro rfl; exact h hi)

lemma NullWeights.reweight_old (h : NullWeights w F) (hn : n ∉ F) :
    NullWeights (reweight w n S m a) F :=
  weight_zero_iff.mp ((weight_reweight hn).trans (weight_zero_iff.mpr h))

end

lemma Border.fresh (B : Border P) : B.n ∉ B.labels := by rw [B.mem_labels]; exact lt_irrefl _

lemma Border.mon_top (h : NullWeights w B.active) : B.mon w = ⊤ := by
  rw [Border.mon, ← Ideal.one_eq_top]
  apply Finset.prod_eq_one
  intro i _
  by_cases e : B.wall i = ⊤
  · rw [e, ← Ideal.one_eq_top, one_pow]
  rw [h i (B.mem_active.mpr e), pow_zero]

lemma Border.mon_zero (B : Border P) : B.mon 0 = ⊤ := Border.mon_top (fun _ _ => rfl)

lemma Border.Bare.mon_top (h : B.Bare) : B.mon w = ⊤ :=
  Border.mon_top (fun i hi => (B.mem_active.mp hi (h i)).elim)

lemma Border.mon_le_wall (hi : i ∈ B.labels) (hw : 0 < w i) : B.mon w ≤ B.wall i :=
  Ideal.prod_le_inf.trans ((Finset.inf_le hi).trans (Ideal.pow_le_self hw.ne'))

variable {H : Ideal P.A}

lemma Flag.grade_prod (h : Flag H C) (ne : C ≠ ⊤) {ι : Type}
    (t : Finset ι) (d : ι → ℕ) (I : ι → Ideal P.A) (g : ∀ i ∈ t, Grade H C (d i) (I i)) :
    Grade H C (∑ i ∈ t, d i) (∏ i ∈ t, I i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact grade_top h.le ne
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (g i (by simp)).mul h (ih fun j hj => g j (Finset.mem_insert_of_mem hj))

lemma Fits.cuts_mon (h : Fits B F H c) (hw : NullWeights w F) : Cuts H (B.mon w) := by
  apply Cuts.prod
  intro i _
  by_cases hi : i ∈ F
  · rw [hw i hi, pow_zero]; exact Cuts.one
  exact (h.meets.cuts hi).pow _

lemma Fits.grade_mon (h : Fits B F H c) (hw : NullWeights w F)
    (hc : B.Center S C) (le : H ≤ C) (ne : C ≠ ⊤) :
    Grade H C (weight w S) (B.mon w) := by
  have flag : Flag H C := ⟨h.neat, hc.neat, le⟩
  rw [weight_ite w hc.labels]
  apply flag.grade_prod ne
  intro i _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    by_cases hf : i ∈ F
    · rw [hw i hf, pow_zero, Ideal.one_eq_top]
      exact grade_top le ne
    simpa only [mul_one] using (h.meets.grade hf le ne (hc.wall_le hi)).pow flag (w i)
  · have g := (grade_zero_iff le).mpr ((hc.wall_le_iff ne).not.mpr hi)
    rw [ite_eq_right hi]
    simpa only [mul_zero] using g.pow flag (w i)

lemma Cross.map_mon (x : Cross B B' s S) (w : ℕ → ℕ) :
    (B.mon w).map s.φ = s.E ^ weight w S * ∏ i ∈ B.labels, B'.wall i ^ w i := by
  change (Ideal.mapHom s.φ) (B.mon w) = _
  rw [Border.mon, map_prod, weight_ite w x.center.labels, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  change ((B.wall i ^ w i).map s.φ) = _
  rw [Ideal.map_pow]
  by_cases h : i ∈ S
  · rw [ite_eq_left h, x.strict h, s.map_eq (x.center.wall_le h), mul_pow]
  · rw [ite_eq_right h, pow_zero, one_mul, x.map (B.mem_labels.mp hi).ne h]

lemma Cross.labels_eq (x : Cross B B' s S) : B'.labels = insert B.n B.labels := by
  rw [Border.labels, x.next, Finset.range_add_one]
  rfl

lemma Cross.reweighted (x : Cross B B' s S) {a m : ℕ}
    (hle : s.C ≠ ⊤ → m ≤ weight w S + a) :
    (B.mon w).map s.φ * s.E ^ a =
      s.E ^ m * B'.mon (reweight w B.n S m a) := by
  rw [x.map_mon, Border.mon, x.labels_eq, Finset.prod_insert B.fresh,
    x.new, reweight_new, mul_right_comm, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => by
    rw [reweight_old (B.mem_labels.mp hi).ne])
  by_cases e : s.C = ⊤
  · rw [s.E_passive e, ← Ideal.one_eq_top, one_pow, one_pow]
  rw [Nat.add_sub_of_le (hle e)]

namespace Problem

def residual (p : Problem P m) (B : Border P) (w : ℕ → ℕ) : Ideal P.A :=
  p.I.quotBy (B.mon w)

structure Bound (p : Problem P m) (B : Border P) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop where
  fit : Fits B F p.H c
  null : NullWeights w F
  divides : p.I ≤ p.H ⊔ B.mon w
  low : p.Hit → ¬ p.residual B w ≤ fil p.H P.m (r+1)

lemma le_residual : p.I ≤ p.residual B w := Ideal.le_quotBy

lemma residual_eq (h : B.mon w = ⊤) : p.residual B w = p.I := by
  rw [residual, h, Ideal.quotBy_top]

variable {r : ℕ}

lemma bound_zero (h : Fits B F p.H c)
    (low : p.Hit → ¬ p.I ≤ fil p.H P.m (r+1)) :
    p.Bound B F c 0 r :=
  ⟨h, fun _ _ => rfl, by rw [B.mon_zero, sup_top_eq]; exact le_top,
    by rw [residual_eq B.mon_zero]; exact low⟩

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma neat : Neat p.H := h.fit.neat

lemma factor : Same p.H p.I (B.mon w * p.residual B w) := by
  have := (h.fit.cuts_mon h.null).factor h.divides
  rw [sup_eq_right.mpr p.le] at this
  exact this

lemma mono {r' : ℕ} (le : r ≤ r') : p.Bound B F c w r' :=
  { h with low := fun a g => h.low a (g.trans (fil_anti (Nat.succ_le_succ le))) }

lemma low_of_accept (a : p.Accept C) (ne : C ≠ ⊤) :
    ¬ p.residual B w ≤ fil p.H C (r+1) :=
  fun g => h.low (a.hit ne) (g.trans (fil_mono le_rfl (le_m ne)))

lemma order_iff (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ p.residual B w ≤ fil p.H C (n - weight w S) := by
  by_cases ne : C = ⊤
  · simp only [ne, fil_top_right, le_top]
  exact h.factor.fil_iff.trans
    ((h.fit.grade_mon h.null hc le ne).mul_le_iff ⟨h.neat,hc.neat,le⟩)

lemma residual_order (hc : B.Center S C) (le : p.H ≤ C) (n : ℕ) :
    p.residual B w ≤ fil p.H C n ↔ p.I ≤ fil p.H C (weight w S + n) := by
  rw [h.order_iff hc le, Nat.add_sub_cancel_left]

lemma weight_add (a : p.Accept C) (hc : B.Center S C) (ne : C ≠ ⊤) :
    (m:ℕ) ≤ weight w S + r := by
  by_contra! lt
  exact h.low_of_accept a ne ((h.residual_order hc a.le _).mpr
    (a.order.trans (fil_anti lt)))

variable {a : ℕ}

lemma null_turn : NullWeights (reweight w B.n S m a) F :=
  h.null.reweight_old (fun hn => B.fresh (h.fit.labels hn))

lemma factor_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).I = (p.turn s).H ⊔
      B'.mon (reweight w B.n S m a) * s.ctrl p.H a (p.residual B w) := by
  refine Move.Carries.ctrl_eq ?_ h.neat ha.le
  unfold Move.Carries
  refine ((h.factor.map s.φ).mono s.map_le_strict).trans ?_
  rw [Ideal.map_mul, ← mul_assoc, ← x.reweighted hle, mul_assoc]
  exact (s.carries_ctrl hj).same.mul_left _

lemma residual_turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a) :
    (p.turn s).residual B' (reweight w B.n S m a) =
      s.ctrl p.H a (p.residual B w) := by
  have fit := fit_turn h.fit x ha
  rw [residual, h.factor_turn x ha hj hle, (fit.cuts_mon h.null_turn).quot_mul]
  exact sup_eq_right.mpr s.le_ctrl

lemma turn_of_order (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C a)
    (hle : s.C ≠ ⊤ → (m:ℕ) ≤ weight w S + a)
    (ord : s.strict p.H ≠ ⊤ →
      s.ctrl p.H a (p.residual B w) ≤ fil (s.strict p.H) Q.m (r+1) →
        p.residual B w ≤ fil p.H P.m (r+1)) :
    (p.turn s).Bound B' F c (reweight w B.n S m a) r where
  fit := fit_turn h.fit x ha
  null := h.null_turn
  divides := by
    rw [h.factor_turn x ha hj hle]
    exact sup_le_sup le_rfl Ideal.mul_le_left
  low hit := by
    rw [h.residual_turn x ha hj hle]
    exact mt (ord hit.proper) (h.low (hit_of_turn h.neat ha hit))

lemma turn (x : Cross B B' s S) (ha : p.Accept s.C)
    (hj : p.residual B w ≤ fil p.H s.C r) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r :=
  h.turn_of_order x ha hj (h.weight_add ha x.center)
    (fun ne => s.order_le h.neat ha.le hj ne le_rfl)

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
