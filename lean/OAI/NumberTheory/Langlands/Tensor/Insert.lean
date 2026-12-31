module

public import OAI.NumberTheory.Langlands.Tensor.Bridge
import OAI.NumberTheory.Langlands.Tensor.BitLink
import OAI.NumberTheory.Langlands.Tensor.Full
import OAI.NumberTheory.Langlands.Tensor.Rect
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Preorder
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Insert a site between two old sites

Construct the bridge by pairing new links with bundles of old links.
-/

noncomputable section

/-! ## Transport two summands through restrictions -/

namespace OAI.NumberTheory.Langlands.Tensor.Test

variable {X K α β : Type} [Field K]
  [Finite X] [Nonempty X] [Finite α] [Finite β] {τ : Tariff K}
  {A : Format X α} {B : Format X β} {t u : α → K} {v : β → K}

omit [Finite X] in
private theorem split_eq (hB : B.IsFull)
    (h : mk A (t+u) = mk B v) :
    ∃ f g, v = f + g ∧
      Restricts τ (mk A t) (mk B f) ∧ Restricts τ (mk A u) (mk B g) := by
  obtain ⟨w,hw,r⟩ := transfer_decomp h hB (fun i : Bool => if i then t else u)
    (by simp [finsum_eq_sum_of_fintype])
  exact ⟨w true,w false,funext fun _ => by rw [← hw]; simp [finsum_eq_sum_of_fintype],
    r true τ,r false τ⟩

theorem Restricts.split_sum (hB : B.IsFull)
    (h : Restricts τ (mk A (t+u)) (mk B v)) :
    ∃ f g, v = f + g ∧
      Restricts τ (mk A t) (mk B f) ∧ Restricts τ (mk A u) (mk B g) := by
  have e := A.encodes_code.mk (t+u)
  have k := B.encodes_code.mk v
  obtain ⟨s,s',eq,r,r'⟩ := split_eq (τ := τ) (Format.isFull_legs _) e
  rw [e, eq, k] at h
  obtain ⟨M,hM,m⟩ := restricts_legs_iff.mp h
  have add : Tensor.legMap M (s+s') = Tensor.legMap M s + Tensor.legMap M s' := by
    let := Fintype.ofFinite (∀ x, A.Key (id x))
    ext
    simp only [Pi.add_apply, Tensor.legMap, mul_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  rw [← m, add] at k
  obtain ⟨f,g,hv,a,b⟩ := split_eq (τ := τ) hB k.symm
  exact ⟨f,g,hv,r.trans ((Restricts.legMap id M hM _).trans a),
    r'.trans ((Restricts.legMap id M hM _).trans b)⟩

theorem Restricts.split_add {x y} (hB : B.IsFull)
    (h : Restricts τ (x+y) (mk B v)) :
    ∃ f g, v = f + g ∧ Restricts τ x (mk B f) ∧ Restricts τ y (mk B g) := by
  induction x using ind with | @h α _ A t =>
  induction y using ind with | @h γ _ C u =>
  have e (t) : mk (A.coprod C) (Sum.elim t 0) = (mk A t : Test X K) := by
    rw [← mk_add, mk_zero, add_zero]
  have e' (u) : mk (A.coprod C) (Sum.elim 0 u) = (mk C u : Test X K) := by
    rw [← mk_add, mk_zero, zero_add]
  have : Sum.elim t u = Sum.elim t (0 : γ → K) + Sum.elim (0 : α → K) u := by ext (_|_) <;> simp
  rw [mk_add, this] at h
  simpa only [e,e'] using h.split_sum hB

end OAI.NumberTheory.Langlands.Tensor.Test

/-! ## Supply and simulation -/

namespace OAI.NumberTheory.Langlands.Tensor.Extension

open Test

variable {X K : Type} [Field K]

section

variable [Finite X] [Nonempty X] {x y : X} {a b : ℝ} {τ : Tariff K}

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
/-- Supplies and their costs. For links of i and j bits joining the new
site to x and y, charge k bits on xy, where k can be the ceiling of
b i + a j. Allow products with old supplies, and allow direct sums. -/
inductive Pair (x y : X) (a b : ℝ) : Test X K → Test (Option X) K → Prop where
  | links (i j k : ℕ) (h : b * i + a * j ≤ k) (u : Test X K) :
      Pair x y a b
        (u * bitLink x y ^ k)
        (relabel some u * bitLink (some x) none ^ i * bitLink none (some y) ^ j)
  | add : Pair x y a b s t → Pair x y a b s' t' → Pair x y a b (s+s') (t+t')

namespace Pair

variable {s s' : Test X K} {t t' : Test (Option X) K}

theorem old (u : Test X K) : Pair x y a b u (relabel some u) := by
  simpa using (links (x := x) (y := y) (a := a) (b := b) 0 0 0 (by simp) u)

theorem mul (h : Pair x y a b s t) (k : Pair x y a b s' t') :
    Pair x y a b (s*s') (t*t') := by
  induction h with
  | add _ _ ih ik => rw [add_mul, add_mul]; exact ih.add ik
  | links i j m hi u =>
    induction k with
    | add _ _ ih ik => rw [mul_add, mul_add]; exact ih.add ik
    | links l r n hl v =>
      have p := links (x := x) (y := y) (a := a) (b := b) (i+l) (j+r) (m+n)
        (by push_cast; linarith) (u*v)
      rw [map_mul, pow_add, pow_add, pow_add] at p
      simpa only [mul_assoc,mul_comm,mul_left_comm] using p

theorem pow (h : Pair x y a b s t) (n : ℕ) :
    Pair x y a b (s^n) (t^n) := by
  induction n with
  | zero => simpa using (old (x := x) (y := y) (a := a) (b := b) (1 : Test X K))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem pow_rel (h : Restricts τ s s') (n : ℕ) : Restricts τ (s^n) (s'^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem shorter {i k : ℕ} (h : i ≤ k) (x y : X) :
    Restricts τ (bitLink x y ^ k) (bitLink x y ^ i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  simpa using (pow_rel (τ := τ) (.from_bitLink x y) j).mul_left (bitLink x y ^ i)

theorem loops (hna : τ.side = 0) (x : X) (i : ℕ) : Restricts τ 1 (bitLink x x ^ i) := by
  simpa using pow_rel (.to_loop hna x) i

theorem min_le {i j k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : b * i + a * j ≤ k) : i ≤ k ∨ j ≤ k := by
  rw [← min_le_iff, ← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ h
  conv_lhs => rw [← one_mul (↑(min i j) : ℝ), ← hab, add_comm, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left ..)) hb)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right ..)) ha)

omit [Finite X] [Nonempty X] in
theorem back (v : X) (w : Test X K) :
    relabel (fun z => z.getD v) (relabel some w) = w := by
  rw [relabel_relabel]
  exact relabel_id _

/-- Simulate any restriction producing an old target. On a single links
supply, fold the new site onto x or y to leave the shorter of the two
bundles; thus affordable. For a direct sum, treat summands separately. -/
theorem simulate (hna : τ.side = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (p : Pair x y a b s t)
    (w : Test X K) (h : Restricts τ t (relabel some w)) :
    Restricts τ s w := by
  induction p generalizing w with
  | links i j k hk u =>
    have fold (v : X) :
        Restricts τ (u * bitLink x v ^ i * bitLink v y ^ j) w := by
      simpa only [map_mul,map_pow,back,relabel_bitLink, Option.getD_none,
        Option.getD_some] using h.relabel (fun z => z.getD v)
    rcases min_le ha hb hab hk with hl|hr
    · refine Restricts.trans ?_ (fold y)
      simpa using ((shorter hl x y).mul_left u).mul (loops hna y j)
    · refine Restricts.trans ?_ (fold x)
      simpa using ((loops hna x i).mul_left u).mul (shorter hr x y)
  | add _ _ ih ik =>
    induction w using ind_legs with | h v =>
    rw [relabel_mk] at h
    obtain ⟨f,g,rfl,hf,hg⟩ := h.split_add (by rw [Format.map_legs]; exact Format.isFull_legs _)
    exact ((ih (mk (.legs id) f) (by rw [relabel_mk]; exact hf)).add hna
      (ik (mk (.legs id) g) (by rw [relabel_mk]; exact hg))).trans (.fold_add hna _ f g)

end Pair

variable {p : Price X K} {R : Comparisons K}

theorem bridge (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ)
    (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Bridge p R τ (relabel some).toMonoidHom (Pair x y a b) where
  old := Pair.old
  add := Pair.add
  mul := Pair.mul
  sound st r := hpr.le (hR.sim some (Option.some_injective _) r
    fun n => Pair.simulate hR.nonarch ha hb hab (st.pow n))
  scalar c := by
    refine ⟨mk .triv (fun _ : Unit => c),_,Pair.old _,?_,(hp.scalar c).le⟩
    rw [relabel_mk, Subsingleton.elim (Format.map _ _) Format.triv]
    exact hR.refl _

-- All integer offers imply a rate bound.
theorem rate {b d e : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : ∀ i k : ℕ, b * i ≤ k →
      i * e * Real.log 2 ≤ k * d * Real.log 2) : e ≤ b * d := by
  by_contra! ht
  obtain ⟨i,hi⟩ := exists_nat_gt (d / (e - b*d))
  let k := ⌈b * i⌉₊
  have hk : (k : ℝ) ≤ b * i + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he : i * e ≤ (b * i + 1) * d :=
    (le_of_mul_le_mul_right (h i k (Nat.le_ceil _)) (Real.log_pos (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hk hd)
  linarith only [he, (div_lt_iff₀ (by linarith : 0 < e-b*d)).mp hi]

public theorem insert_site [GaugeAPI] [UpgradeAPI]
    (hp : p.Law τ) (hpr : p.Respects R) (hR : R.Extends τ)
    (x y : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ∃ q : Price (Option X) K, q.Law τ ∧ q.Respects R ∧ q.along some = p ∧
      q.gap τ (some x) none = b * q.gap τ (some x) (some y) ∧
      q.gap τ none (some y) = a * q.gap τ (some x) (some y) := by
  obtain ⟨q,hq,r,old,cheap⟩ :=
    (bridge hp hpr hR x y ha hb hab).extend hp.toWeakLaw hR.toLegal
  change ∀ u, q (relabel some u) = p u at old
  refine ⟨q,hq,r,funext (fun u => (q.along_test _ _).trans (old u)), ?_⟩
  have h (i j k : ℕ) (hk : b*i + a*j ≤ k) :
      q (bitLink (some x) none ^ i * bitLink none (some y) ^ j) ≤
      q (bitLink (some x) (some y) ^ k) := by
    rw [← relabel_bitLink, ← map_pow, old]
    simpa using cheap _ _ (.links i j k hk 1)
  have left : q.gap τ (some x) none ≤ b * q.gap τ (some x) (some y) := by
    refine rate hb (hq.gap_nonneg ..) (fun i k hk => ?_)
    specialize h i 0 k (by simpa)
    rw [pow_zero, mul_one, hq.bitLink_pow hR.nonarch,
      hq.bitLink_pow hR.nonarch, WithBot.coe_le_coe] at h
    exact h
  have right : q.gap τ none (some y) ≤ a * q.gap τ (some x) (some y) := by
    refine rate ha (hq.gap_nonneg ..) (fun i k hk => ?_)
    specialize h 0 i k (by simpa)
    rw [pow_zero, one_mul, hq.bitLink_pow hR.nonarch,
      hq.bitLink_pow hR.nonarch, WithBot.coe_le_coe] at h
    exact h
  have tri := hq.gap_triangle (some x) none (some y)
  have sum := congrArg (· * q.gap τ (some x) (some y)) hab
  constructor <;> linarith only [left,right,tri,sum]

end

end OAI.NumberTheory.Langlands.Tensor.Extension
