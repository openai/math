module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
# Concatenation and propagation of loss

Scalar argument for concentrating all loss of a radix at its own
station even in a small width step. `A`, `C` are window losses for
own radix at each of two stations. `B` is loss at the first when
using the second radix. All bounded by the cost (for B and C, jointly),
with A and C attaining the bound asymptotically.

Measuring loss on concatenated windows along commuting squares yields
a monotonicity formula. Hence A attains the bound (in supremum)
already for each step.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Lens

open Filter

public structure Gauge (x k : ℝ) (D : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  low {u v} (h : x ≤ u) (g : u ≤ v) (a b) : 0 ≤ D u v a b
  high {u v} (h : x ≤ u) (g : u ≤ v) (a b) : D u v a b ≤ (v-u) * k
  triangle {u v w} (h : x ≤ u) (g : u ≤ v) (f : v ≤ w) (a b) :
    D u w a b ≤ D v w a b + D u v a b
  grow {u v} (h : x ≤ u) (g : u ≤ v) {a b c : ℝ} (i : a ≤ b) (j : b ≤ c) :
    D u v b c ≤ D u v a c

@[expose] public def Rich (x k : ℝ) (D : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ r < k, ∀ᶠ w in atTop, ∃ d, ∀ a b, d ≤ b - a → (w-x) * r ≤ D x w a b

public structure Squares (x k : ℝ) (A B C : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  fst : Gauge x k A
  thru : Gauge x k B
  snd : Gauge x k C
  rich₁ : Rich x k A
  rich₂ : Rich x k C
  both {u v} (h : x ≤ u) (g : u ≤ v) (a b c d) :
    B u v a b + C u v c d ≤ (v-u) * k
  square {u v w} (h : x ≤ u) (g : u ≤ v) (f : v ≤ w) (e : v-u = w-v)
      {a b c : ℝ} (i : a ≤ b) (j : b ≤ c) :
    A v w a b + B u v b c ≤ B v w a c + A u v a c

variable {x k u v w : ℝ} {A B C D : ℝ → ℝ → ℝ → ℝ → ℝ}

private def caps (d : ℝ → ℝ → ℝ) : Set ℝ :=
  {r | ∃ z, ∀ a b, a ≤ b → b ≤ z → d a b ≤ r}

private noncomputable def bar (D : ℝ → ℝ → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  sInf (caps (D u v))

namespace Gauge

variable (d : Gauge x k D)
include d

private theorem le_bar (h : x ≤ u) (g : u ≤ v) {r : ℝ}
    (l : ∀ z, ∃ a b, a ≤ b ∧ b ≤ z ∧ r ≤ D u v a b) :
    r ≤ bar D u v := by
  refine le_csInf ⟨_, 0, fun a b _ _ => d.high h g a b⟩ ?_
  rintro s ⟨z,k⟩
  obtain ⟨a,b,i,j,p⟩ := l z
  exact p.trans (k a b i j)

private theorem bar_le (h : x ≤ u) (g : u ≤ v) {r : ℝ} (l : r ∈ caps (D u v)) :
    bar D u v ≤ r := by
  refine csInf_le ⟨0, ?_⟩ l
  rintro s ⟨z,k⟩
  exact (d.low h g z z).trans (k z z le_rfl le_rfl)

private theorem cap (h : x ≤ u) (g : u ≤ v) {ε : ℝ} (he : 0 < ε) :
    ∃ z, ∀ a b, a ≤ b → b ≤ z → D u v a b ≤ bar D u v + ε := by
  by_contra! bad
  exact (lt_add_of_pos_right _ he).not_ge (d.le_bar h g (fun z => by
    obtain ⟨a,b,i,j,k⟩ := bad z
    exact ⟨a,b,i,j,k.le⟩))

private theorem near (h : x ≤ u) (g : u ≤ v) {ε : ℝ} (he : 0 < ε) (z : ℝ) :
    ∃ a b, a ≤ b ∧ b ≤ z ∧ bar D u v - ε ≤ D u v a b := by
  by_contra! bad
  exact (sub_lt_self _ he).not_ge (d.bar_le h g ⟨z, fun a b i j => (bad a b i j).le⟩)

private theorem bar_nonneg (h : x ≤ u) (g : u ≤ v) : 0 ≤ bar D u v :=
  d.le_bar h g (fun z => ⟨z,z,le_rfl,le_rfl,d.low h g z z⟩)

private theorem bar_diag : bar D x x = 0 :=
  le_antisymm
    (d.bar_le le_rfl le_rfl ⟨0, fun a b _ _ => by simpa using d.high le_rfl le_rfl a b⟩)
    (d.bar_nonneg le_rfl le_rfl)

private theorem bar_triangle (h : x ≤ u) (g : u ≤ v) (f : v ≤ w) :
    bar D u w ≤ bar D v w + bar D u v := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨z,q⟩ := d.cap (h.trans g) f (half_pos he)
  obtain ⟨t,p⟩ := d.cap h g (half_pos he)
  refine d.bar_le h (g.trans f) ⟨min z t, fun a b i j => ?_⟩
  linear_combination d.triangle h g f a b +
    q a b i (le_min_iff.mp j).1 + p a b i (le_min_iff.mp j).2

private theorem bar_eventually (r : Rich x k D) {y} (hy : y < k) :
    ∀ᶠ w in atTop, (w-x)*y ≤ bar D x w := by
  filter_upwards [r y hy, eventually_ge_atTop x] with w a g
  obtain ⟨t,p⟩ := a
  exact d.le_bar le_rfl g (fun z =>
    ⟨min z (z-t), z, min_le_left .., le_rfl, p _ _ (by
      linarith [min_le_right z (z-t)])⟩)

end Gauge

namespace Squares
variable (s : Squares x k A B C)
include s

private theorem budget (h : x ≤ u) (g : u ≤ v) :
    bar B u v + bar C u v ≤ (v-u) * k := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a,b,_,_,p⟩ := s.thru.near h g (half_pos he) 0
  obtain ⟨c,d,_,_,q⟩ := s.snd.near h g (half_pos he) 0
  linear_combination s.both h g a b c d + p + q

private theorem step (h : x ≤ u) (g : u ≤ v) (f : v ≤ w) (e : v-u = w-v) :
    bar A v w - bar B v w ≤ bar A u v - bar B u v := by
  apply le_of_forall_pos_le_add
  intro ε he
  have pos : 0 < ε/4 := by linarith
  obtain ⟨z,q⟩ := s.thru.cap (h.trans g) f pos
  obtain ⟨t,p⟩ := s.fst.cap h g pos
  obtain ⟨b',c,j,k,r⟩ := s.thru.near h g pos (min z t)
  obtain ⟨a,b,i,l,r'⟩ := s.fst.near (h.trans g) f pos b'
  have m := i.trans (l.trans j)
  linear_combination s.square h g f e i (l.trans j) + s.thru.grow h g l j +
    r + r' + q a c m (le_min_iff.mp k).1 + p a c m (le_min_iff.mp k).2

private theorem iterate (z : ℕ → ℝ) (hx : z 0 = x) (hz : ∀ i, x ≤ z i)
    (h : ℝ) (hn : 0 ≤ h) (hh : ∀ i, z (i+1) - z i = h) (n : ℕ) :
    bar A x (z n) + bar C x (z n) ≤ n * (bar A x (z 1) + h*k) := by
  have step i : z i ≤ z (i+1) := sub_nonneg.mp ((hh i).symm ▸ hn)
  have key (i : ℕ) :
      bar A (z i) (z (i+1)) - bar B (z i) (z (i+1)) ≤ bar A x (z 1) := by
    induction i with
    | zero => rw [← hx]; exact sub_le_self _ (s.thru.bar_nonneg (hz _) (step _))
    | succ i ih =>
      exact (s.step (hz i) (step i) (step _) ((hh i).trans (hh _).symm)).trans ih
  induction n with
  | zero => simp [hx, s.fst.bar_diag, s.snd.bar_diag]
  | succ n ih =>
    have both := s.budget (hz n) (step n)
    rw [hh n] at both
    rw [Nat.cast_succ]
    linear_combination ih + both + key n +
      s.fst.bar_triangle le_rfl (hz n) (step n) +
      s.snd.bar_triangle le_rfl (hz n) (step n)

private theorem attained (h : x ≤ w) : (w-x) * k ≤ bar A x w := by
  rcases h.eq_or_lt with h|h
  · rw [← h, s.fst.bar_diag, sub_self, zero_mul]
  let d := w-x
  have hd : 0 < d := sub_pos.mpr h
  let z (i : ℕ) := x + i*d
  have tz : Tendsto z atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  have hx : z 0 = x := by simp [z]
  have hw : z 1 = w := by simp [z,d]
  have hz i : x ≤ z i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hh i : z (i+1)-z i = d := by dsimp [z]; rw [Nat.cast_add,Nat.cast_one]; ring
  by_contra! bad
  obtain ⟨r,l,j⟩ := exists_between (show (bar A x w + d*k) / (2*d) < k from
    (div_lt_iff₀ (by linarith)).mpr (by linear_combination bad))
  obtain ⟨n, hn, p, q⟩ := ((eventually_gt_atTop 0).and
    ((tz.eventually (s.fst.bar_eventually s.rich₁ j)).and
      (tz.eventually (s.snd.bar_eventually s.rich₂ j)))).exists
  have m := s.iterate z hx hz d hd.le hh n
  rw [hw] at m
  have e : z n - x = n*d := by simp [z]
  rw [e] at p q
  have lt := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by linarith)).mp l)
    (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  apply lt.not_ge
  linear_combination p + q + m

/-- Any proposed upper bound on window loss must cover the full cost. -/
public theorem sharp (h : x ≤ w) {r} (bound : ∀ a b, A x w a b ≤ r) :
    (w-x)*k ≤ r :=
  (s.attained h).trans (s.fst.bar_le le_rfl h ⟨0, fun _ _ _ _ => bound ..⟩)

end Squares
end OAI.NumberTheory.Langlands.GaloisReciprocity.Lens
