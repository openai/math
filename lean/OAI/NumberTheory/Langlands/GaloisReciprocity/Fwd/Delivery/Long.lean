module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Long windows

A pair of complementary families sliding (inclusions in the travelling direction)
across consecutive windows slide with equality for the appropriate pull and push.
If one family follows a generic cut asymptotically as duration grows long and
has translation covariance, it is therefore **exactly** the specialization.

Both complements are needed for the slide argument: for a single family even
knowledge that lengths add doesn't directly force equality, since the two inequalities
go in opposite directions.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

/-- At most sublinear in duration. -/
def Slow (d : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ {a b}, a < b → d a b ≤ (b-a) * ε + C

lemma Slow.nonpos {d : ℝ → ℝ → ℝ} (h : Slow d)
    (add : ∀ {a b c}, a < b → b < c → d a b + d b c ≤ d a c)
    (move : ∀ {a b c e}, a < b → e-c = b-a → d a b = d c e)
    {a b} (hab : a < b) : d a b ≤ 0 := by
  have l := sub_pos.mpr hab
  have iter (n : ℕ) : ((n:ℝ) + 1) * d a b ≤ d a (b + n*(b-a)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let x := b + n*(b-a)
      let y := b + (n.succ:ℝ)*(b-a)
      have ax : a < x := lt_add_of_lt_of_nonneg hab (by positivity)
      have e : y-x = b-a := by unfold x y; push_cast; ring
      have i := add ax (show x < y by linarith)
      rw [← move hab e] at i
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add ih le_rfl).trans (by simpa only [y,Nat.cast_succ] using i)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨C,hC⟩ := h _ (div_pos (half_pos he) l)
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε/2))
  have k := (iter n).trans (hC (lt_add_of_lt_of_nonneg hab (by positivity)))
  rw [show b + n*(b-a) - a = ((n:ℝ)+1)*(b-a) by ring,
    mul_assoc, mul_div_cancel₀ _ l.ne'] at k
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith [(div_lt_iff₀ (half_pos he)).mp hn]

variable {R : Arith} {v : R.Place} (s : Arith.Specialization v) {A : R.Bundle} {a b c d : ℝ}

/-- One local cut per window. -/
abbrev Windows (v : R.Place) (A : R.Bundle) :=
  ∀ a b : ℝ, Sb (v.reduce a b A.obj)

def localize (x : A.Cut) : Windows v A := fun a b => s.sp a b A x

structure Rectified (x : Windows v A) : Prop where
  left {a b c : ℝ} : a < b → b < c → (v.slide a b a c A.obj).pull (x a c) = x a b
  right {a b c : ℝ} : a < b → b < c → (v.slide a c b c A.obj).push (x a c) = x b c

def Slides (x : Windows v A) : Prop :=
  ∀ {a b c d}, a < b → c < d → a ≤ c → b ≤ d →
    (v.slide a b c d A.obj).push (x a b) ≤ x c d

/-- For each window translation a rank- and specialization-preserving
lattice hom carrying `x` into itself. -/
def Mobile (x : Windows v A) : Prop :=
  ∀ {a b c d}, a < b → d-c = b-a →
    ∃ m : Sb (v.reduce a b A.obj) → Sb (v.reduce c d A.obj),
      (∀ X, rk (m X) = rk X) ∧ (∀ X Y, m (X ⊓ Y) = m X ⊓ m Y) ∧
      (∀ X Y, m (X ⊔ Y) = m X ⊔ m Y) ∧
      (∀ X, m (s.sp a b A X) = s.sp c d A X) ∧
      m (x a b) ≤ x c d

lemma rectified_spec [s.Good] (X : A.Cut) : Rectified (localize s X) where
  left h k := s.slide_prefix_pull_sp h.le k.le A X
  right h k := s.slide_suffix_push_sp h.le k.le A X

variable {s} {x y z : Windows v A}

private lemma squeeze {D : Type} [Lattice D] [OrderBot D] [IsModularLattice D]
    {x y z : D} (hx : x ≤ z) (hd : Disjoint z y) (hz : z ≤ x ⊔ y) : z = x := by
  have := sup_inf_assoc_of_le y hx
  rwa [inf_eq_right.mpr hz, hd.symm.eq_bot, sup_bot_eq] at this

theorem Slides.rectified (hx : Slides x) (hy : Slides y) (hz : Rectified z)
    (hc : ∀ {a b}, a < b → Disjoint (x a b) (y a b) ∧ x a b ⊔ y a b = z a b) :
    Rectified x where
  left {a b c} h k := by
    have l := h.trans k
    apply squeeze (y := y a b) (Mor.push_le_iff.mp (hx h l le_rfl k.le))
    · refine Disjoint.mono_right (Mor.push_le_iff.mp (hy h l le_rfl k.le)) ?_
      rw [disjoint_iff, ← Mor.pull_inf, (hc l).1.eq_bot, Mor.pull_bot,
        (v.slide_prefix_monic h.le k.le _).ker]
    · rw [(hc h).2, ← hz.left h k, ← (hc l).2]
      exact Mor.pull_mono _ le_sup_left

  right {a b c} h k := by
    have l := h.trans k
    symm
    apply squeeze (hx l k h.le le_rfl) ((hc k).1.mono_right (hy l k h.le le_rfl))
    rw [← Mor.push_sup, (hc l).2, hz.right h k, ← (hc k).2]
    exact le_sup_left

lemma rk_slide (h : a < b) (k : b < c) (X : Sb (v.reduce a c A.obj)) :
    rk ((v.slide a b a c A.obj).pull X) + rk ((v.slide a c b c A.obj).push X) = rk X := by
  simp only [Arith.rk_sb, R.deg_pull, R.deg_push]
  rw [(v.slide_prefix_monic h.le k.le _).ker, R.deg_bot,
    (v.slide_exact h.le k.le _).range]
  ring

lemma Rectified.add (hx : Rectified x) (h : a < b) (k : b < c) :
    rk (x a b) + rk (x b c) = rk (x a c) := by
  rw [← hx.left h k, ← hx.right h k, rk_slide h k]

lemma Rectified.meet (hx : Rectified x) (hy : Rectified y) (h : a < b) (k : b < c) :
    rk (x a c ⊓ y a c) ≤ rk (x a b ⊓ y a b) + rk (x b c ⊓ y b c) := by
  rw [← rk_slide h k, Mor.pull_inf, hx.left h k, hy.left h k,
    ← hx.right h k, ← hy.right h k]
  gcongr
  exact rk_strictMono.monotone (le_inf (Mor.push_mono _ inf_le_left)
    (Mor.push_mono _ inf_le_right))

lemma Rectified.dist (hx : Rectified x) (hy : Rectified y) (h : a < b) (k : b < c) :
    rdist (x a b) (y a b) + rdist (x b c) (y b c) ≤ rdist (x a c) (y a c) := by
  simp only [rdist_eq]
  linarith [hx.meet hy h k, hx.add h k, hy.add h k, rk_sup_add_rk_inf (x a b) (y a b),
    rk_sup_add_rk_inf (x b c) (y b c), rk_sup_add_rk_inf (x a c) (y a c)]

lemma Mobile.dist (hm : Mobile s x) (X : A.Cut) (hab : a < b) (e : d-c = b-a) :
    rdist (x a b) (s.sp a b A X) = rdist (x c d) (s.sp c d A X) := by
  obtain ⟨m,hr,hi,hs,hp,hx⟩ := hm hab e
  obtain ⟨n,hr',_,_,_,hx'⟩ := hm (by linarith) e.symm
  have eq : m (x a b) = x c d := by
    by_contra k
    have h := rk_strictMono (lt_of_le_of_ne hx k)
    rw [hr, ← hr' (x c d)] at h
    exact h.not_ge (rk_strictMono.monotone hx')
  rw [← hp, ← eq, rdist_eq, rdist_eq, ← hs, ← hi, hr, hr]

theorem Rectified.exact_spec [s.Good] {X : A.Cut} (hx : Rectified x) (hm : Mobile s x)
    (hs : Slow fun a b => rdist (x a b) (s.sp a b A X)) (hab : a < b) :
    s.sp a b A X = x a b :=
  (rdist_eq_zero.mp (le_antisymm
    (hs.nonpos (hx.dist (rectified_spec s X)) (hm.dist X) hab) (rdist_nonneg ..))).symm

lemma Bill.slow {P : PrimePlaces R} {L : ℝ} {t : ETape P L} {U : Set Nat.Primes}
    {g : Dry t} {l : Wet t} {w : ℝ} {B : Box L} {p}
    (hg : Bill t U g l) (h : t.Valid) (hb : B.mass < w) (hp : p ∈ U) :
    Slow (fun a b => rdist (l w B p a b) (P.sp p a b (t.T w) (g w B))) := by
  intro ε he
  obtain ⟨C,_,hC⟩ := hg.discrepancy h _ (div_pos he B.mass_pos)
  exact ⟨_, fun hab => by simpa only [div_mul_cancel₀ _ B.mass_pos.ne'] using hC hb hp hab⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
