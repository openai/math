module

public import OAI.NumberTheory.RankCircuits.Sharp.LP
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Integral

def value (s : ℝ) (p : Pair) := p.x + s*(p.d + 1)
def B (A : Set Pair) (s : ℝ) := sInf (value s '' A)

structure Okay (A : Set Pair) : Prop where
  pos : ∀ p ∈ A, 0 ≤ p.x ∧ -1 ≤ p.d
  ne : A.Nonempty

variable {A : Set Pair} {s x d : ℝ}

lemma Okay.lower (h : Okay A) (hs : 0 ≤ s) : 0 ∈ lowerBounds (value s '' A) := by
  rintro _ ⟨p,hp,rfl⟩
  exact add_nonneg (h.pos p hp).1 (mul_nonneg hs (by linarith [(h.pos p hp).2]))

lemma Okay.nonneg (h : Okay A) (hs : 0 ≤ s) : 0 ≤ B A s :=
  le_csInf (h.ne.image _) (fun _ ha => h.lower hs ha)

lemma Okay.use (h : Okay A) (hs : 0 ≤ s) {p : Pair} (hp : p ∈ A) :
    B A s ≤ value s p :=
  csInf_le ⟨0, h.lower hs⟩ ⟨p,hp,rfl⟩

lemma Okay.le (h : Okay A) (hs : 0 ≤ s)
    (hp : ∃ p ∈ A, p.x ≤ x ∧ p.d ≤ d) :
    B A s ≤ x + s*(d + 1) := by
  obtain ⟨p,hp,hpx,hpd⟩ := hp
  refine (h.use hs hp).trans ?_
  unfold value
  gcongr

lemma Okay.inf (h : Okay A) (hb : ∀ p ∈ A, x ≤ value s p) : x ≤ B A s :=
  le_csInf (h.ne.image _) (by rintro _ ⟨p,hp,rfl⟩; exact hb p hp)

lemma Okay.mono (h : Okay A) (hs : 0 ≤ s) {t : ℝ} (ht : s ≤ t) :
    B A s ≤ B A t := by
  apply h.inf
  intro p hp
  exact (h.use hs hp).trans <| by
    have hd : 0 ≤ p.d + 1 := by linarith [(h.pos p hp).2]
    unfold value
    gcongr

lemma okay_of (ha : (∀ p ∈ A, 0 ≤ p.x ∧ -1 ≤ p.d) ∧
    ∃ p ∈ A, p.x ≤ x ∧ p.d ≤ d) : Okay A := by
  obtain ⟨h,p,hp,_⟩ := ha
  exact ⟨h,p,hp⟩

variable {z K : ℝ}

/-- Error potential. -/
def w (K z s : ℝ) := 3*K*s*(log (8/(z*s)) + 4)

/-- Modified high infimum. -/
def margin (K z : ℝ) (A : Set Pair) (s : ℝ) :=
  (1-z)*(B A s - w K z s)

lemma w_step (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 < s) (hk : 1 ≤ K) :
    z*s + 3*s*(K*log (8/(z*s))) ≤ w K z (2*s) - w K z s := by
  unfold w
  rw [show 8/(z*(2*s)) = 8/(z*s)/2 by ring, log_div (by positivity : 8/(z*s) ≠ 0) (by norm_num)]
  have hzK : z ≤ 6*K := by linarith
  linear_combination s*hzK + 6*K*s*(log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))

lemma w_nonneg (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 1 ≤ K) :
    0 ≤ w K z s := by
  have h := log_nonneg ((one_le_div (by positivity : 0 < z*s)).mpr (by nlinarith : z*s ≤ 8))
  unfold w
  positivity

lemma w_small (hz : 0 < z) (hz1 : z ≤ 1) (hk : 1 ≤ K) :
    w K z (z^2) ≤ 30*K*z := by
  unfold w
  rw [show 8/(z*z^2) = (2/z)^3 by ring, log_pow]
  push_cast
  have hlog : 3*log (2/z) + 4 ≤ 10/z := by
    have hind : (1:ℝ) ≤ 4/z := (one_le_div hz).mpr (by linarith)
    rw [show 10/z = 3*(2/z)+4/z by ring]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2/z)]
  calc
    _ ≤ 3*K*z^2*(10/z) := by gcongr
    _ = _ := by field_simp; ring

variable {T : Set Pair}

/-- Exchange inequality before taking infima. -/
lemma exchange_point {h l h' l' : Pair} {k t : ℝ}
    (hz : 0 < z) (hz1 : z < 1) (hs : 0 < s) (hk : 0 ≤ k)
    (e : Exchange k (z*s) h l h' l' t) :
    value (2*s) h' + value ((1-z)*s) l' ≤
      value s h + value ((2-z)*s) l + (z*s + 3*s*k) := by
  unfold value
  linear_combination e.cost + s*e.copy + s*e.shiftH + (1-z)*s*e.shiftL + z*s*hk

/-- Scalarized exchange inequality on infima. -/
lemma exchange (a : Okay A) (b : Okay T)
    (hz : 0 < z) (hz1 : z < 1) (hs : 0 < s) (hs1 : s ≤ 1) (hk : 1 ≤ K)
    (e : ∀ h ∈ A, ∀ l ∈ T,
      ∃ h' ∈ A, ∃ l' ∈ T, ∃ t, Exchange (K*log (8/(z*s))) (z*s) h l h' l' t) :
    margin K z A (2*s) - margin K z A s ≤ B T ((1-z)*(2*s)) - B T ((1-z)*s) := by
  have hlog : 0 ≤ K*log (8/(z*s)) := mul_nonneg (by positivity)
    (log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith)))
  rw [le_sub_iff_add_le]
  apply b.inf
  intro l hl
  have main : B A (2*s) + B T ((1-z)*s) ≤
      B A s + value ((2-z)*s) l + (w K z (2*s) - w K z s) := by
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply a.inf
    intro h hh
    rw [sub_le_iff_le_add, sub_le_iff_le_add]
    obtain ⟨h',hh',l',hl',_,e'⟩ := e h hh l hl
    refine (add_le_add (a.use (by positivity) hh') (b.use (by positivity) hl')).trans
      ((exchange_point hz hz1 hs hlog e').trans (add_le_add le_rfl (w_step hz hz1.le hs hk)))
  have extra := b.use (by positivity : 0 ≤ (1-z)*s) hl
  unfold value at main extra ⊢
  unfold margin
  linear_combination (1-z)*main + z*extra
