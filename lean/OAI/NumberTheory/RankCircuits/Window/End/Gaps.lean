module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Average
public import OAI.NumberTheory.RankCircuits.Window.Echo.Pair
public import OAI.NumberTheory.RankCircuits.Window.Growth

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

/-- Obtain layouts with positive-polarity echoes; another layout with nearby
negative-polarity gap if given both tests. -/
private lemma pick_gaps (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A B : ℝ → Prop}
    (ha : ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - -1| < δ →
        A (2 * k * logp p))
    (hb : ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - - -1| < δ →
        B (2 * k * logp p))
    {G : ℝ → Prop} (hg : ∀ᶠ g in atTop, G g) {ε : ℝ} (he : 0 < ε) :
    ∃ g g', G g ∧ G g' ∧ |g-g'| ≤ ε ∧ A g ∧ B g' := by
  obtain ⟨T,δ,hδ,ha⟩ := ha
  obtain ⟨T',δ',hδ',hb⟩ := hb
  obtain ⟨U,hU⟩ := eventually_atTop.mp hg
  obtain ⟨p,hp,q,hq,m,n,hm,hn,hpl,hql,hg,hc,hc'⟩ :=
    Echo.exists_pair hS ht (max U (max T T')) (show 0 < min ε (min δ δ') by positivity)
  rw [max_lt_iff, max_lt_iff] at hpl hql
  rw [lt_min_iff, lt_min_iff] at hg hc hc'
  have aux {p} (hp : U < logp p) {m : ℕ} (hm : 0 < m) : G (2 * m * logp p) := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact hU _ (hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith only [this])))
  exact ⟨_, _, aux hpl.1 hm, aux hql.1 hn, hg.1.le,
    ha p hp hpl.2.1 m hm hc.2.1,
    hb q hq hql.2.2 n hn (by rw [neg_neg]; exact hc'.2.2)⟩

variable {χ : Color} {spin : Bool} {P : Palette} {X U D c : ℝ} {G : ℝ → Prop}

lemma CellBound.gaps (h : CellBound S θ χ spin P X U D c 1)
    (h' : CellBound S θ χ spin P X U D c (-1))
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hg : ∀ᶠ g in atTop, G g) {ε : ℝ} (he : 0 < ε) :
    ∃ g g', G g ∧ G g' ∧ |g-g'| ≤ ε ∧
      LayoutBound S θ χ spin P X U D c 1 g ∧
      LayoutBound S θ χ spin P X U D c (-1) g' :=
  pick_gaps hS ht h h' hg he

lemma CellBound.gap (h : CellBound S θ χ spin P X U D c 1)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hg : ∀ᶠ g in atTop, G g) :
    ∃ g, G g ∧ LayoutBound S θ χ spin P X U D c 1 g := by
  obtain ⟨g,g',hg,-,-,hb,-⟩ := pick_gaps (B := fun _ => True)
    (A := LayoutBound S θ χ spin P X U D c 1) hS ht h
    ⟨0, 1, zero_lt_one, by simp⟩ hg zero_lt_one
  exact ⟨g,hg,hb⟩

lemma growth_of_poly {f : ℝ → ℝ} (h : polyBound f) : PowGrowth f := by
  obtain ⟨C,n,_,hb⟩ := h
  have hg : PowGrowth (fun x => C * (1+x)^n) := by fun_prop
  exact hg.mono ((eventually_ge_atTop 0).mono
    (fun x hx => (hb x hx).trans (le_abs_self _)))

lemma PowGrowth.gap {f : ℝ → ℝ} (hf : PowGrowth f) (X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g in atTop, ∀ y, g-X ≤ y → y ≤ g+X → |exp (-g/2) * f y| ≤ ε := by
  obtain ⟨n,h⟩ := hf
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  have hp : PowGrowth (fun g => (g+X)^n) := by fun_prop
  filter_upwards [eventually_ge_atTop (T+X),
    (hp.decay_linear (by norm_num : (0:ℝ) < 1/2)).eventually (ge_mem_nhds he)]
    with g hg hdec y hlo hhi
  obtain ⟨hb,hy⟩ := hT y (by linarith)
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm, show -g/2 = -(1/2)*g by ring]
  exact (mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_left₀ hy hhi n))
    (exp_pos _).le).trans hdec

lemma jitter_le (X : ℝ) : jitter X ≤ exp (-(100*X)) := by
  rw [jitter, exp_neg]
  gcongr
  exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

lemma jitWeight_le {X : ℝ} (hx : 0 ≤ X) : jitWeight X ≤ exp (-X) := calc
  _ ≤ jitter X ^ 2 := div_le_self (by positivity) (by norm_num)
  _ ≤ exp (-(100*X)) ^ 2 := pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
  _ ≤ _ := by rw [sq, ← exp_add]; gcongr; linarith

end OAI.NumberTheory.RankCircuits.Window
