module

public import OAI.NumberTheory.RankCircuits.PF.Stock

/-!
# Positive real rates

A sequence of goods realizes a rate stock if expressible as products of
powers, each with the assigned exponent growth (limits along a common
ultrafilter). Two realizations of the same stock coincide after multiplying
each by a zero-rate stock.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

variable {V S : Type} {P : Market V S} {E F : Type*} [CommMonoid E] [CommMonoid F]

/-- A monoid product at given rates. -/
inductive Rate (P : Market V S) : (ℕ → E) → Stock E → Prop
| one : Rate P (fun _ => 1) 0
| pow {k : ℕ → ℕ} {r : ℝ} (h : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r))
    (e : E) : Rate P (fun n => e ^ k n) (r • lot e)
| mul {a b x y} (ha : Rate P a x) (hb : Rate P b y) :
    Rate P (fun n => a n * b n) (x + y)

namespace Rate

variable {a b : ℕ → E} {x y : Stock E}

lemma prod {ι : Type*} {a : ι → ℕ → E} {x : ι → Stock E} {s : Finset ι}
    (h : ∀ i ∈ s, Rate P (a i) (x i)) :
    Rate P (fun n => ∏ i ∈ s, a i n) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))


lemma map (h : Rate P a x) (f : E →* F) :
    Rate P (fun n => f (a n)) (ship f x) := by
  induction h with
  | one => simp only [map_one, map_zero]; exact one
  | pow h e =>
    simp only [map_pow, map_smul, ship_lot]
    exact pow h _
  | mul _ _ ia ib => simpa only [map_mul,map_add] using ia.mul ib

lemma cost (h : Rate P a x) (p : E → ℝ)
    (hp : ∀ a b, p (a*b) = p a + p b) :
    Tendsto (fun n => P.ρ n * p (a n)) P.ultra (𝓝 (bill p x)) := by
  have h0 := hp 1 1
  rw [mul_one] at h0
  have h1 : p 1 = 0 := by cash
  have hk a (k : ℕ) : p (a^k) = k * p a := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ,hp]; cash
  induction h with
  | one => simp [h1]
  | pow h e => simpa [hk,← mul_assoc] using h.mul_const (p e)
  | mul _ _ ia ib => simpa only [hp,mul_add,map_add] using ia.add ib

lemma nonneg (h : Rate P a x) : 0 ≤ x := by
  induction h with
  | one => rfl
  | pow h e =>
    exact smul_nonneg (ge_of_tendsto' h (fun n => by cash [P.ρpos n])) (lot_nn _)
  | mul _ _ ia ib => exact add_nonneg ia ib


lemma normal (h : Rate P a x) :
    ∀ᶠ s : Finset E in atTop, ∃ k : E → ℕ → ℕ,
      (∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e))) ∧
      ∀ n, a n = ∏ e ∈ s, e ^ k e n := by
  classical
  induction h with
  | one =>
    exact Eventually.of_forall (fun _ => ⟨fun _ _ => 0, by simp⟩)
  | @pow k r h e =>
    filter_upwards [eventually_finset_mem_atTop e] with s hs
    refine ⟨fun i n => if e = i then k n else 0, fun i => ?_, fun n => ?_⟩
    · by_cases he : e = i
      · simpa [lot_apply,he] using h
      · simp [lot_apply,he]
    · simp [hs]
  | mul _ _ ia ib =>
    filter_upwards [ia,ib] with s h g
    obtain ⟨k,hk,ek⟩ := h
    obtain ⟨l,hl,el⟩ := g
    refine ⟨fun e n => k e n + l e n, fun e => ?_, fun n => ?_⟩
    · simpa [mul_add] using (hk e).add (hl e)
    · simp [ek,el,pow_add,Finset.prod_mul_distrib]

lemma equalize (h : Rate P a x) (g : Rate P b x) :
    ∃ c d, Rate P c 0 ∧ Rate P d 0 ∧ ∀ n, a n * c n = b n * d n := by
  obtain ⟨s, ⟨k,hk,ek⟩, l,hl,el⟩ := (h.normal.and g.normal).exists

  have aux {k l : E → ℕ → ℕ}
      (hk : ∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e)))
      (hl : ∀ e, Tendsto (fun n => P.ρ n * l e n) P.ultra (𝓝 (x e))) :
      Rate P (fun n => ∏ e ∈ s, e ^ (l e n - k e n)) 0 := by
    have hdiff e :
        Tendsto (fun n => P.ρ n * (l e n - k e n : ℕ)) P.ultra (𝓝 0) := by
      have lim := ((hl e).sub (hk e)).max (tendsto_const_nhds (x := 0))
      rw [sub_self,max_self] at lim
      refine lim.congr (fun n => ?_)
      cash [P.ρpos n]
    simpa using prod (s := s) (fun e _ => pow (hdiff e) e)
  refine ⟨_,_,aux hk hl,aux hl hk, fun n => ?_⟩
  simp only [ek,el,← Finset.prod_mul_distrib,← pow_add,show ∀ i j : ℕ, i + (j - i) = max i j from by omega]
  simp [max_comm]

end Rate

lemma Market.exists_rate (P : Market V S) {r : ℝ} (hr : 0 ≤ r) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by
  refine ⟨fun n => ⌊r / P.ρ n⌋₊, ?_⟩
  have h := tendsto_const_nhds.sub (a := r) P.ρsmall
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => by cash [P.ρpos n]) (fun n => by cash [P.ρpos n])


lemma Market.realize (P : Market V S) {x : Stock E} (hx : 0 ≤ x) :
    ∃ a, Rate P a x := by
  choose k hk using fun e => P.exists_rate (hx e)
  rw [(on_support x).expand]
  exact ⟨_, Rate.prod (fun e _ => Rate.pow (hk e) e)⟩

end OAI.NumberTheory.RankCircuits.PF
