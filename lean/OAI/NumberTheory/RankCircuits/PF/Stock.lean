module

public import OAI.NumberTheory.RankCircuits.PF.Query

/-! Finite-support stocks. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

abbrev Stock (E : Type*) := E →₀ ℝ

variable {E F : Type*}

/-- A unit of this good. -/
def lot (e : E) : Stock E := Finsupp.single e 1

def bill (p : E → ℝ) : Stock E →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ p

def ship (f : E → F) : Stock E →ₗ[ℝ] Stock F :=
  Finsupp.linearCombination ℝ (fun e => lot (f e))


lemma lot_nn (e : E) : 0 ≤ lot e := Finsupp.single_nonneg.mpr zero_le_one

@[simp] lemma bill_lot (p : E → ℝ) (e) : bill p (lot e) = p e := by
  simp [bill,lot]

@[simp] lemma ship_lot (f : E → F) (e) : ship f (lot e) = lot (f e) := by
  rw [ship, lot, Finsupp.linearCombination_single, one_smul]

lemma lot_apply [DecidableEq E] (e i : E) : lot e i = if e = i then 1 else 0 :=
  Finsupp.single_apply

def On (s : Finset E) (x : Stock E) : Prop := ∀ e ∉ s, x e = 0

variable {s : Finset E} {x y : Stock E}

lemma on_support (x : Stock E) : On x.support x := by simp [On]

lemma On.mono {t : Finset E} (h : On s x) (le : s ⊆ t) : On t x :=
  fun e he => h e (fun i => he (le i))

lemma On.add (h : On s x) (k : On s y) : On s (x+y) :=
  fun e he => by simp [h e he,k e he]

lemma On.sub (h : On s x) (k : On s y) : On s (x-y) :=
  fun e he => by simp [h e he,k e he]

lemma On.smul (h : On s x) (b : ℝ) : On s (b • x) :=
  fun e he => by simp [h e he]

lemma On.expand (h : On s x) : x = ∑ e ∈ s, x e • lot e := by
  classical
  ext e
  by_cases he : e ∈ s
  · simp [lot_apply,he]
  · simp [lot_apply,he,h e he]


lemma On.cost (h : On s x) (p : E → ℝ) :
    bill p x = ∑ e ∈ s, x e * p e := by
  conv_lhs => rw [h.expand]
  simp

lemma bill_nn (hx : 0 ≤ x) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) :
    0 ≤ bill p x := by
  rw [(on_support x).cost]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hp i))

lemma ship_nn (f : E → F) (hx : 0 ≤ x) : 0 ≤ ship f x := by
  rw [(on_support x).expand, map_sum]
  refine Finset.sum_nonneg (fun e _ => ?_)
  rw [map_smul, ship_lot]
  exact smul_nonneg (hx e) (lot_nn _)

lemma bill_ship (p : F → ℝ) (f : E → F) (x : Stock E) :
    bill p (ship f x) = bill (p ∘ f) x := by
  rw [(on_support x).expand]
  simp

open Filter Topology

lemma eventually_on (x : Stock E) : ∀ᶠ s in atTop, On s x :=
  (eventually_ge_atTop x.support).mono (fun _ => (on_support x).mono)

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

structure Offers (f : A → Stock E) : Prop where
  cont : ∀ e, Continuous fun a => f a e
  fin : ∀ᶠ s in atTop, ∀ a, On s (f a)

namespace Offers

variable {f g : A → Stock E}


lemma comp (h : Offers f) {g : B → A} (hg : Continuous g) : Offers (fun b => f (g b)) :=
  ⟨fun e => (h.cont e).comp hg, h.fin.mono (fun _ h _ => h _)⟩

lemma const (x : Stock E) : Offers (fun _ : A => x) :=
  ⟨fun _ => continuous_const, (eventually_on x).mono (fun _ h _ => h)⟩

lemma smul (h : Offers f) {c : A → ℝ} (hc : Continuous c) :
    Offers (fun a => c a • f a) :=
  ⟨fun e => hc.smul (h.cont e), h.fin.mono (fun _ h _ => (h _).smul _)⟩

lemma add (h : Offers f) (k : Offers g) : Offers (fun a => f a + g a) :=
  ⟨fun e => (h.cont e).add (k.cont e),
    (h.fin.and k.fin).mono (fun _ hk _ => (hk.1 _).add (hk.2 _))⟩

lemma sum {ι : Type*} {f : ι → A → Stock E} {t : Finset ι}
    (h : ∀ i ∈ t, Offers (f i)) : Offers (fun a => ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const _)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma via (h : Offers f) (l : Stock E →ₗ[ℝ] Stock F) :
    Offers (fun a => l (f a)) := by
  obtain ⟨s,hs⟩ := h.fin.exists

  rw [funext (fun a => (hs a).expand)]
  simp only [map_sum, map_smul]
  exact sum (fun e _ => (const _).smul (h.cont e))

lemma pay (h : Offers f) {p : A → E → ℝ} (hp : ∀ e, Continuous (fun a => p a e)) :
    Continuous (fun a => bill (p a) (f a)) := by
  obtain ⟨s,hs⟩ := h.fin.exists
  rw [funext (fun a => (hs a).cost (p a))]
  exact continuous_finsetSum _ (fun e _ => (h.cont e).mul (hp e))

end Offers
end OAI.NumberTheory.RankCircuits.PF
