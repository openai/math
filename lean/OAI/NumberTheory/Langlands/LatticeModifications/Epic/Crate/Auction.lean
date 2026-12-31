module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.DepthCuts
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Buying plates by greedy auction

Enforce increasingly many tiers literally by intersecting pose bills. If
stuck on one tier at one positive tolerance, repeatedly charge the missed
poses: within bounded sparse budget this would exceed the sparse price.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {B : ∀ i, (g i).N} {p : Crate U g S B}

namespace Crate
namespace Sparse

private lemma greedy {α : Type*} [Lattice α] [OrderTop α] [Ranked α]
    {β : Type*} (b : β → α) (s : Set β)
    (mass : ℝ) (hm : 0 < mass) (ε : ℝ) (he : 0 < ε)
    (B : ℝ) (hB : 0 ≤ B) (cap : ℝ) (hc : B / ε + mass ≤ cap)
    (bound : ∀ t : Finset β, (∀ x ∈ t, x ∈ s) →
       t.card * mass ≤ cap → gap ⊤ (t.inf b) ≤ B) :
    ∃ t : Finset β, gap ⊤ (t.inf b) ≤ B ∧ ∀ x ∈ s, gap (t.inf b) (b x) ≤ ε * mass := by
  classical
  by_contra! h
  have go (n : ℕ) : ∃ t : Finset β, (∀ x ∈ t, x ∈ s) ∧ t.card ≤ n ∧
      n * (ε * mass) ≤ gap ⊤ (t.inf b) ∧ gap ⊤ (t.inf b) ≤ B := by
    induction n with
    | zero => exact ⟨∅, by simp [hB]⟩
    | succ n ih =>
      obtain ⟨t,ht,hc',hgap,hcost⟩ := ih
      obtain ⟨x,hx,kr⟩ := h t hcost
      have hp : ∀ y ∈ insert x t, y ∈ s := by
        simp only [Finset.forall_mem_insert]
        exact ⟨hx,ht⟩
      have hn : (insert x t).card ≤ n + 1 :=
        (Finset.card_insert_le ..).trans (by omega)
      refine ⟨insert x t, hp, hn, ?_, bound _ hp ?_⟩
      · rw [Finset.inf_insert, inf_comm, Nat.cast_succ, add_mul, one_mul]
        simp only [gap, top_inf_eq] at hgap kr ⊢
        linarith
      · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hm.le)
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        refine le_trans (add_le_add ?_ le_rfl) hc
        apply (le_div_iff₀ he).mpr
        linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (B / (ε * mass))
  obtain ⟨_,_,_,hl,hu⟩ := go n
  exact (not_lt_of_ge (hl.trans hu)) ((div_lt_iff₀ (mul_pos he hm)).mp hn)

variable {a : S → ℝ} {x : ℝ}

lemma Bound.raw (b : Bound p a x) (n : ℕ) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ l : Finset (p.stall i).Pose,
      ((∀ z ∈ l, z ∈ (p.stall i).tier n) ∧
       (l.card : ℝ) * (p.stall i).mass ≤ c * (p.stall i).unit) →
      gap ⊤ (l.inf ((p.stall i).bill a)) ≤ (x + ε) * p.cash i := by
  apply U.eventually_forall.mpr
  intro l
  by_cases h : ∀ᶠ i in U.f, ((∀ z ∈ l i, z ∈ (p.stall i).tier n) ∧
    ((l i).card : ℝ) * (p.stall i).mass ≤ c * (p.stall i).unit)
  · filter_upwards [b l ⟨n,c,h⟩ ε he] with i hi hx
    exact (div_le_iff₀ (p.cash_pos i)).mp hi
  · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    exact fun hf => False.elim (hi hf)

/-- Greedily enforcing a single tolerance and tier. -/
private theorem stage (b : Bound p a x)
    (hm : ∃ C, ∀ᶠ i in U.f, (p.stall i).mass ≤ C * (p.stall i).unit)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∃ t : Finset (p.stall i).Pose,
      gap ⊤ (t.inf ((p.stall i).bill a)) ≤ (x+ε)*p.cash i ∧
      ∀ z ∈ (p.stall i).tier n,
        gap (t.inf ((p.stall i).bill a)) ((p.stall i).bill a z)
        ≤ ε * ((p.stall i).width * (p.stall i).mass) := by
  obtain ⟨C,hC⟩ := hm
  let c := (x+ε)/ε + C
  filter_upwards [hC, b.raw n c he] with i hi h
  apply greedy _ _ _ (mul_pos (p.stall i).width_pos (p.stall i).mass_pos) _ he _
    (mul_pos (add_pos_of_nonneg_of_pos (bound_nonneg b) he) (p.cash_pos i)).le
    (c * (p.stall i).cash)
  · unfold cash Stall.cash
    apply le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hi (p.stall i).width_pos.le))
    apply le_of_eq
    dsimp [c]
    ring
  · intro t ht hc
    refine h t ⟨ht, le_of_mul_le_mul_left ?_ (p.stall i).width_pos⟩
    simpa only [Stall.cash, mul_left_comm ((p.stall i).width)] using hc

/-- A sparse upper bound can always be realized by a literal paying plate,
built as finite intersections of bills at each speed. The final lists need
not themselves be sparse. -/
lemma Bound.obtain_pays [U.CI] (b : Bound p a x)
    (hm : ∃ C, ∀ᶠ i in U.f, (p.stall i).mass ≤ C * (p.stall i).unit)
    (ho : ∀ i, Monotone (p.stall i).tier) :
    ∃ l, p.Pays a (meet p l a) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U.f, p.cost (meet p l a) i ≤ x + ε := by
  have hp (n : ℕ) : 0 < 1 / ((n:ℝ)+1) := one_div_pos.mpr (by positivity)
  obtain ⟨d,hd,h⟩ := U.diagonal (fun n => stage b hm n (hp n))
  have h' := h.mono fun i hi => hi _ le_rfl
  obtain ⟨l,hl⟩ := U.eventually_exists.mp h'
  refine ⟨l,?_,?_⟩
  · intro n ε he
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    filter_upwards [hd.eventually (eventually_ge_atTop n),
      hd.eventually (eventually_ge_atTop m), hl] with i hin him hi z hz
    exact (hi.2 z (ho i hin hz)).trans (mul_le_mul_of_nonneg_right
      ((one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr him) le_rfl)).trans hm.le)
      (mul_pos (p.stall i).width_pos (p.stall i).mass_pos).le)
  · intro ε he
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    filter_upwards [hd.eventually (eventually_ge_atTop m), hl] with i him hi
    exact le_trans ((div_le_iff₀ (p.cash_pos i)).mpr hi.1)
      (add_le_add le_rfl ((one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr him) le_rfl)).trans hm.le))

private lemma solve (hp : p.Healthy) (ha : p.Room a) :
    Bound p a (p.value a) ∧ Reaches p a (p.value a) ∧ p.Price a (p.value a) ∧
      ∃ l, p.Full a (meet p l a) := by
  let := hp.ci
  obtain ⟨x,b,r⟩ := bound_reaches (bound_of_healthy hp ha)
  obtain ⟨l,h,c⟩ := b.obtain_pays hp.mass hp.ordered
  have f := h.full r c
  have pr : p.Price a x := by
    apply f.price
    apply tendsto_order.mpr
    constructor
    · intro z hz
      filter_upwards [reaches_lower h r (half_pos (sub_pos.mpr hz))] with i hi
      linarith
    · intro z hz
      filter_upwards [c _ (half_pos (sub_pos.mpr hz))] with i hi
      linarith
  rw [pr.value f]
  exact ⟨b,r,pr,l,f⟩

lemma Reaches.le {x y} (r : Reaches p a x) (b : Bound p a y) : x ≤ y := by
  by_contra! hy
  have hε : 0 < (x-y)/3 := by linarith
  obtain ⟨l,v,h⟩ := r _ hε
  obtain ⟨i,hi,ki⟩ := (h.and (b l v _ hε)).exists
  linarith

theorem thick (p : Crate U g S B) (l : List p) (a) :
    p.Thick a (meet p l a) := by
  intro i t ht
  exact Finset.le_inf fun z _ => le_sup_of_le_right (Depths.D_anti
    (mul_le_mul_of_nonneg_left (ht _) (p.stall i).width_pos.le) _)
end Sparse

namespace Healthy
variable {a : S → ℝ}

theorem bound_value (hp : p.Healthy) (ha : p.Room a) :
    Sparse.Bound p a (p.value a) :=
  (Sparse.solve hp ha).1

theorem reaches_value (hp : p.Healthy) (ha : p.Room a) :
    Sparse.Reaches p a (p.value a) :=
  (Sparse.solve hp ha).2.1

theorem price (hp : p.Healthy) (ha : p.Room a) :
    p.Price a (p.value a) :=
  (Sparse.solve hp ha).2.2.1

theorem exists_meet (hp : p.Healthy) (ha : p.Room a) :
    ∃ l, p.Full a (Sparse.meet p l a) :=
  (Sparse.solve hp ha).2.2.2

theorem exists_full (hp : p.Healthy) (ha : p.Room a) :
    ∃ E, p.Full a E ∧ p.Thick a E := by
  obtain ⟨l,h⟩ := hp.exists_meet ha
  exact ⟨_,h,Sparse.thick p l a⟩

/-- Characterization via price upper bound. -/
theorem value_le_iff (hp : p.Healthy) (ha : p.Room a) {x : ℝ} :
    p.value a ≤ x ↔ Sparse.Bound p a x := by
  refine ⟨fun h l v ε he => ?_, fun b => ?_⟩
  · exact (hp.bound_value ha l v ε he).mono fun _ k => k.trans (add_le_add h le_rfl)
  · exact (hp.reaches_value ha).le b

theorem le_value_iff (hp : p.Healthy) (ha : p.Room a) {x : ℝ} :
    x ≤ p.value a ↔ Sparse.Reaches p a x := by
  refine ⟨fun h ε he => ?_, fun r => r.le (hp.bound_value ha)⟩
  obtain ⟨l,v,k⟩ := hp.reaches_value ha ε he
  exact ⟨l,v,k.mono fun _ hi => (sub_le_sub h le_rfl).trans hi⟩

end Healthy
end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
