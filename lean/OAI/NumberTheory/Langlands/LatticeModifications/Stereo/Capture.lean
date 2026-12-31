module

public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.Combinatorics.Langlands.GapSup

/-!
# Full pullback test for raw contact receipts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

theorem pull_metric {f : Mor X Y} (ef : f.Epic) (k : Sb Y) (p : Sb X) :
    rdist (f.pull k) p = 2 * gap (f.pull k) p + gap ⊤ k - gap ⊤ p := by
  have c : gap ⊤ (f.pull k) = gap ⊤ k := by
    rw [← Mor.gap_gc, Mor.push_top, Mor.epic_iff_range.mp ef]
  rw [← c, rdist]
  simp only [gap, top_inf_eq]
  rw [inf_comm p]
  ring

theorem shot_le {f : Mor X Y} (ef : f.Epic) (k : Sb Y) (p : Sb X) :
    rdist k (f.push p) ≤ 2 * gap (f.pull k) p + gap ⊤ k - gap ⊤ p := by
  rw [← pull_metric ef]
  rw [rdist, rdist, ← Mor.gap_gc]
  exact add_le_add (by simpa only [ef.push_pull] using f.gap_push (f.pull k) p) le_rfl

/-- A one-year laboratory. Raw predicates `L` are priced exactly on `src`, *before*
pushing to the ordinary word `dst`. -/
structure Camera (L : Type) where
  C : Ac.{0}
  [ab : Abel C]
  [measured : Measured C]
  src : C
  dst : C
  feed : Mor src dst
  plate : L → Sb src
  zoom : ℝ

attribute [instance] Camera.ab Camera.measured

namespace Camera

variable {L : Type} (c : Camera L)

abbrev Target := Sb c.dst

def shoot (p : L) : c.Target := c.feed.push (c.plate p)

def miss (k : c.Target) (p : L) : ℝ := gap (c.feed.pull k) (c.plate p)

lemma miss_nn (k : c.Target) (p : L) : 0 ≤ c.miss k p := gap_nonneg ..

lemma regret (k k' : c.Target) (p : L) : c.miss k p ≤ gap k k' + c.miss k' p :=
  (gap_triangle _ (c.feed.pull k') _).trans (add_le_add (c.feed.gap_pull k k') le_rfl)

variable [Lattice L] [OrderBot L] [Ranked L]

structure Good : Prop where
  epic : c.feed.Epic
  white : c.plate ⊥ = ⊤
  dark (p q : L) : c.plate (p ⊔ q) = c.plate p ⊓ c.plate q
  price (p : L) : gap ⊤ (c.plate p) = rk p * c.zoom

namespace Good

open Combinatorics.Langlands

variable {c} (h : c.Good)

include h

lemma shot (k : c.Target) (p : L) :
    rdist k (c.shoot p) ≤ 2 * c.miss k p + gap ⊤ k - rk p * c.zoom := by
  rw [← h.price]
  exact shot_le h.epic _ _

lemma gap_plate (p q : L) :
    gap (c.plate p) (c.plate q) = gap q p * c.zoom := by
  rw [gap_eq q, sub_mul, ← h.price, ← h.price, sup_comm, h.dark]
  simp only [gap, top_inf_eq]
  ring

lemma regret (k : c.Target) (p q : L) :
    c.miss k q ≤ c.miss k p + gap q p * c.zoom := by
  rw [← h.gap_plate]
  exact gap_triangle ..

lemma black (k : c.Target) : c.miss k ⊥ = 0 := by
  rw [miss, h.white, gap_eq_zero]
  exact le_top

lemma sup (k : c.Target) (p q : L) : c.miss k (p ⊔ q) ≤ c.miss k p + c.miss k q := by
  rw [miss, h.dark]
  exact gap_inf₂_right ..

end Good
end Camera

open Filter Topology

def Cost {I : Type*} (l : Filter I) (f : I → ℝ) (r : ℝ) : Prop :=
  ∃ g : I → ℝ, Tendsto g l (𝓝 r) ∧ ∀ᶠ i in l, f i ≤ g i

namespace Cost

variable {I : Type*} {l : Filter I} {f g : I → ℝ} {r s : ℝ}

lemma of_tendsto (h : Tendsto f l (𝓝 r)) : Cost l f r :=
  ⟨_, h, Eventually.of_forall fun _ => le_rfl⟩

lemma const (r : ℝ) : Cost l (fun _ => r) r := of_tendsto tendsto_const_nhds

lemma smaller (h : Cost l g r) (w : ∀ᶠ i in l, f i ≤ g i) : Cost l f r := by
  obtain ⟨_, t, e⟩ := h
  exact ⟨_, t, (w.and e).mono fun _ h => h.1.trans h.2⟩

lemma ev (h : Cost l f r) (e : r < s) : ∀ᶠ i in l, f i < s := by
  obtain ⟨g, tg, w⟩ := h
  filter_upwards [w, (tendsto_order.mp tg).2 _ e] with i a b using a.trans_lt b

lemma of_ev (h : ∀ s, r < s → ∀ᶠ i in l, f i < s) : Cost l f r := by
  refine ⟨fun i => max (f i) r, tendsto_order.mpr ⟨?_, ?_⟩,
    Eventually.of_forall fun _ => le_max_left ..⟩
  · exact fun _ e => Eventually.of_forall fun _ => e.trans_le (le_max_right ..)
  · exact fun s e => (h s e).mono fun _ a => max_lt a e

lemma relax (h : Cost l f r) (w : r ≤ s) : Cost l f s :=
  of_ev fun _ e => h.ev (w.trans_lt e)

lemma add (h : Cost l f r) (k : Cost l g s) : Cost l (fun i => f i + g i) (r + s) := by
  obtain ⟨a, ta, ea⟩ := h
  obtain ⟨b, tb, eb⟩ := k
  exact ⟨_, ta.add tb, (ea.and eb).mono fun _ h => add_le_add h.1 h.2⟩

lemma sub (h : Cost l f r) (k : Tendsto g l (𝓝 s)) :
    Cost l (fun i => f i - g i) (r - s) := by
  simpa only [sub_eq_add_neg] using h.add (of_tendsto k.neg)

lemma div (h : Cost l f r) (k : Tendsto g l (𝓝 s)) (e : 0 < s) :
    Cost l (fun i => f i / g i) (r / s) := by
  obtain ⟨a, ta, ea⟩ := h
  refine ⟨_, ta.div k e.ne', ?_⟩
  filter_upwards [ea, (tendsto_order.mp k).1 _ e] with _ a b
  exact div_le_div_of_nonneg_right a b.le

lemma twice (h : Cost l f r) : Cost l (fun i => 2 * f i) (2 * r) := by
  simp only [two_mul]
  exact h.add h

lemma tendsto (h : Cost l f r) (w : ∀ᶠ i in l, r ≤ f i) : Tendsto f l (𝓝 r) := by
  obtain ⟨_, t, e⟩ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t w e

lemma of_limit {J : Type*} {u : Filter J} [u.NeBot] {b : J → ℝ}
    (h : Tendsto b u (𝓝 r)) (w : ∀ᶠ j in u, Cost l f (b j)) :
    Cost l f r := by
  apply of_ev
  intro _ e
  obtain ⟨j, a, c⟩ := (w.and ((tendsto_order.mp h).2 _ e)).exists
  exact a.ev c

end Cost

section

variable {I : Type*} {l : Filter I} {L : I → Type*} [∀ i, Lattice (L i)]
  [∀ i, Ranked (L i)]

def Charge (l : Filter I) (f g : ∀ i, L i) (r : ℝ) : Prop :=
  Cost l (fun i => rdist (f i) (g i)) r

namespace Charge

variable {f g k : ∀ i, L i} {r s : ℝ}

lemma zero (f : ∀ i, L i) : Charge l f f 0 := by
  simp only [Charge, rdist_self]
  exact Cost.const 0

lemma relax (h : Charge l f g r) (w : r ≤ s) : Charge l f g s :=
  Cost.relax h w

lemma symm (h : Charge l f g r) : Charge l g f r :=
  Cost.smaller h (Eventually.of_forall fun _ => (rdist_comm ..).le)

lemma trans (h : Charge l f g r) (w : Charge l g k s) : Charge l f k (r + s) :=
  (Cost.add h w).smaller (Eventually.of_forall fun _ => rdist_triangle ..)

lemma inf (h : Charge l f g r) {a b} (w : Charge l a b s) :
    Charge l (f ⊓ a) (g ⊓ b) (r + s) := by
  refine (Cost.add h w).smaller (Eventually.of_forall fun i => ?_)
  rw [Pi.inf_apply, Pi.inf_apply]
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)

lemma infs [∀ i, OrderTop (L i)] {D : Type*} {a b : D → ∀ i, L i} {c : D → ℝ}
    {p : Finset D} (h : ∀ d ∈ p, Charge l (a d) (b d) (c d)) :
    Charge l (p.inf a) (p.inf b) (∑ d ∈ p, c d) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, Finset.sum_empty]; exact zero _
  | @insert d p e ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert e]
    exact (h _ (Finset.mem_insert_self ..)).inf
      (ih fun _ hd => h _ (Finset.mem_insert_of_mem hd))

lemma tendsto (h : Charge l f g 0) : Tendsto (fun i => rdist (f i) (g i)) l (𝓝 0) :=
  Cost.tendsto h (Eventually.of_forall fun _ => rdist_nonneg ..)

end Charge
end

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
