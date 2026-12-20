module
public import OAI.NumberTheory.RankCircuits.NSA.Shelf
public import OAI.NumberTheory.RankCircuits.NSA.Fresh
public import OAI.NumberTheory.RankCircuits.NSA.RootCount
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel

open Filter

/-- The index set, also the type of old stages. -/
abbrev Requests := ℕ → ℕ

def source : Source Requests := Classical.choice (Source.exists Requests)

abbrev Coor := source.Coord
abbrev Outer := Coor → Finset Requests

structure World where
  head : Plane.Sample
  outer : Outer

def World.idx (w : World) := w.head.idx

def uf : Ultrafilter World := source.uf.bind fun out => Plane.uf.map fun head => ⟨head, out⟩
abbrev full : Filter World := ↑uf

theorem plane {p : Plane.Sample → Prop} (h : ∀ᶠ i in Plane.full, p i) :
    ∀ᶠ w in full, p w.head :=
  show ∀ᶠ _ in (source.uf : Filter Outer), ∀ᶠ i in Plane.full, p i from eventually_const.mpr h

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ w in full, f w.head.budget ≤ w.idx :=
  plane (Plane.idx_ge f)

structure Sample where
  head : Plane.Sample
  z : ℕ

def Sample.idx (s : Sample) := s.head.idx

structure Stage where
  horizon : Plane.Stage
  z : World → ℕ
  coord : Coor
  exponent : ℕ → ℕ
  size (w : World) : z w < rootCount w.idx ^ exponent w.head.outer
  depends (s : Plane.Sample) (a b : Outer) : (∀ i ≤ coord, a i = b i) → z ⟨s,a⟩ = z ⟨s,b⟩

/-- Visible information. -/
def trim (j : Stage) (w : World) : Sample :=
  ⟨Plane.trim j.horizon w.head, j.z w⟩

theorem trim_congr (j : Stage) (s) (a b : Outer) (e : ∀ i ≤ j.coord, a i = b i) :
    trim j ⟨s,a⟩ = trim j ⟨s,b⟩ := by unfold trim; rw [j.depends s a b e]

namespace Stage

instance : Preorder Stage where
  le i j := ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i
  le_refl _ := ⟨id, .rfl⟩
  le_trans i j k h g := by
    obtain ⟨r,e⟩ := h
    obtain ⟨s,d⟩ := g
    exact ⟨r ∘ s, (e.and d).mono fun _ p => (congrArg r p.2).trans p.1⟩

theorem le_iff {i j : Stage} : i ≤ j ↔ ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i := Iff.rfl

def bare (s : Plane.Stage) : Stage :=
  ⟨s, fun _ => 0, Classical.ofNonempty, fun _ => 0, by simp, by simp⟩

def first := bare .first

theorem small (j : Stage) :
    ∀ᶠ w in full, j.z w < max w.idx (horizonCount w.idx) := by
  filter_upwards [plane (Plane.budget_ge j.exponent), idx_ge id] with w h k
  exact (j.size w).trans_le ((Nat.pow_le_pow_right (rootCount_pos _) (h.trans (k.trans
    (Nat.le_succ _)))).trans (root_pow _))

private theorem coding (m b : ℕ) (e : Fin m → ℕ) :
    ∃ (enc : (Fin m → ℕ) → ℕ) (dec : ℕ → ℕ → ℕ), ∀ a, (∀ i, a i < b^(e i)) →
      enc a < b^(∑ i, e i) ∧ ∀ i : Fin m, dec (enc a) i.val = a i := by
  classical
  have : Fintype.card (∀ i, Fin (b^(e i))) = b^(∑ i, e i) := by
    simp [Finset.prod_pow_eq_pow_sum]
  let f := Fintype.equivFinOfCardEq this
  refine ⟨fun a => if h : ∀ i, a i < _ then (f fun i => ⟨_, h i⟩).val else 0,
    fun z i => if h : z < _ ∧ i < m then (f.symm ⟨z,h.1⟩ ⟨i,h.2⟩).val else 0, ?_⟩
  intro a h; simp [h]

theorem sequence_bound (js : ℕ → Stage) : ∃ t, ∀ n, js n ≤ t := by
  obtain ⟨s,hs⟩ := Plane.Stage.sequence_bound fun n => (js n).horizon
  obtain ⟨c,hc⟩ := source.after fun f => (js (f 0)).coord
  let e (m : ℕ) (i : Fin m) := (js i.val).exponent m
  choose enc dec spec using fun m n => coding m (rootCount n) (e m)
  let zs (w : World) (i : Fin w.head.outer) := (js i.val).z w
  have good (w : World) (i) : zs w i < rootCount w.idx ^ e w.head.outer i := Stage.size ..
  let t : Stage := {
    horizon := s
    coord := c
    exponent := fun m => ∑ i, e m i
    z := fun w => enc _ w.idx (zs w)
    size := fun w => (spec _ _ _ (good w)).1
    depends := fun s a b h => congrArg _ (funext fun i =>
      (js i.val).depends _ a b fun _ g => h _ (g.trans (hc fun _ => i.val).le)) }
  refine ⟨t, fun n => ⟨fun x => ⟨Plane.trim (js n).horizon x.head,
    dec x.head.outer x.idx x.z n⟩, ?_⟩⟩
  filter_upwards [plane (Plane.Stage.le_iff.mp (hs n)), plane (Plane.outer_ge (n+1))] with w h k
  exact congrArg₂ Sample.mk (Plane.trim_trim h)
    ((spec _ _ _ (good w)).2 ⟨n,k⟩)

theorem joint_exists (s t : Stage) : ∃ u, s ≤ u ∧ t ≤ u :=
  let ⟨_,h⟩ := sequence_bound fun | 0 => s | _ => t
  ⟨_,h 0,h 1⟩

def joint (s t : Stage) := (joint_exists s t).choose

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  (joint_exists s t).choose_spec.1

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  (joint_exists s t).choose_spec.2

end Stage
end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
