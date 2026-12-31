module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Subtotal
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Width


/-!
# Peeling-ready frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable {α β : Type} [Fintype α] [Fintype β]

namespace Frame
variable (F : Frame T α β)

open Finset

abbrev anchors (i : Tick) := court (F.plan i) ∅

structure Covered (i : Tick) : Prop where
  shield : Shield F.p (F.plan i) i (T.d i)
  width j : (F.chip j).w i ≤ F.width (.inr j) + (F.chip j).cost i - i.δ

lemma bare_covered {c : β → Chip T α} (h : ∀ j, (c j).face.isSome = true) :
    ∀ᶠ i in later, (bare c).Covered i := by
  filter_upwards [(bare c).protected_tick, eventually_all.mpr (fun j ↦ (c j).raw)]
    with i s w
  refine ⟨s, fun j ↦ ?_⟩
  simp [h] at w
  rw [width_bare]
  exact (w j).le

variable {F} {i : Tick}

lemma anchor_cost (j) (a) :
    cost (F.anchors i) (F.waves i) ⟨.inr j,a⟩ = (F.chip j).cost i := by
  refine Eq.trans ?_ (court_cost F.p (F.plan i) i j a ∅)
  refine sum_congr rfl ?_
  rintro ⟨k|k,b⟩ h
  · rfl
  · exact (show False from mem_court.mp h).elim

lemma Covered.tighter (h : F.Covered i) {j : F.Leaf i} (n : j ∉ F.anchors i) :
    F.actual i j ≤ F.nominal i j + cost (F.anchors i) (F.waves i) j - i.δ := by
  rcases j with ⟨j|j,a⟩
  · exact (n (mem_court.mpr trivial)).elim
  rw [anchor_cost]
  exact h.width _

lemma Covered.le (h : F.Covered i) (j : F.Leaf i) :
    F.actual i j ≤ F.nominal i j + cost (F.anchors i) (F.waves i) j := by
  rcases j with ⟨j|j,a⟩
  · exact le_add_of_nonneg_right cost_nonneg
  · exact (h.tighter (j := ⟨.inr j,a⟩) (fun n ↦ mem_court.mp n)).trans (sub_le_self _ i.pos.le)

variable {S : Finset (F.Leaf i)} {x : Ctx R.Bundle} [Ready t]
  {p : F.Leaf i → Tile (T.d i) x}

lemma Covered.base (h : F.Covered i) (hx : x.Neutral) (sp : Separate p)
    (w : ∀ j, (p j).w = F.actual i j)
    (hs : F.anchors i ⊆ S) {b : F.Leaf i → Band}
    (hb : ∀ j ∈ S, b j = full (F.plan i) j) :
    Disjoint (t.sec S (seats p) (F.waves i)) (loss p S b) := by
  apply guard Ready.valid hx sp hs (F.sym ..)
  · intro j hj; rw [hb j (hs hj)]
    rcases j with ⟨j|j,a⟩
    · rfl
    · exact (show False from mem_court.mp hj).elim
  · intro j hj n; rw [hb j hj, w]
    rcases j with ⟨j|j,a⟩
    · exact (n (mem_court.mpr trivial)).elim
    rw [anchor_cost]; exact h.shield.cuts j

/-- Pay a ticket by its allowed length. -/
def Due (w : ℝ) (r : Band) (a : ℝ) :=
  ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ (l = 0 ∨ u ≤ w) ∧ r = some (l,u) ∧ a = u-l

variable {r : Band} {a : ℝ}

lemma Due.nn {w} (d : Due w r a) : 0 ≤ a := by
  rcases d with ⟨_,_,_,h,_,_,rfl⟩; exact sub_nonneg.mpr h

omit [Ready t] in
lemma Due.pay (T : System t) {w} (d : Due w r a) (hw : 0 < w) :
    (T.d i).pay w r ≤ a := by
  rcases d with ⟨_,_,l,u,v,rfl,rfl⟩; exact ((T.deal i).at_ hw l u v).le

lemma Covered.single (h : F.Covered i) (hx : x.Neutral) (sp : Separate p)
    (w : ∀ j, (p j).w = F.actual i j)
    (hs : F.anchors i ⊆ S) {j} (hj : j ∈ S) (n : j ∉ F.anchors i)
    (d : Due (p j).w r a) :
    rk (t.sec S (seats p) (F.waves i) ⊓ (p j).kern r) ≤
      extra p S * t.vol S (shorten (F.nominal i) j a) (F.waves i) := by
  rcases d with ⟨l,u,l0,o,v,rfl,rfl⟩
  obtain ⟨z,e,c⟩ := ((T.deal i).at_ (p j).pos l0 o v).shave
  have m := cost_mono (P := F.waves i) hs
  refine single_vol Ready.valid sp hx hj (F.sym ..) c ?_ ?_
  · rw [shorten, ite_eq_left rfl]
    linarith only [h.tighter n, e, m j, w j]
  · intro k _ n; rw [shorten, ite_eq_right n, w]
    exact (h.le k).trans (by gcongr; apply m)

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
