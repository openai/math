module
import Mathlib.Tactic.Linarith

public import OAI.NumberTheory.Langlands.PartialTrim
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# A lattice layer router

Take intersection with hi then project out lo. This file abstracts
just monotonicity, rank and join properties; we will use it simultaneously
on generic cuts and finite-place window cuts.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

variable {X Y : Type*} [Lattice X] [BoundedOrder X] [Ranked X]
    [Lattice Y] [BoundedOrder Y] [Ranked Y]

structure Router (lo hi : X) (g : X → Y) : Prop where
  zero : rk (⊥ : Y) = 0
  le : lo ≤ hi
  mono : Monotone g
  rank (x) : rk (g x) = rk (hi ⊓ x) - rk (lo ⊓ x)
  sup {x y} : x ≤ hi → y ≤ hi → g (x ⊔ y) = g x ⊔ g y

namespace Router
variable {lo hi : X} {g : X → Y} (r : Router lo hi g)
include r

omit [BoundedOrder X] in
theorem trim (x) : g (hi ⊓ x) = g x := by
  refine eq_of_le_of_rk_ge (r.mono inf_le_right) ?_
  rw [r.rank,r.rank,← inf_assoc, inf_idem, ← inf_assoc, inf_eq_left.mpr r.le]

omit [BoundedOrder X] in
theorem union (x y) : g (hi ⊓ x ⊔ hi ⊓ y) = g x ⊔ g y := by
  rw [r.sup inf_le_left inf_le_left, r.trim,r.trim]

theorem bot : g ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by rw [r.rank]; simp [r.zero])).symm


theorem unions {ι : Type*} (s : Finset ι) (x : ι → X) :
    g (s.sup fun i => hi ⊓ x i) = s.sup fun i => g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r.bot]
  | @insert i s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,r.sup inf_le_left
      (Finset.sup_le fun _ _ => inf_le_left), r.trim, ih]

omit [BoundedOrder X] in
private theorem gap_bill (x y) :
    gap (g x) (g y) ≤ gap (hi ⊓ x) (hi ⊓ y) - gap (lo ⊓ x) (lo ⊓ y) := by
  have le := rk_mono (le_inf (r.mono (inf_le_left (a := x) (b := y))) (r.mono inf_le_right))
  rw [r.rank] at le
  unfold gap
  have e i : i ⊓ x ⊓ (i ⊓ y) = i ⊓ (x ⊓ y) := by simp [inf_assoc, inf_left_comm]
  rw [r.rank,e,e]
  linarith

omit [BoundedOrder X] in
theorem bill (x y) :
    rdist (g x) (g y) ≤ rdist (hi ⊓ x) (hi ⊓ y) - rdist (lo ⊓ x) (lo ⊓ y) := by
  unfold rdist
  linarith only [r.gap_bill x y,r.gap_bill y x]


theorem image {S : Type*} [MeasurableSpace S] {m : PMeter X S}
    (a : m.Image (hi ⊓ ·)) (b : m.Image (lo ⊓ ·)) : m.Image g := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  dsimp only at hp hq
  have rank s : rk (g (m.cell s)) = rk (p.cell s) - rk (q.cell s) := by rw [r.rank,hp,hq]
  have add {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      g (m.cell (s ∪ t)) = g (m.cell s) ⊔ g (m.cell t) := by
    rw [← r.trim, ← hp,p.cell_union hs ht,hp,hp,r.union]
  let := Ranked.metricSpace X
  let := Ranked.metricSpace Y
  refine m.image_of_continuous ?_ r.bot (fun {s t} hs ht => ?_) (fun hs ht => add hs ht)
  · refine (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => ?_)).continuous
    rw [dist_eq_rdist,dist_eq_rdist,NNReal.coe_one,one_mul]
    have k := rdist_sup_add_rdist_inf hi x hi y
    rw [rdist_self] at k
    linarith only [k,r.bill x y, rdist_nonneg (hi ⊔ x) (hi ⊔ y), rdist_nonneg (lo ⊓ x) (lo ⊓ y)]
  · refine eq_of_le_of_rk_ge ?_ ?_
    · rw [m.cell_inter hs ht]
      exact le_inf (r.mono inf_le_left) (r.mono inf_le_right)

    have eq := rk_sup_add_rk_inf (g (m.cell s)) (g (m.cell t))
    rw [← add hs ht, rank,rank,rank,p.cell_union hs ht,q.cell_union hs ht] at eq
    rw [rank,p.cell_inter hs ht,q.cell_inter hs ht]
    linarith only [eq,rk_sup_add_rk_inf (p.cell s) (p.cell t),rk_sup_add_rk_inf (q.cell s) (q.cell t)]

theorem image_split {S : Type*} [MeasurableSpace S] {m : PMeter X S}
    (a : m.Splits (hi ⊓ m.carrier)) (b : m.Splits (lo ⊓ m.carrier)) : m.Image g := by
  have aux i (h : m.Splits (i ⊓ m.carrier)) : m.Image (i ⊓ ·) := by
    obtain ⟨p,hp⟩ := h.image_inf
    dsimp only at hp
    exact ⟨p,fun s => by rw [hp, inf_assoc,inf_eq_right.mpr (m.cell_le s)]⟩
  exact r.image (aux _ a) (aux _ b)

end Router

open scoped Ac

/-- Router of a subquotient span. -/
theorem router_of_span {C : Ac} [Abel C] {P A B : C}
    [Ranked (Sb P)] [Ranked (Sb A)] [Ranked (Sb B)]
    (i : Mor P A) (q : Mor P B)
    {lo hi : Sb A}
    (m : i.Monic) (l : i.push q.ker = lo) (h : i.range = hi)
    (z : rk (⊥ : Sb B) = 0)
    (isom : ∀ x, rk (i.push x) = rk x)
    (quot : ∀ x, rk (q.push x) = rk x - rk (q.ker ⊓ x)) :
    Router lo hi (fun x => q.push (i.pull x)) := by
  subst lo hi
  refine ⟨z, ?_, q.gc.monotone_l.comp i.gc.monotone_u, ?_, ?_⟩
  · exact (i.gc.monotone_l le_top).trans_eq i.push_top
  · intro x
    rw [quot, ← isom (i.pull x), ← isom (q.ker ⊓ _),i.push_inf_pull,
      i.push_pull,inf_comm x]
  · intro x y hx hy
    rw [← q.gc.l_sup]
    congr 1
    rw [← m.pull_push (i.pull x ⊔ _),i.gc.l_sup,i.push_pull,i.push_pull,
      inf_eq_left.mpr hx,inf_eq_left.mpr hy]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
