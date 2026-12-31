module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Striped


/-!
# Through two passive apertures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

namespace Board

abbrev toes {p : Board d ι X} [Fintype ι] {a} (_ : p.Good a)
    (i : I) (S : Set ι) := feet (tiles (p.row i) (a i)) (Sigma.fst ⁻¹' S)

variable {p : Board d ι X} {q : Board d κ Y}
variable [Fintype ι] [Fintype κ]

lemma Good.zoom {a} (g : p.Good a) {S} (f : Free a S)
    (e : ∀ i, x.Emb (p.paper.src i)) (h : ∀ i j, e i j ∈ toes g i S) :
    p.paper.Zoom e := by
  intro i _ d cov
  apply g.away f i
  rintro _ ⟨j,hj,b,rfl⟩
  apply cov
  rintro ⟨k,eq⟩
  obtain ⟨l,hl,c,t⟩ := h i k
  exact (g.fit i).separate (fun n : l = j ↦ hj (n ▸ hl)) c b (t.trans eq)

structure Single (a : I → Layout) (r : ℝ) : Prop where
  pos : 0 < r
  w i : (a i).w = r
  one i : (a i).count = 1
  free i : (a i).full = none

private lemma eye {a} (g : p.Good a) {j : ι} {r} (h : Single (fun i ↦ a i j) r)
    (i) :
    ∃ e : Emb (t.leaf r) (p.paper.src i),
      ((p.row i j).at_ 0).seat = .put h.pos.le e ∧
      ∀ b, e b ∈ Set.range ((p.row i j).at_ 0).e := by
  obtain rfl := ((g.fit i).width j 0).trans (h.w i)
  exact ⟨_,rfl,fun _ ↦ ⟨_,rfl⟩⟩

lemma Good.striped [StripeReturn R] {a b} (g : p.Good a) (l : q.Good b)
    {j : ι} {k : κ} {r s}
    (L : Single (fun i ↦ a i j) r) (H : Single (fun i ↦ b i k) s) (P : LProfile G) :
    Striped ((p.pair q).eval (Rule.cable (.inl j) (.inr k) (fun _ ↦ P))) := by
  choose e el em using eye g L
  choose f fr fm using eye l H
  have both : (p.pair q).Good (fun i ↦ Sum.elim (a i) (b i)) := g.pair l
  have zon : Free (fun i ↦ Sum.elim (a i) (b i)) (zone {j} {k}) := by
    rintro i (j' | k') ⟨⟩; exact L.free i; exact H.free i
  refine Print.striped Ready.valid L.pos H.pos P.rev e f (both.zoom zon _ ?_) ?_
  · rintro i (d | d)
    · obtain ⟨c,t⟩ := em i d
      exact ⟨⟨.inl j,0,Nat.one_pos.trans_eq (L.one i).symm⟩,rfl,c,congrArg Sum.inl t⟩
    · obtain ⟨c,t⟩ := fm i d
      exact ⟨⟨.inr k,0,Nat.one_pos.trans_eq (H.one i).symm⟩,rfl,c,congrArg Sum.inr t⟩
  · refine ((p.pair q).shows _).congr fun i ↦ ?_
    simp only [raw,Rule.cable,Board.pair,Sum.elim_inl,Sum.elim_inr,Slat.map,
      (g.fit i).count,(l.fit i).count,L.one,H.one,
      Finset.range_one, Finset.inf_singleton,Tile.seat_map,el,fr,Seat.map]
    rw [Ready.valid.edge_rev, edge, dite_eq_left (by intro _ _ h; cases h)]
    exact congrArg (fun (z : Emb ((t.leaf r).pair (t.leaf s))
      ((p.paper.src i).pair (q.paper.src i))) ↦ cyl[z] (t.diagonal r s P.rev)) (Emb.ext (by rintro (_|_) <;> rfl))

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
