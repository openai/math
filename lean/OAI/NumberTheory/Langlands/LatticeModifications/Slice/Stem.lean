module

public import OAI.NumberTheory.Langlands.AG.Sap
public import OAI.NumberTheory.Langlands.LatticeModifications.Slice.Rut
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorate
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Explicit slicing of PD identity at any frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slice

open _root_.CategoryTheory AG AG.Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (c : Mosaic w) {a : ℕ}
  {σ : E ≃ E} [Finite E]
  {t l : ℕ} (r : MarkRange w a t l) (ζ : Postmark p k n σ a)
  [ChowBM k] [Biv (Space k)] [Orientation k]

structure Stem : Prop where
  branch : Branch (pieceProject p k σ w a t l)
  rep : BRep (pieceProject p k σ w a t l)
  via : Branch (c.select r ζ)
  choose : BFlat (c.select r ζ) 0
  sight : BFlat (c.look r ζ) 0

variable {c r ζ} {X : Space k} {f : X ⟶ c.tile p k} (u : Rut c r ζ f)

/-- Sheet restriction at the family X given with its frame. -/
def Rut.trip (β : Op (pieceProject p k σ w a t l)) : A X :=
  A.pull u.sheet β.sap

variable (d : Stem c r ζ) [FlatBasic k]

include d

/-- Explicitly: base change, then restrict to open sheet. -/
lemma Rut.sheet_trip (β : Op (pieceProject p k σ w a t l)) :
    let s := pb.isPullback (pieceProject p k σ w a t l) u.port
    let j := s.lift u.sheet (𝟙 X) (Category.id_comp _).symm
    OpenImm j ∧ u.trip β = (β.base s).thenAs (flatOp j) (s.lift_snd ..) := by
  intro s j
  have h := β.pull_sap d.rep d.branch.diagonal s j (s.lift_snd ..)
  rw [show j ≫ pb.fst .. = u.sheet from s.lift_fst ..] at h
  exact h

variable [ChainOrientation p k n E] [TileOrientation p k n E]
  [Good (pt k)] [JetOrientation p k n E] [MarkerOrientation p k n E]
  {x : Op (bounded p k σ w a).toPt} {y : A (c.tile p k)}

lemma Rut.trip_pd (h : c.Answer ζ x y) :
    u.trip (bounded.pd t l x) = A.pull f y := by
  have s := c.views_pb p k σ a t l
  have v := d.branch.base s
  have vis : Branch (c.look r ζ) := d.via.comp v
  have eq := congrArg Op.sap (h.pd r)
  rw [Op.sap_flat _ (d.rep.base s) v.diagonal d.choose d.via.diagonal,
      Op.base_sap _ d.rep d.branch.diagonal] at eq
  have eq' := eq.trans (A.sap_flat _ d.sight vis.diagonal)
  rw [trip, sheet, Mosaic.glance, A.pull_comp, A.pull_comp, eq', ← A.pull_comp, ← A.pull_comp,
      Category.assoc]
  exact congrArg (fun g => A.pull g y) u.polar

end OAI.NumberTheory.Langlands.LatticeModifications.Slice
