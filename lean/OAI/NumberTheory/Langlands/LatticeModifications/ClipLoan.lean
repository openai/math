module

public import OAI.NumberTheory.Langlands.Simulcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-! # Inventory loans under sampling -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG _root_.CategoryTheory Lab _root_.Filter

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

variable {I J : Type} {M : Machine J} {U : UFrame I} {S : I → Type}
    {p : ∀ i, S i → J} {R : M.Revision}
    (c : Clippings U M p) (d : Clippings U (M.revise R) p)

abbrev RowLoan (i) :=
  (c.row i).Includes (R := fun j => R (p i j)) (d.row i)

structure Loan : Prop where
  flat : c.flat.Includes d.flat
  row : ∀ᶠ i in U.f, c.RowLoan d i

namespace Loan

variable {c d} (l : c.Loan d)

def clip (x : c.Clip) : d.Clip where
  grain := x.grain
  width := x.width
  grown := l.flat.grown x.grown
  eligible := (l.row.and x.eligible).mono fun _ v => v.1.grown v.2

def graph : c.grove.graph.Map d.grove.graph where
  obj := l.clip
  map {x y} f := ⟨_,l.flat.legal x.grown y.grown f.legal⟩

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
    {eff : D → Prop} {ef : E → Prop}
    (r : (relief eff).Map (relief ef))

def seeds : (c.grove.seeds eff).Map (d.grove.seeds ef) :=
  l.graph.box r

theorem forget :
    (l.seeds r).comp (d.forget ef) = (c.forget eff).comp (l.flat.graph.box r) := by
  unfold Graph.Map.comp
  apply congrArg
  funext x y e
  cases e <;> rfl

def overlap {C : Type*} [Category* C] {i}
    (j : c.RowLoan d i) (z : ((d.row i).grove.seeds ef).Rep C) :
    Graph.Dap.Overlap ((d.lift ef i).pre (l.seeds r)) (c.lift eff i)
      z (z.pre (j.graph.box r)) where
  iso _ _ _ := Iso.refl _
  nat e _ _ _ _ _ _ := by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    cases e <;> rfl

end Loan

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
    {eff : D → Prop} {ef : E → Prop}
    {ι : Type} {L : Lab ι} {B : Catalog U L} {X : DGCat.{0}}

/-- Sampling identity on the clip seeds. -/
abbrev Samples (B : Catalog U L)
    (x : (c.flat.grove.seeds eff).Rep X.Obj)
    (y : ∀ i, ((c.row i).grove.seeds eff).Rep (B.C i).Obj)
    (F : X ⟶ B.book.C) :=
  B.Samples (c.lift eff) (x.pre (c.forget eff)) y F

variable {c d}

/-- Sampling restricts across a loan (even between different yaw groups). -/
theorem Loan.samples (l : c.Loan d)
    (a : c.Valid) (b : d.Valid) (v : B.bup.Valid)
    (r : (relief eff).Map (relief ef))
    {x : (d.flat.grove.seeds ef).Rep X.Obj}
    {y : ∀ i, ((d.row i).grove.seeds ef).Rep (B.C i).Obj} {F}
    (s : d.Samples B x y F)
    {z : ∀ i, ((c.row i).grove.seeds eff).Rep (B.C i).Obj}
    (e : ∀ᶠ i in U.f, ∀ h : c.RowLoan d i, Nonempty (z i ≅ (y i).pre (h.graph.box r))) :
    c.Samples B (x.pre (l.flat.graph.box r)) z F := by
  change B.Samples (c.lift eff) (x.pre ((c.forget eff).comp (l.flat.graph.box r))) z F
  rw [← l.forget r]
  exact s.restrict v (l.seeds r) (b.total _) (a.total _)
    ((l.row.and e).mono fun _ h => ⟨(l.overlap r h.1 _).congr (h.2 h.1).some.symm⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
open _root_.CategoryTheory DG Lab

variable [SealLaw] [BookLaw] {ι κ I : Type} {L : Lab ι} {M : Lab κ}
    {A : Scene L} {m : Seal.Mode} {U : UFrame I} {G : Graph}
    {u : G.Map A.seed} (s : A.Dense m u) (a : A.Ready)
    {C : Catalog U M} {b b' : ℕ} (j : (A.sec m).P.Bench b) (v : C.Stock b')
include s a j v

theorem sample_unique_route {p : Route ι κ} (g : C.book.P.Admits L p)
    {T : I → Graph} {d : ∀ i, G.Dap (T i)} {y : ∀ i, (T i).Rep (C.C i).Obj}
    {F K : (A.sec m).C ⟶ C.book.C}
    (e : C.Samples d ((A.gen m).pre u) y F)
    (e' : C.Samples d ((A.gen m).pre u) y K)
    {r r' : ℝ}
    (h : (A.sec m).Passport C.book p r F)
    (h' : (A.sec m).Passport C.book p r' K) :
    F = K :=
  s.unique a (fun _ hz => m.complete (v.inPrint.complete (g.spec hz).mem))
    ⟨fun _ hz => h.shows_new j v.inPrint.bench g hz,e.unique v.inPrint.valid e'⟩
    ⟨fun _ hz => h'.shows_new j v.inPrint.bench g hz,⟨Iso.refl _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
