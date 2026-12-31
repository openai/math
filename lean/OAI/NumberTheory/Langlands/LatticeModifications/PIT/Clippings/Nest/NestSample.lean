module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClipLoan
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ClipNest
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Good.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Lenient

/-! # Sampling halves around a nested book -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Nest

open DG _root_.CategoryTheory _root_.Filter Lab Catalog

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I}
    {H : I → Type} {Z : ∀ i, UFrame (H i)}
    {V : UFrame J} {M : Machine K} {T : J → Type} {p : ∀ j, T j → K}
    {c : Clippings V M p}
    {ι : Type} {L : Lab ι}
    {D : Type} [AddCommGroup D] {eff : D → Prop}
    {S : DGCat.{0}} {x : (c.flat.grove.seeds eff).Rep S.Obj}

theorem samples_mid {B : Catalog U L}
    {r : (U.bind Z).Reindex V} (n : c.Nest r) (v : B.bup.Valid)
    {z : ∀ i, ((n.mid i).grove.seeds eff).Rep (B.C i).Obj}
    {F} (s : n.outer.Samples B x z F) :
    B.Samples (n.lift eff) (x.pre (n.outer.forgetIce eff))
      (fun i => (z i).pre ((n.inner i).forget eff)) F := by
  rw [←thaw_forget]
  exact (s.issues.pre (n.outer.thaw eff)).change (lenient v) (n.mid_glimmers z)

variable [BookLaw] [SplitLaw]

theorem samples_early {t : Stack U Z V L} {d} (n : c.Nest t.r) (g : t.Good d)
    {y : ∀ j, ((c.row j).grove.seeds eff).Rep (t.flat.C j).Obj}
    {F} (s : c.Samples t.flat x y F)
    {A : I → DGCat.{0}}
    {z : ∀ i, ((n.mid i).grove.seeds eff).Rep (A i).Obj}
    {k : ∀ i, A i ⟶ (t.row i).book.C}
    (u : ∀ᶠ i in U.f, (n.inner i).Samples (t.row i) (z i)
      (fun h => y (t.r ⟨i,h⟩)) (k i)) :
    t.nested.Samples (n.lift eff) (x.pre (n.outer.forgetIce eff))
      (fun i => ((z i).pre ((n.inner i).forget eff)).post (k i).h) (F ≫ t.split) := by
  rw [←n.early_forget]
  have a := g.splitIssues (s.issues.pre (n.early eff)) (n.lift_total eff)
    (u.mono fun _ w => w.issues) (n.early_glimmers y)
  exact a.iso (fun _ => ⟨Iso.refl _⟩)
    ⟨(((x.pre (c.forget eff)).pre (n.early eff)).postIso (F.hComp t.split)).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Nest
