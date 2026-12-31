module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.Price.Display

/-! # Two checks for licence users -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Licence
open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {S : Test ι} {G : Graph} {m : Seal.Mode}
variable {C : DGCat.{0}} [Stable C] {M : Metal} {R : Roll G S.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}

/-- Recognize an evaluator. -/
theorem Watch.identify (w : Watch d M R p g) (k : Canonical d S G M R m C p g)
    {Q} (c : Charter d S M Q)
    (t : Enh C (S.Rep M.C))
    (r : Reads S G M R (g.post t.h))
    (a : ∀ z ∈ Probe.upper, (p z).Display (Q z) t.h) :
    DMap.mk t = w.view := by
  let i := DMap.hMk t
  refine k.view ⟨DMap.mk t,?_,
    r.some.ofIso (Graph.Rep.isoPost (g.postIso i) _)⟩ w
  intro _ b z h
  rw [b.eq c h]
  exact (a _ h).of_iso i.symm

end Licence

namespace PIT.Hedge
open Filter Supply

variable {I : Type} {M : Machine I}
variable {H : Hedge M} {q : Aglet I → Prop}

/-- A horizontal seed (even marked per Red from Patch.fill)
at every supported width; even after trimming; unit spectator;
current width exact eventually. -/
theorem Patch.every (p : H.Patch q) (w) (hw : H.st.F.supports (w : Qty)) :
    ∃ a : Aglet I, H.Grown (a.root M) ∧ q a ∧ a.width = w ∧
      ∀ᶠ i in H.st.U.f, a.year i = w := by
  obtain ⟨a,m,r,rfl,u⟩ := p.fill Usage.empty w hw
  exact ⟨_,r.toReady.root,p.const r.toReady u,rfl,u.mono fun _ h => h.2⟩

/-- The empty word gives a horizontal seed
(retained too if the trimming criterion allows zero). -/
theorem empty_seed (H : Hedge M) :
    H.Grown ((0 : Aglet I).root M) := by
  refine Ready.root ⟨Usage.empty,?_⟩
  change Approaches _ _ (fun _ => Tokens.width ∅) 0
  rw [Tokens.width_empty]
  exact Approaches.const (Face.supports_zero _)

end PIT.Hedge

end OAI.NumberTheory.Langlands.LatticeModifications
