/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Subway
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck
public import OAI.NumberTheory.RankCircuits.VF.Region

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
set_option synthInstance.maxSize 4096
open VF Tunnel ScaleSeq HX.Obj

section
variable [PlaceAPI]

namespace VF.Region
variable {z : Archive} {a : Flank}

def bar (r : Region z a) : Bar (z.stageView r.slot) (z.Pool r.s) :=
  ⟨r.send,r.expense,by legal⟩

@[legal] theorem legal_bar : Legal (bar (z:=z) (a:=a)) := by unfold bar; legal

theorem bar_charge (r : Region z a) (X) : r.bar.charge X = r.charge X :=
  (r.charge_eq X).symm

end VF.Region

namespace Archive
variable (z : Archive)

abbrev SpectMat := z.k.mat z.Spect z.Spect

/-- Audience probe. -/
abbrev hear (P : z.SpectMat) := z.main.ver hiSlot (z.k.strand _ P)

/-- Audience probes up to this price suffice for testing the surcharge. -/
def Tune (P : z.SpectMat) : Prop :=
  NF.OK P ∧ NF.ht P / z.main.n ≤ 1

end Archive

namespace Tunnel

/-- Rail contract (supplies Tube instances). -/
class Rails where
  wealth (z : Archive) : z.main.H.Wealth
  ready {z : Archive} {a : Flank} {I : Probe} (r : I → Region z a) :
    Legal r → Bar.Ready (fun i => (r i).bar)
  good {z : Archive} {a : Flank} (r : Region z a) : r.bar.Good
  cheap {z : Archive} {a : Flank} (r : Region z a) {A} {i : (z.main.X r.slot).Aut} :
    z.main.price A ≺ₐ[gS.v] wickRatio → i.hom = z.main.ver r.slot A → ∀ u,
    r.expense (i.hom.image u) =ₐ[z.main.G.res gS.v] r.expense u

end Tunnel

end

end OAI.NumberTheory.RankCircuits
