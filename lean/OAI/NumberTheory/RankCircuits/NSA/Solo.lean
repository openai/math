/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

def Solo : Obj.{0} := fixed Unit
def solo : Solo := std ()

instance : Testable Solo := by
  unfold Solo
  exact ⟨by standardize; infer_instance, 0, by standardize; simp⟩

abbrev Probe.solo : Probe :=
  ⟨fixed PUnit, ⟨by standardize; infer_instance, 0, by standardize; simp⟩⟩

end OAI.NumberTheory.RankCircuits.NSA
