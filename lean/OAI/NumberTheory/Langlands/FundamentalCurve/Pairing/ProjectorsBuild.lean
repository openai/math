module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Projectors
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AtomBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Atoms.ReadsLimit

/-!
# Building physical projectors
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)
open Forms

theorem exists_projectors [s.Play d] (h : d.HasCoin s) (hm : d.Reshuffle s)
    (hc : d.CompleteWord s) : ∃ i p, Projectors d s i p := by
  obtain ⟨i, a, ha⟩ := exists_atoms d s h hm
  choose p hmem hclear hr using fun S : Event => ha.exists_read hc S.property
  exact ⟨i,p,hmem,hclear,fun S => (hr S).rank,
    fun S T => (hr _).unique ((hr S).inter (hr T)), fun S => (hr _).unique (hr S).compl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
