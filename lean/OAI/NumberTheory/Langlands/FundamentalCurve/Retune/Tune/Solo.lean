module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.SoloPull

/-! Transport of unary pairing witnesses. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open HeckeLFunctions Lift Product
attribute [local instance low] InnerProductSpace.complexToReal

namespace Tune
variable [Points k] [Points l] [HaveOmega k] [HaveOmega l]
  {e : Retag k l} {neg : Bool} (t : Tune e neg)

section
variable {D : Display l} [IsSite D] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {S : Deck D G.Z} {U : Setup D (Div G)} {H : Harmonic G.K}
  {b : U.Leaf H} {deg : Div G →ₗ[ℝ] ℝ}

lemma solo (h : Solo G S b deg) :
    Solo G (e.deck S) (t.sound.read H.quat b) deg := by
  obtain ⟨Y,r⟩ := h.ready
  obtain ⟨X,rfl⟩ := (e.visit_reindex D).obj.2 Y
  have := h.good
  refine ⟨⟨e.setup_good U, t.sound.unary H.quat b h.unary, ⟨X,t.ready H.quat b X r⟩,
    t.trace H.quat b r.patterns h.trace, fun z => e.setup_compare (h.compare z),
    fun z => t.sound.moves H.quat b _ ?_ (h.moves z)⟩, h.unit,h.voice⟩
  intro x
  cases neg
  · rfl
  · exact H.pull_J z x

end

theorem soloPull : SoloPull t.sound :=
  fun h => ⟨_,t.solo h,fun _ => rfl⟩

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
