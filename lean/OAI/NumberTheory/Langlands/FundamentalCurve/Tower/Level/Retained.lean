module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Retained

/-! A choice of retained numbering available simultaneously at all levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) [L.CompactLaws]

def labelNumbering : ℕ ≃ Option Nat.Primes :=
  letI := Encodable.ofCountable (Option Nat.Primes)
  letI := Denumerable.ofEncodableOfInfinite (Option Nat.Primes)
  (Denumerable.eqv _).symm

def numbered : L.ground.Retained where
  slot i := ⟨{x : L.CompactPt | x.label = labelNumbering i}, CompactPt.isCompact_label _⟩
  open_slot _ := CompactPt.isOpen_label _
  orbit i := by
    obtain ⟨x, hx⟩ := CompactPt.label_surjective (L := L) (labelNumbering i)
    refine ⟨x, ?_⟩
    change {y : L.CompactPt | y.label = labelNumbering i} = MulAction.orbit L.Z x
    rw [x.orbit_eq, hx]
  cover x := by
    change L.CompactPt at x
    exact ⟨labelNumbering.symm x.label, (labelNumbering.apply_symm_apply _).symm⟩
  inj := by
    intro i j h
    obtain ⟨x, hx⟩ := CompactPt.label_surjective (L := L) (labelNumbering i)
    have hx' := (SetLike.ext_iff.mp h x).mp hx
    exact labelNumbering.injective (hx.symm.trans hx')

theorem mem_numbered (i) (x : L.CompactPt) :
    x ∈ L.numbered.slot i ↔ x.label = labelNumbering i :=
  Iff.rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
