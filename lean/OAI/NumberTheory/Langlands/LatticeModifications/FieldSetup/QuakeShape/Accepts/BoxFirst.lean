module
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Bilateral

/-! # Accepting readings own the first crossing leg -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape
open ClockData

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {a : S.QuakeShape} {w : S.Reading} {s : Bool}

/-- Ownership hypothesis for `Ahead.terminal` and `Return.of_box`. -/
lemma Accepts.first (h : a.Accepts w s) (i j) (ha : a.Adjacent i j) :
    w (.inl (if s then j else i)) = s := by
  by_contra ne
  let u := if s then j else i
  let v := if s then i else j
  obtain ⟨z,hz,-⟩ := exists_integral_native a s ⟨2, Nat.prime_two⟩
  obtain ⟨l,r,h₀,h₁⟩ := ha
  have hu : Earlier (a.order s) u v := by
    cases s <;> simp [Earlier, u, v, h₀, h₁]
  have hv : a.prevails w v u := by
    cases s <;> simp_all [prevails, Earlier, u, v]
  have h1 := hu.apply hz.pairwise
  have h2 := (h.precedes hv).apply hz.pairwise
  exact lt_asymm h1 h2

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape
