module

public import OAI.NumberTheory.Langlands.PicZero
public import OAI.NumberTheory.Langlands.DegreeOne

/-!
Picard group prime net interface (Paper 1 `uni:net`).
Every nonempty open constraint in the Picard group is met by a prime in every
fixed-width log interval sufficiently far out. One may impose any further
condition that holds almost everywhere on degree one places (in particular
splitting completely if the extension is Galois).
-/

public section

namespace OAI.NumberTheory.Langlands.PNT

open _root_.Filter

class PicardNet : Prop where
  eventually {F : Type} [Field F] [NumberField F] {U : Set (PicZero F)}
    (ho : IsOpen U) (hne : U.Nonempty)
    {s : Set (FinPlace F)} (hs : s ∈ degreeOne F)
    {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, ∃ v ∈ s,
      v.q = v.p.val ∧ Real.log v.q ∈ Set.Ioo (t+a) (t+b) ∧ PicZero.prime v ∈ U

end OAI.NumberTheory.Langlands.PNT
