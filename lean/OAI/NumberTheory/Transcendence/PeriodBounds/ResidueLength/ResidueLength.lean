module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Pattern

/-!
# Measuring residue lengths

*Arithmetic estimates* K2. Everything quantitative, including additivity up to
self-error (compare also macro transitivity). Thus accuracy
at large fixed time can be chosen first.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitLength

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter DigitWindows

section
variable [Digit]

def probe {X Q K : Type} [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) {A : Arena} (x : A X) (t : ℝ) : ℝ :=
  dist x (run e.symm (A.anchor Q t ⊠ A.anchor K 0))

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- For a pattern (residue on V/U), the finer of the two
quotient probes, detecting the quotient X/U.
The coarser probe uses p.left. -/
structure Fine (p : Pattern X Y) where
  Q : Type
  [alpha : Alphabet Q]
  [group : AddCommGroup Q]
  e : X ≃ Q × p.R
  chart : GoodChart e
  over : chart.incl = p.good_left.incl.comp p.good_right.incl

attribute [instance] Fine.alpha Fine.group

end

class Claims : Prop where
  ray [Digit] {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) {A : Arena} (x : A X) (t : NNReal) :
    let r := A.readRay (fun z => (e z).1)
    r t = run e.symm (A.anchor Q t ⊠ A.anchor K 0) ∧
    r 0 = A.anchor X 0 ∧ r.speed = √(width Q) ∧
    r.bus x = -A.length (gradeQ e x)
  bounds [Digit] {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) {A : Arena} (x : A X) {t : ℝ} (ht : 0 < t) :
    let err := (probe e x t ^ 2 - t ^ 2 * width Q) / (2*t) + A.length (gradeQ e x)
    0 ≤ err ∧ err ≤ dist x (A.anchor X 0) ^ 2 / (2*t)
  cold [Digit] {X : Type} [AddCommGroup X] [Alphabet X]
    {A : Arena} {x : A X} {T : ℝ} (hx : Caps 0 T x) :
    dist x (A.anchor X 0) ^ 2 ≤ T ^ 2 * width X
  finer [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X]
    (p : Pattern X Y) : Nonempty (Fine p)
  error [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X] [Alphabet Y]
    (p : Pattern X Y) (f : Fine p) {A : Arena} {x : A X} {T : ℝ} (hx : Caps 0 T x) :
    |A.length (p.eval x) - (A.length (gradeQ f.e x) - A.length (gradeQ p.left x))| ≤ 2 * D x x
  modulus (T C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ δ, 0 < δ ∧
      ∀ [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X] [Alphabet Y]
        (p : Pattern X Y) (f : Fine p)
        {L : ℝ}, 0 < L → width X ≤ C * L →
      ∀ {A B : Arena} {x : A X} {x' : B X},
        Caps 0 T x → Caps 0 T x' → D x x ≤ δ * L → D x' x' ≤ δ * L →
        |probe f.e x t - probe f.e x' t| ≤ δ * √L →
        |probe p.left x t - probe p.left x' t| ≤ δ * √L →
        |A.length (p.eval x) - B.length (p.eval x')| ≤ ε * L

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitLength
