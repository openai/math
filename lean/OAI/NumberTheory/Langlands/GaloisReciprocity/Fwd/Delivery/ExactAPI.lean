module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Bill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Samples.Certify
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet

/-!
# Icon delivery

Interface from calibrated velocities to marker readings on the final tape.
An *icon* here is a velocity (unit Gaussian score) for every slot or window,
with billed and travelling levels. We assume marker approximants of the form

  k · first icon + k · second icon

converging to required scores in Gaussian representations (see `Samples.TimeFrame`).
All local marker calculations can then take place in the tape.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory
open scoped Topology ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} (t : ETape P L)

/-- One score at each site. Wet sites allow reading at a specified pitch `j`. -/
structure Icon where
  dry : ∀ w B, Score2 (Cell t w B)
  wet : ∀ w B p a b, ℤ → Score2 (Bay t w B p a b)

/-- Window translation data actually used. -/
structure Ferry where
  move : ∀ w p a b c d, Win t w p a b → Win t w p c d

variable {t} (U : Set Nat.Primes)

/-- Rank-preserving lattice hom with specialization compatibility. -/
structure Ferry.Valid (f : Ferry t) : Prop where
  ok (w p a b c d) (hw : 0 < w) (hp : p ∈ U) (hab : a < b) (he : d - c = b - a) :
    let m := f.move w p a b c d
    (∀ x, rk (m x) = rk x) ∧
    (∀ x y, m (x ⊓ y) = m x ⊓ m y) ∧
    (∀ x y, m (x ⊔ y) = m x ⊔ m y) ∧
    (∀ x, m (P.sp p a b (t.T w) x) = P.sp p c d (t.T w) x)

structure Levels (t : ETape P L) where
  dry : ∀ w, Box L → (t.T w).Cut
  wet : ∀ w, Box L → ∀ p a b, ℤ → Win t w p a b

/-- Lattice inclusion properties. -/
structure Travels (f : Ferry t) (x : Levels t) : Prop where
  larger {w} {B C : Box L} : B.mass < w → C.mass < w → B ≤ C →
    x.dry w B ≤ x.dry w C
  radix (p) {u w} {B : Box L} : B.mass < u → u ≤ w →
    (t.radTG p u w).push (x.dry w B) ≤ x.dry u B
  lens {w} {B C : Box L} {p r j} : B.mass < w → C.mass < w → p ∈ U → Lens p j B C r →
    x.wet w B p 0 r j ≤ x.wet w C p 0 r 0
  slide {w} {B : Box L} {p a b c d} : B.mass < w → p ∈ U → a < b → c < d → a ≤ c → b ≤ d →
    ((P.place p).slide a b c d (t.T w).obj).push (x.wet w B p a b 0) ≤
      x.wet w B p c d 0
  move {w} {B : Box L} {p a b c d} : B.mass < w → p ∈ U → a < b → d - c = b - a →
    f.move w p a b c d (x.wet w B p a b 0) ≤ x.wet w B p c d 0

namespace Icon

/-- Generic and own local pair. -/
def twin (x : Icon t) : Twin t := ⟨x.dry, fun w B p a b => x.wet w B p a b 0⟩

/-- Level, in ambient cuts. -/
def ge (x : Icon t) (s : ℝ) : Levels t :=
  ⟨fun w B => ((x.dry w B).ge s).val,
    fun w B p a b j => ((x.wet w B p a b j).ge s).val⟩

structure Valid (f : Ferry t) (x : Icon t) : Prop where
  twin : x.twin.Valid U
  wet (w : ℝ) (B : Box L) (p a b j) : B.mass < w → p ∈ U → a < b →
    (x.wet w B p a b j).law = gaussianReal 0 1
  travels (s) : Travels U f (x.ge s)

end Icon

open Samples

variable (t)

/-- `icons i b r` chooses two icons toward approximating coordinate `i`, sign `b`. -/
structure Kit where
  ferry : Ferry t
  icons : ℕ × Bool → Bool → ℝ → Bool → Icon t

variable {t}

section
variable {A M : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]

def Targets (k : Kit t) (read : Icon t → Score2 A) {s}
    (F : TimeFrame A M s) (v : M) : Prop :=
  ∀ (i : ℕ × Bool), i.1 ∈ s → ∀ b r, 0 < r →
    dist (F.eval v (((sign b : ℂ) * conj (phase i.2)) • F.basis i.1))
      ((read (k.icons i b r false)).scale r + (read (k.icons i b r true)).scale r)
        ≤ 2/r

end

structure Kit.Valid (K : Packet) (k : Kit t) : Prop where
  ferry : k.ferry.Valid K.sig.good
  icons (i b r c) : 0 < r → (k.icons i b r c).Valid K.sig.good k.ferry
  dry (w) (B : Box L) : B.mass < w → ∀ s,
    ∃ F : TimeFrame (Cell t w B) ℂ s,
      Targets k (fun x => x.dry w B) F 1
  wet (w) (B : Box L) (p a b) :
    B.mass < w → p ∈ K.sig.good → a < b → ∀ s,
    ∃ F : TimeFrame (Bay t w B p a b) (K.V p) s,
      ∀ j, Targets k (fun x => x.wet w B p a b j) F (K.v p j)

class DeliveryAPI : Prop where
  deliver {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L} :
    t.Valid → t.mult = 1 → ∀ {K : Packet}, K.Valid →
      ∀ {k : Kit t}, k.Valid K → HasSamples P K.sig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
