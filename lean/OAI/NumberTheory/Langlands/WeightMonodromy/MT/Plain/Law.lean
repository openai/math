module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pilot

/-!
# Interface between ordinary and stacked windows

These are window properties at precision n and the basic product rule for
a blade. Richer product rules and Frobenius in W5 will be recovered for the
ordinary windows too via stacked windows of length one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open ArithmeticGeometry.Langlands

open Analysis.Langlands.Square EN

variable {p : ℕ} [Fact p.Prime]

structure SetUp (B : Bank) (p : ℕ) [Fact p.Prime] where
  w {n} (A : Sample p n) : Image → Probe B A

variable {B : Bank}

structure Law (P : SetUp B p) (m : Mode) : Prop where
  glass {n} (A : Sample p n) : Glass B 1 (OFit m A) (P.w A)
  pull {n j} (h : j ≤ n) (A : Sample p n) (D : Sample p j)
    (w : A →+ D) (c : Whole p)
    (hw : ∀ x, D.embed (w x) = Ball.proj p j c * Ball.reduce p h (A.embed x))
    {d} (hd : Depth p c d)
    {f} (hf : OFit m A f) (hg : OFit m D f) :
    Pulls (P.w A (spend m p d f)) (P.w D f) w

structure BaseLaw (P : SetUp B p) : Prop extends Law P .base where
  product {n} (A : Sample p n) {R u M s t}
    (hs : Permit R u M (Nat.card A.residue) s)
    (ht : Permit R u M (Nat.card A.residue) t)
    (h : M * R ≤ depthBudget p n) :
    let Q := fun i => P.w A (blade R u i)
    Sees (Q (s+t)) ((Q s).state ⊗ₑ (Q t).state) (fun x => (x.1 : A) * x.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain
