module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryAPI

/-!
# Reading via product masters

Package properties of the finite precursors of stack ramp readings. See
also `Ancestry` and `Recovery`.

A finite box contributing to a band ramp is assembled over pieces
of the folded slope shell. Over a piece it comes from a test on values
in the letter ring, namely the greatest request (within the available
windows, the Wet condition here) that only reads modulo the product
of the corresponding letters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product

open ArithmeticGeometry.Langlands

open EN MT Thick Analysis.Langlands.Square _root_.NumberField _root_.MeasureTheory AddGroup Mesh

/-- The test only sees values modulo x: whenever two probed values
agree modulo x, one is read iff the other is. -/
def Modulo {G : Geo finiteKit} {D : Type} [CommRing D] (P : Vox G D) (x : D) : Prop :=
  ∀ {A : Lab finiteKit} (q : State G A)
    {X : Type} [AddCommGroup X] [FG X] (i : X →+ D) (f : A → X)
    {Y : Type} [AddCommGroup Y] [FG Y] (j : Y →+ D) (g : A → Y),
    (∀ a, x ∣ i (f a) - j (g a)) →
    ((P.run i).Reads q f ↔ (P.run j).Reads q g)

/-- Piece of the slope shell occupied by the specified multiset. -/
def fiber (p : ℕ) {K : GField} (J : Band K.G) (n : ℕ) (w : Tags K.G) :=
  shell p ∩ (stamp p J n) ⁻¹' {w}

section
variable {p : ℕ} [Fact p.Prime] {B : Bank} {O : Optic B p .base}
  (R : Reed O)

section
variable {K : GField} (σ : K →+* Cp p)

/-- The master reading on one piece of the folded ramp. -/
def master (J : Band K.G) (n : ℕ) (t : ℝ) (w : Tags K.G) :=
  R.slot K (Slots.plate (fiber p J n w) Set.univ t) (word σ w 0)

open Classical in
structure Masters : Prop where
  equation (a : Tag K.G) (x : AinfOrder p K) :
    letter σ a ∣ x ↔ AinfOrder.eval p (twistEmb σ a.2) (-a.1) x = 0
  count (J : Band K.G) (n) {s} (hs : s ∈ shell p) (a : Tag K.G) :
    (stamp p J n s).count a = if (rise p s a.1, a.2) ∈ J then n else 0
  piece (J : Band K.G) (n) (t : ℝ) (ht : 0 ≤ t) (w : Tags K.G) :
    let f := Slots.plate (fiber p J n w) Set.univ t
    let Q := master R σ J n t w
    let m := Reed.mic p K
    Frame f ∧
      IsGreatest {P | Vox.Wet (R.level K f) P ∧ Modulo P (word σ w 0)} Q ∧
      IsGreatest {P | Vox.Wet (R.level K f) P ∧ word σ w 0 • P = ⊥} Q ∧
      Q.Seen m ∧
      (Q.run m).len = w.card * (t * volume.real (fiber p J n w))
  test {A : Lab finiteKit} (q : State B.geo A) (f : A → 𝓞 K)
      (J : Band K.G) (n : ℕ) (h : ℝ) :
    ((R.compose σ).ramp J Set.univ n h).Reads q f ↔
      ∀ i, i < n → ∀ w ∈ (stamp p J (i + 1)).range,
        ((master R σ J (i + 1) (Slots.slope n h i) w).run (Reed.mic p K)).Reads q f

end

/-- The pilot witnesses exist for arbitrarily late shifts. Compare
`Reed.pilot`. -/
def Pilots : Prop :=
  ∀ (n) {f} (_ : Frame f) {X : Type} [AddCommGroup X] [FG X]
    (i : X →+ AinfC p) (k : ℕ),
    ∃ (j : ℤ) (A : Sample p 1) (r : X →+ MT.Stack p n A),
      let g := MT.slide (j * Real.log p) f
      (k : ℤ) ≤ j ∧ WFit .base A n g ∧
      (∀ x l, A.embed ((r x).coeff l) = Ball.proj p 1
          (Tilt.sharpInt ((AG.pfrobEquiv _ p ^ (-j)) ((i x).coeff l)))) ∧
      (R.tone n f).run i = Echo.test r (O.stack A n g)

end

def Echoes (G : Geo finiteKit) : Prop :=
  Echo.API G ∧
  ∀ {D : Type} [AddCommGroup D] (P : Echo G D),
    (P.len = 0 ↔ P = ⊥)

/-- Finite ramps in a stock come from masters with the product property. -/
def Result : Prop :=
  ∀ {P : GField} {S : Stock P} {ds : S.JetSeq} (_ : S.WithJets ds)
    (v) (j) (hj : v ∈ S.s j),
    let C := (S.shop j).input v hj
    (makeBank C).OK ∧ OpticalLaw C (makeOptic C) ∧
    Echoes (S.loc v j) ∧
    ∃ R : Reed (makeOptic C), ds v j = R.jets ∧ Pilots R ∧
      ∀ {K : GField} (σ : K →+* Cp v.p), Masters R σ

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
