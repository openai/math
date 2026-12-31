module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.PNT.Sharp

/-!
# Comparing uniform time bands: balance law interface

In a unit-exponent prime comparison, normalizing by the product of the
two chosen uniform masses gives lens marginals close to the two slot
marginals (PNT). In a single-prime comparison with intervals nearly
translated, similar with a different normalization (no PNT).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

variable {K : Sky} {S : Static}

namespace Band

/-- Time gap (high minus low). -/
def gap (s : Side) (b c : Band) : ℝ :=
  match s with
  | .low => c.t - b.t
  | .high => b.t - c.t

@[simp] theorem gap_flip (s : Side) (b c : Band) : gap s.flip b c = gap s c b := by
  cases s <;> rfl

/-- Lateral coupling at a band. This allows one to frame-bound
a Haar mean by simultaneous estimates for a rotated basis of labels. -/
def Couples (D : District K) (X : Shape K) : Prop :=
  ∀ {ι : Type} [Fintype ι] (Y : ι → Shape K), X.Partition Y →
    ∀ {σ : Type} [Fintype σ] (g : σ → K.G) (score : σ → ι → ℝ), (∀ j, g j ∈ D.H) →
    ∃ (z : K.Z) (i : σ → ι), z.2 ∈ D.H ∧
      (∀ j, 0 < (Y (i j)).mass ∧ (Y (i j)).thick (z * (1,g j)) ≠ 0) ∧
      ∑ j, ∑ a, X.weights Y a * score j a ≤ ∑ j, score j (i j)

end Band

def delay (d : Shot) : ℝ := d.j * log d.p.val

/-- Weight of one prime (power). -/
def omega (d : Shot) : ℝ := log d.p.val / exp (delay d)

theorem omega_pos (d : Shot) : 0 < omega d := by
  refine div_pos (log_pos ?_) (exp_pos _)
  exact_mod_cast d.p.property.one_lt

@[simp] theorem delay_flip (d : Shot) : delay d.flip = delay d := rfl
@[simp] theorem omega_flip (d : Shot) : omega d.flip = omega d := rfl

def shot (s : Side) (p : Nat.Primes) : Shot := ⟨p, 1, s⟩

@[simp] theorem delay_shot (s : Side) (p : Nat.Primes) :
    delay (shot s p) = log p.val := by simp [delay, shot]

@[simp] theorem omega_shot (s : Side) (p : Nat.Primes) :
    omega (shot s p) = log p.val / p.val := by
  simp [omega, exp_log (by exact_mod_cast p.property.pos : 0 < (p.val:ℝ)), shot, delay]

def spray (s : Side) (P : Finset Nat.Primes) : P → Shot := fun p => shot s p

/-- The chosen primes are good and include *all* primes in a relevant band. -/
structure Covers (K : Sky) (P : Finset Nat.Primes) (t : ℝ) : Prop where
  good : ∀ p ∈ P, K.good p
  all : ∀ p : Nat.Primes, log p.val ∈ Set.Icc (t-1) (t+1) → p ∈ P

theorem Covers.spray {P : Finset Nat.Primes} {t : ℝ} (h : Covers K P t) (s : Side) :
    Shot.Spray (spray s P) K :=
  ⟨fun p => ⟨h.good _ p.property, Nat.zero_lt_one⟩, Subtype.val_injective⟩

/-- Two lens marginals, bounded increase and total lower bound, in units
`den`. -/
structure Balanced (F : Surface K S) {ι : Type} [Fintype ι] (D : ι → Shot)
    (X Y : Shape K) (den ε : ℝ) : Prop where
  total : 1 - ε ≤ ∑ i, (D i).area X Y / den
  left {A} {x y : (F.slot X).Cut A} (h : x ≤ y) :
    ∑ i, (D i).area X Y / den *
      (rk ((F.left (D i) X Y).cut y) - rk ((F.left (D i) X Y).cut x))
      ≤ (1 + ε) * (rk y - rk x)
  right {A} {x y : (F.slot Y).Cut A} (h : x ≤ y) :
    ∑ i, (D i).area X Y / den *
      (rk ((F.right (D i) X Y).cut y) - rk ((F.right (D i) X Y).cut x))
      ≤ (1 + ε) * (rk y - rk x)

/-- Witness for a positive-area lens: displacing supports, in the low-to-high
ordering. -/
def Joins (K : Sky) (d : Shot) (x y : K.Z) : Prop :=
  match d.start with
  | .low => ∃ k, x * K.disp d.p d.j k = y
  | .high => ∃ k, y * K.disp d.p d.j k = x

namespace Band

/-- Normalizing denominator for a single lens, equal widths convention. -/
def singleDen (D : District K) (d : Shot) (b c : Band) : ℝ := D.factor * b.m * c.m * omega d / c.w

/-- Balance kit: scalar estimates at fixed prime or on the big gap pool. -/
structure Law (C : ℝ) (D : District K) (F : Surface K S) : Prop where
  mass {b : Band} (hb : b.Good) (s : Side) : (b.shape D s).mass = b.m
  other {b : Band} (hb : b.Good) (s : Side) :
    (b.shape D s).otherMass ≤ 2 * b.other s
  coupled {b : Band} (hb : b.Good) (s : Side) : Couples D (b.shape D s)
  witness (d : Shot) (X Y : Shape K) (h : 0 < d.area X Y) :
    ∃ x y, X.thick x ≠ 0 ∧ Y.thick y ≠ 0 ∧ Joins K d x y
  area_le (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
      {d : Shot} (hs : d.start = s) :
    d.area (b.shape D s) (c.shape D s.flip) ≤ singleDen D d b c
  rate (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
      {d : Shot} (hd : d.Valid K) (hs : d.start = s) :
    let X := b.shape D s
    let Y := c.shape D s.flip
    ∀ {A} {x y : (F.slot X).Cut A}, x ≤ y →
      (d.area X Y / singleDen D d b c) *
      (rk ((F.left d X Y).cut y) - rk ((F.left d X Y).cut x))
      ≤ (rk y - rk x)
  matched (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
      {d : Shot} (hd : d.Valid K) (hs : d.start = s) (hplus : (K.frob d.p) ^ d.j ∈ D.H)
      (hw : b.w = c.w) :
    Balanced F (fun _ : Unit => d) (b.shape D s) (c.shape D s.flip)
      (singleDen D d b c) (|gap s b c - delay d| / b.w)
  pooled (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
      (P : Finset Nat.Primes) (h : Covers K P (gap s b c)) (hC : C ≤ gap s b c) :
    Balanced F (spray s P) (b.shape D s) (c.shape D s.flip)
      (b.m * c.m) (exp (-(gap s b c) / 3) / (b.w * c.w))

/-- Split prime law at this level. -/
def PrimeLaw (B : ℝ) (D : District K) : Prop :=
  PNT.Sharp PNT.primes ({p | K.good p ∧ K.frob p ∈ D.H}.indicator (fun _ => (1 : ℝ))) D.factor⁻¹ B

/-- Uniform threshold for the pooled estimates, valid in any surface
at any level with a common PNT estimate on split primes. -/
def Theorem : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ {K : Sky} {S : Static} (D : District K) (F : Surface K S),
    PrimeLaw B D → F.Sound → Law C D F

end Band

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
