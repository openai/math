module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gig
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Bows
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Delivery

/-!
# A paid broadcast

Relate an ordinary wallet to the sales packing office. All fees in the
room have a two-way receipt; the rectangle products carry bill splits.

As everywhere on the Epic seam we are on microscopic scales here:
the gear, the cash transactions and the sales aerial measure height
in the same units.

The target property `Solos` below only needs one concatenation,
but the same broadcast is used for joint applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands

open Filter Mirror Custodian Crystal
open scoped Ac

universe u

def pilot (T : Set Tolerance) (e : ℝ) : Tolerance := by
  classical
  exact if h : ∃ t ∈ T, t.ε ≤ e/4 then h.choose else ⟨1, 1, 1, one_pos, one_pos⟩

theorem pilot_spec {T : Set Tolerance} (g : Tunes T) {e : ℝ} (h : 0 < e) :
    pilot T e ∈ T ∧ (pilot T e).ε ≤ e/4 := by
  classical
  have ex := g (e/4) (by positivity)
  rw [pilot, dite_eq_left ex]
  exact ex.choose_spec

/-- A positive temperature function of dimension and tolerance menu. -/
def temp (d : ℕ) (T : Set Tolerance) (e : ℝ) : ℝ :=
  min (e/2) (Hum.allowance (max d 1) (pilot T e) e * e / 4)

theorem temp_pos (d : ℕ) (T : Set Tolerance) : Dimmer (temp d T) := by
  intro e h
  exact lt_min (by positivity)
    (div_pos (mul_pos (Hum.allowance_pos (by omega) _ h) h) (by positivity))

theorem temp_bounds {d : ℕ} (h : 0 < d) (T : Set Tolerance) (e : ℝ) :
    temp d T e ≤ e/2 ∧ temp d T e ≤ Hum.allowance d (pilot T e) e * e / 4 := by
  rw [temp, max_eq_left h]
  exact ⟨min_le_left .., min_le_right ..⟩

section

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {M : Type u}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}

def slit (X : Aerial C) (v : Viewport U) (g : I → Gear) (i : I) :
    Mor (win (g i).c.W (X.bundle i)) (X.bus v i) :=
  if h : (g i).c.W ≤ v.W i then up (X.bundle i) h else 0

section
variable (O : BoxOffice C r v) (W : Wallet U g M b)
  (Z : Finset ℕ) (ok : Badges → Prop) (pic : O.Still M)

structure Transmitter where
  sigma (A) : ok A → r.s0.sigma A = 1
  width (i) : v.width i = 1
  fits : ∀ᶠ i in U.f, (g i).c.W ≤ v.W i
  fast (A) : ok A → ∀ j : Z, ∃ f, r.Fast U A j f
  fiscal (A) : ok A → ∃ n, (W A).Fiscal n
  scale (A) : ok A → ∀ i, ((W A).crate.stall i).width = 1
  clef (i) : Tone.Clef (g i) (C i)
  tuner (A) (a : ok A) (i) : Tone.Tuner (clef i) ((W A).amb i) ((O.aerial A).bundle i)
  split (A) : ok A → ∀ᶠ i in U.f, ∃ s, s ≫ₐ (W A).send i = aid _
  meter (A) (a : ok A) : ∀ᶠ i in U.f,
    (W A).money.unit i = (O.aerial A).unit i * len _ (win 1 (tuner A a i).pad)
  receipt (A) (a : ok A) {f} : (W A).crate.Room f →
    ∃ E, ∃ R : ∀ i, Sb (win (g i).c.W ((O.aerial A).bundle i)),
      (W A).crate.Full f E ∧
      ((O.aerial A).sound v).Shows (fun i => (slit (O.aerial A) v g i).push (R i))
        (pic A f) ∧ ∀ᶠ i in U.f, (tuner A a i).sp (R i) = E i
  link {X Y L} (a : ok X) (h : ok Y) (c : ok L) (e : CatWords X Y L) :
    ∃ p, (W X).Blend (W Y) (W L) (b.mul X Y L) p ∧
      ∃ φ : ∀ i, IsoA (tuner L c i).pad ((tuner X a i).pad ⊗ₒ (tuner Y h i).pad),
        ∀ᶠ i in U.f, (tuner X a i).Matches (tuner Y h i) (tuner L c i)
        (p i) ((O.split e).send i) (φ i)

def Broadcast : Prop :=
  Nonempty (Transmitter O W Z ok pic)

local notation "n" => Fintype.card (S.Pegboard Z)

def Solos : Prop :=
  0 < n →
    ∀ {T act q times}, Tunes T → O.Gig Z T ok act pic q times →
    ∀ {X Y L} {a f A m N h}, CatWords X Y L →
      BoxOffice.Dominates r U Z X L →
      q.plays X a A → q.plays Y f m → q.plays L (a+f) N →
      m ≤ A → 0 < h → times h →
      (W X).crate.Room (a+h • act) →
      (W Y).crate.Room (f+h • act) →
      (W L).crate.Room (a+f+h • act) →
      (W X).Bows (W Y) (W L) (b.mul X Y L) n
        a (a+h • act) f (f+h • act) (a+f+h • act)
        h (A/m) (q.budget * Hum.vol n m) (temp n T)

end

end

class BroadcastKit : Prop where
  solos [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {g : I → Gear}
      {b : Books g} {M : Type u}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
      [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
      [∀ i, Subsingleton (Eval (C i))]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}
    {O : BoxOffice C r v} {W : Wallet U g M b}
    {Z : Finset ℕ} {ok : Badges → Prop} {pic : O.Still M} :
    Broadcast O W Z ok pic → Solos O W Z ok pic

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
