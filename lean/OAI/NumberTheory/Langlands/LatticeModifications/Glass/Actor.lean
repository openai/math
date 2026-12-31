module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.PearlCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Grant

/-!
# A ray network:
labels called passes, items along rays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

namespace Role

variable (X : Role U r) (b : Audio f C P v)

def buck (i) := X.cash b 0 i
def cent (i) := (X.real b).mass i

lemma buck_pos (i) : 0 < X.buck b i := cash_pos ..
lemma cent_pos (i) : 0 < X.cent b i := Capsule.mass_pos ..

lemma cent_grid (i) : X.cent b i * X.grid f i = X.buck b i := by
  rw [buck, cash_eq, play_zero, cent]

abbrev Tile (i) := Sb ((X.aerial b).bus v i)

/-- Assignment per ticket. -/
abbrev Tag (N : Plinth r.v k) := ∀ i : I, Pass N i → X.Tile b i

variable {X}

end Role

abbrev Distance (S : FieldSetup F) (I : Type*) := I → S.clock.Osc → ℝ

def Cube (r : Station I l y) (A : Badges) (i) (d : Badge → Offset S.n F) :=
  ∀ a ∈ A, d a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)

def OnRim (r : Station I l y) (A : Badges) (a : Badge) (i) (d : Badge → Offset S.n F) :=
  Rim r A i d ∧ d a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)

namespace Role

variable (X : Role U r) (b : Audio f C P v)
    (e : Plays X.A k) (s : Tint) (h : ℝ) {i : I}

/-- Item with offsets within the array on a ray. -/
def bead (m : Pass N i) (x : ((r.v i).quake k).Pair) (d : Badge → Offset S.n F) : X.Tile b i :=
  (X.play b s).item v i (m.sock e x d) h

def dotsAt (m : Pass N i) (x : ((r.v i).quake k).Pair) : Set (X.Tile b i) :=
  bead X b e s h m x '' {d | Cube r X.A i d}

def dotsIn (m : Pass N i) (ray : Distance S I) : Set (X.Tile b i) :=
  ⋃ x ∈ m.band (ray i), dotsAt X b e s h m x

variable {h}

/-- Eventually on tier-n passes, uniformly in pass. -/
abbrev On (N : Plinth r.v k) (U : UFrame I) (n : ℕ) (p : ∀ i : I, Pass N i → Prop) :=
  ∀ᶠ i in U.f, ∀ m, m.Tier n → p i m

lemma bead_rate (hh : 0 ≤ h) :
    ∃ d ≥ (1 : ℝ), ∀ᶠ i in U.f, ∀ m : Pass N i, ∀ x c,
      AtRate (v.width i * h) (d * X.cent b i) (X.bead b e s h m x c) := by
  obtain ⟨d, hd⟩ := (X.play_valid b s).cut_le
  refine ⟨max 1 (d * X.factor s), le_max_left .., ?_⟩
  filter_upwards [hd, v.wide h] with i hi hw
  intro m x c
  apply (tail_atRate (mul_nonneg (v.width_pos i).le hh) hw le_rfl _).mono le_rfl
  refine (hi _).trans ?_
  rw [X.mass_eq, mul_comm _ (X.factor s), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (X.cent_pos b i).le

variable {X b s}

/-- Earn a tag at a horizon: generate it locally, with fees at that horizon,
from jobs in the band. -/
def Earns (s : Tint) (h : ℝ) (n : ℕ) (ray : Distance S I) (T : X.Tag b N) :=
  ∀ ε > 0, ∃ δ > 0, On N U n fun i m =>
    Grant (v.width i * h) (v.width i) (X.dotsIn b e s h m ray)
      (X.cent b i) (X.buck b i) (T i m) δ ε

/-- Can be generated at every position of the band. -/
def Offered (s : Tint) (h : ℝ) (n : ℕ) (ray : Distance S I) (T : X.Tag b N) :=
  ∀ ε > 0, ∃ δ > 0, On N U n fun i m =>
    ∀ x ∈ m.band (ray i), Grant (v.width i * h) (v.width i) (X.dotsAt b e s h m x)
      (X.cent b i) (X.buck b i) (T i m) δ ε

def CoveredRate (h : ℝ) (n : ℕ) (T : X.Tag b N) :=
  ∃ d ≥ (1 : ℝ), On N U n fun i m => AtRate (v.width i * h) (d * X.buck b i) (T i m)

def Nearer (n : ℕ) (T T' : X.Tag b N) :=
  ∀ ε > 0, On N U n fun i m => gap (T i m) (T' i m) ≤ ε * (v.width i * X.buck b i)

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
