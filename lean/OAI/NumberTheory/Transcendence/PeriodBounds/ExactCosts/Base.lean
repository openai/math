module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Move

/-!
## Interface: exact prices and gap certificates

We use the PeriodRelations tensor/Layout language; compare `ThermalPrice.Move`. Natural logs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- A tight conic profile over ℂ serves as a proxy for the exact
price over K. Read via the embedding `incl`. -/
structure ConicProfile (K : Type) [Field K] where
  z : Profile
  incl : K →+* ℂ
  tight : z.Tight
  conic : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic z

variable {X K : Type} [Field K]

def ConicProfile.ρ (B : ConicProfile K) (L : Layout Plane X) (x : X → K) : ℝ :=
  B.z.ρ L (B.incl ∘ x)

def ConicProfile.log (B : ConicProfile K) (L : Layout Plane X) (x : X → K) : ℝ :=
  ice B.z L (B.incl ∘ x)

/-- Read local data departing in one direction. -/
structure Band (L : Layout Plane X) (d : ℕ) where
  I : Type
  [fin : Fintype I]
  src : I → Plane
  A : I → Type
  [letters (i : I) : Fintype (A i)]
  card : ∏ i, Fintype.card (A i) = d
  msg : ∀ i, X → A i
  reads (i : I) : L.At (src i) (msg i)

attribute [instance] Band.fin Band.letters

/-- Covers the movement of designated legs (read each leg). -/
def Spread (L N : Layout Plane X) (g : ℝ) (d : ℕ) : Prop :=
  ∃ (u : Plane) (l r : Band L d), ‖u‖ = g ∧
    ∀ s x y, L.rel s x y →
      (∀ i, l.src i - u = s → l.msg i x = l.msg i y) →
      (∀ i, r.src i + u = s → r.msg i x = r.msg i y) →
      N.rel s x y

def ConicProfile.margin (B : ConicProfile K) (L N : Layout Plane X) (x : X → K) (g : ℝ) (d : ℕ) : ℝ :=
  B.log L x + 2*g*Real.log d - B.log N x

variable {L N : Layout Plane X} {d : ℕ} {g : ℝ}

def Band.map (l : Band L d) (f : Plane → Plane) : Band (L.map f) d where
  I := l.I
  src := f ∘ l.src
  A := l.A
  card := l.card
  msg := l.msg
  reads i := (l.reads i).map f

lemma Spread.smul (h : Spread L N g d) {a : ℝ} (ha : 0 ≤ a) :
    Spread (L.map (a • ·)) (N.map (a • ·)) (a*g) d := by
  obtain ⟨u,l,r,hu,h⟩ := h
  refine ⟨a • u, l.map _, r.map _, by simp [norm_smul, hu, abs_of_nonneg ha], ?_⟩
  intro s x y h1 h2 h3 t et
  exact h t _ _ (h1 t et)
    (fun i e => h2 i (by simpa [Band.map, ← smul_sub, e] using et))
    (fun i e => h3 i (by simpa [Band.map, ← smul_add, e] using et))

namespace ConicProfile
variable [Finite X] [Nonempty X] (B : ConicProfile K) (L : Layout Plane X)

lemma nn (x) : 0 ≤ B.ρ L x := B.z.nonneg ..

lemma pos {x} (hx : x ≠ 0) : 0 < B.ρ L x := by
  refine lt_of_lt_of_le zero_lt_one (B.z.one_le _ ?_)
  exact fun h => hx (funext fun i => B.incl.injective (by simpa using congrFun h i))

lemma zero : B.ρ L 0 = 0 := by simp [ρ,Profile.zero]

lemma log_smul {a : ℝ} (ha : 0 ≤ a) (x) :
    B.log (L.map (a • ·)) x = a * B.log L x := by
  suffices B.log (L.map (a • ·)) x / Real.log 2 = a * (B.log L x / Real.log 2) from
    (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp (this.trans (mul_div_assoc ..).symm)
  simpa [log,ice,Profile.log, Real.logb, Layout.map_id] using OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.log_smul B.conic L (B.incl ∘ x) id ha

lemma ρ_smul {a : ℝ} (ha : 0 < a) (x) :
    B.ρ (L.map (a • ·)) x = B.ρ L x ^ a := by
  by_cases h : x = 0
  · simp [h,zero,Real.zero_rpow ha.ne']
  rw [Real.rpow_def_of_pos (B.pos _ h), mul_comm _ a]
  exact (Real.exp_log (B.pos _ h)).symm.trans (congrArg _ (B.log_smul _ ha.le _))

end ConicProfile

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
