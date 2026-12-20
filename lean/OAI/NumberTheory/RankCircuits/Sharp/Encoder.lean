module

public import OAI.NumberTheory.RankCircuits.Sharp.Batch
public import OAI.NumberTheory.RankCircuits.Analytic.Marker

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open DeskTheory Real Module NumberField Filter
open Flow (Test)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
         {S : Scene} {P : Setup F S}
         {α β N : Type}

/-- Desk upgrade at a cost, transparent for vanishing. -/
structure Upgrade (x : Desk P α) (y : Desk P β) (prev : β → α) (cost : ℝ) : Prop where
  dom : y.Dom prev x id
  carry : x.Carries id y prev
  liquid (t : Ticket F α) : y.liquid (fun σ ↦ (t σ).pull prev) ≤ x.liquid t
  loss : x.e - y.e ≤ cost
  clear {γ : Type} (z : Desk P γ) (f : γ → β) :
    y.Carries id z f → z.Vanish (prev ∘ f) → z.Vanish f

/-- Hartley cube of side exp(w). -/
def Cube (w : ℝ) (y : 𝓞 K) : Prop :=
  ∀ σ : Arch K, |har σ y| ≤ exp w / 2

/-- Size parameters. L dyadic, m the order, a a characteristic low
frequency. A low band b has high companion b×L. -/
structure Scale (m L : ℕ) (a : ℝ) : Prop where
  pos : 0 < m
  dyadic : ∃ k : ℕ, L = 2^k
  lower : m ≤ L
  upper : L ≤ 2*m
  freq : 0 < a

structure Fit (a : ℝ) (b : Band) : Prop where
  lower : a/2 ≤ b.a
  upper : b.b ≤ 2*a
  ratio : b.b ≤ (17/10)*b.a

/-- Cold read of Y after test t (+ arbitrary additional reads) is free,
also on further specializations. -/
def Free {A : Type} (y : Desk P β) (t : Exact β) (Y : β → A) (d : ℝ) : Prop :=
  ∀ {γ : Type} (z : Desk P γ) (f : γ → β), y.Carries id z f →
    ∀ u : Exact γ, t.pull f ≤ u →
      z.ctx.Q none 0 (u + Test.exact d (Y ∘ f)) ≤ z.ctx.Q none 0 u

/-- High-price parameter. -/
def rate (m L : ℕ) (a : ℝ) (b : Band) : ℝ :=
  (m / (L : ℝ)) * (a * b.mu)

/-! ## Seed -/

def SeedGate (P : Setup F S) (ι : K →+* F) (D : ℝ) : Prop :=
  ∀ (m L : ℕ) (a : ℝ), Scale m L a →
    ∀ (b c : Band), Fit a b → Fit a c →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c.a + ε*a ≤ b.a → b.b + ε*a ≤ c.b →
        ∀ {α N : Type} [Fintype N] (x : Desk P α)
          (X R : α → N → Fin L → 𝓞 K),
          Function.Injective (fun s ↦ (X s, R s)) →
          (∀ l i, PowerTag ι c 1 x (fun s ↦ X s l i)) →
          ∀ w : ℝ, 0 ≤ w →
          (∀ s l i, Cube w (X s l i)) → (∀ s l i, Cube w (R s l i)) →
          ∃ (β : Type) (y : Desk P β) (prev : β → α) (Y : β → N → 𝓞 K),
            Upgrade x y prev (Fintype.card N * (L * ε)) ∧
            (∀ l, PowerTag ι (b.scale L) m y (fun s ↦ Y s l)) ∧
            (∀ s l, Cube (L*w + L * (D * log (2 * L / ε))) (Y s l)) ∧
            Free y
              (Test.exact (10 - a*c.mu) (X ∘ prev) + Test.exact 10 (R ∘ prev))
              Y (10 - (rate m L a c + ε)) ∧
            (∀ z : Desk P β, y.Carries id z id →
              z.Vanish ((X - R) ∘ prev) → z.Vanish Y → z.e = 0)


/-! ## Perturbation -/

/-- Anatomy of a perturbation-gate message per lane: product pieces,
each with two owner embeddings. -/
structure Owners (K : Type) [Field K] where
  J : Type
  [fin : Fintype J]
  owner : Arch K → J
  pair j : Nat.card {σ // owner σ = j} = 2
  M : Type
  [finite : Finite M]
  [ne : Nonempty M]
  Message : J → Type
  post : ∀ j, M → Message j
  equiv : Function.Bijective (fun y j ↦ post j y)

attribute [instance] Owners.fin Owners.finite Owners.ne

/-- Architecture (one lane). -/
structure Design (K : Type) [Field K] extends Owners K where
  /-- Log width to aim for. -/
  v : ℝ
  /-- Sensor index set. -/
  I : Type
  [finiteI : Fintype I]
  band : I → Band
  /-- Log noise RMS width. -/
  w : I → ℝ
  /-- Precision budget by archimedean coordinate. -/
  prec : I → Arch K → ℝ
  /-- Coupon depth, in scaled units. -/
  fee : ℝ
  center : I → M → 𝓞 K
  /-- Specialization target (possibly differing by a pad). -/
  goal : I → M → 𝓞 K
  /-- Protected sensors receive pad. -/
  pad : Finset I

attribute [instance] Design.finiteI

namespace Design
variable (d : Design K)

open scoped Classical in
/-- Remaining sensors. -/
def unpad := Finset.univ \ d.pad

/-- Guarantees on the roster. `soft` selects soft mode.
Constant C absolute; D may depend on field; B (also) on m, g, a. -/
structure Good (soft : Bool) (m L : ℕ) (a : ℝ) (b : Band) (g C D B : ℝ) : Prop where
  entropy :
    finrank ℚ K * (d.v - rdLog K / 2 - L * exp (-g)) - m*b.ell ≤
    log (Nat.card d.M) - ((∑ i ∈ d.unpad, (d.band i).ell) + d.pad.card * log 2)

  count : (Fintype.card d.I : ℝ) ≤ B
  hard (h : soft = false) :
    (Fintype.card d.I : ℝ) ≤ D * L * (g + log L)
  lower i : a / C ≤ (d.band i).a
  upper i : (d.band i).a ≤ C * a
  ratio i : (d.band i).b ≤ 2 * (d.band i).a
  gap i : 1 / B ≤ (d.band i).b - (d.band i).a
  lo i σ : 10 ≤ d.prec i σ
  hi i σ : d.prec i σ ≤ B
  symm i σ : d.prec i (star σ) = d.prec i σ
  errors :
    (∑ i, ∑ σ, exp (-d.prec i σ)) ≤ finrank ℚ K * L * exp (-g)

  fee_pos : 0 < d.fee
  fee_le : d.fee ≤ if soft then exp (-g) else C*g^2
  forecast i σ :
    Coupon.Forecast (d.band i) (d.w i) (d.prec i σ)
      (fun m ↦ σ (d.center i m)) (d.fee / a) (d.post (d.owner σ))
  tiny (h : soft = true) i σ s :
    ‖σ (d.center i s)‖ ≤ exp (d.w i - d.prec i σ)
  close i (σ : Arch K) s : ‖σ ((d.goal - d.center) i s)‖ ≤ 1

/-- Inputs to send at sensor depths. -/
def sends (a D : ℝ) (msg : α → N → d.M) (X : d.I → α → N → 𝓞 K) : Exact α :=
  Test.exact D msg + ∑ i, Test.exact (D - a * (d.band i).mu) (X i)

variable {d}

/-- Guarantees for gate outputs. -/
structure Runs [Fintype N] (ι : K →+* F)
    (soft : Bool) (m L : ℕ) (a : ℝ) (b : Band) (g C : ℝ)
    (x : Desk P α) (msg : α → N → d.M) (X : d.I → α → N → 𝓞 K)
    (y : Desk P β) (prev : β → α) (Y Z : β → N → 𝓞 K) : Prop where
  upgrade : Upgrade x y prev (Fintype.card N * (finrank ℚ K * L * exp (-g)))
  tag (l : N) : PowerTag ι (b.scale L) m y (fun s ↦ Y s l)
  size s l : Cube (d.v + L * if soft then C*g else exp (-g)) (Y s l)
  slim s l : Cube (d.v + L * exp (-g)) (Z s l)
  free (h : soft = true) :
    Free y ((d.sends a (C+10) msg X).pull prev) Y
      (C+10 - (rate m L a b + exp (-g)))
  specialize (z : Desk P β) (hz : y.Carries id z id)
      (gone : ∀ i, z.Vanish (fun s l ↦ X i (prev s) l - d.goal i (msg (prev s) l)))
      (installed : ∀ i ∈ d.pad, ∀ l : N,
        ∃ c : Band, 2*c.a < c.b ∧ PowerTag ι c 1 z (fun s ↦ d.goal i (msg (prev s) l))) :
    z.Vanish (Y-Z) ∧ (z.Vanish Z → z.e = 0)

/-- Executable on any desk carrying matching messages and sensor readings. -/
def Works (d : Design K) (P : Setup F S) (ι : K →+* F)
    (soft : Bool) (m L : ℕ) (a : ℝ) (b : Band) (g C : ℝ) : Prop :=
  ∀ {α N : Type} [Fintype N] (x : Desk P α) (msg : α → N → d.M)
    (X : d.I → α → N → 𝓞 K),
    Function.Injective (fun s ↦ (msg s, fun i ↦ X i s)) →
    (∀ i l, PowerTag ι (d.band i) 1 x (fun s ↦ X i s l)) →
    (∀ i s l (σ : Arch K),
      ‖σ (↑(X i s l - d.center i (msg s l)) : K)‖ ≤ exp (d.w i + d.prec i σ)) →
      ∃ β : Type, ∃ (y : Desk P β), ∃ prev Y Z,
        Runs ι soft m L a b g C x msg X y prev Y Z

end Design

/-- Encoder interface. -/
structure Gates (P : Setup F S) (ι : K →+* F) (C D : ℝ) : Prop where
  seed : SeedGate P ι D
  perturb (soft : Bool) (m L : ℕ) (a : ℝ) (hs : Scale m L a) (g : ℝ) (hg : C ≤ g) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ T : ℝ, ∀ᶠ v in atTop,
        ∀ b : Band, Fit a b →
          ∃ d : Design K,
            d.Good soft m L a b g C D B ∧ d.Works P ι soft m L a b g C ∧
            v ≤ d.v ∧ d.v ≤ v+1 ∧ (∀ i, T ≤ d.w i)

/-- Supply these gates with uniform absolute constant C. -/
def Engines (P : Setup F S) (C : ℝ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ι : K →+* F), ∃ D : ℝ, 1 ≤ D ∧ Gates P ι C D

end Encoder

end OAI.NumberTheory.RankCircuits.Sharp
