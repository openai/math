module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Basket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Debit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
public import OAI.NumberTheory.Langlands.Panel.Law.CanonicalLaw

/-!
# Launchpad: search input with payload

Fix a press. For every tile width and every zoom parameter provide
a search stage and a basket.

Mail guarantee starting at large widths: for any slate, one shot
and a threshold in tile width, above which both probe paths and
lifted marker rays of the slate are covered (in the sense
of mail and debit clearing).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Restr Restr.Packet Dawn Filter

variable {K P : GField} {r : Request K P}
  [EN.Env] {Ω Ξ : Type} [Finite Ω] [Nonempty Ω]

section
variable (S : Press r) (D : ℝ)

/-- Active solar score at height `N*w`. -/
def vat (m : Marker K.G) (N : ℝ) (w : PosReal) :=
  (S.ink.cue D (m.band.profile m.order)).scale (N*w)

def pigment (v : FinPlace P) (m : Marker K.G) (N : ℝ) (w : PosReal) :=
  (S.prism D v).send (vat S D m N w)
end

variable {S : Press r} {D : ℝ} {v : FinPlace P} {δ : ℝ}

def Served (ρ : Gp v.p → K.G)
    (q : Slate K.G (Probe Ω (p := v.p))) (s : Shot q.q)
    (A : Stage S.rooms (S.tile D) (Ω × Ξ))
    (b : Basket A.ladder A.X v v.p δ) : Prop :=
  b.Carries q s fun F =>
    ∀ m ∈ q.ms, Clears (Q := A.hall v) F
      (fun i => A.T v (pigment S D v (q.src ρ s m i) q.N q.w))
      (A.T v (pigment S D v (q.tgt ρ m) q.N q.v))

variable (Ω Ξ)

structure Launchpad (S : Press r) (v : FinPlace P) (ρ : Gp v.p → K.G) (δ : ℝ) where
  stage (D Λ : PosReal) : Stage S.rooms (S.tile D) (Ω × Ξ)
  basket (D Λ) : Basket (stage D Λ).ladder (stage D Λ).X v v.p δ
  valid (D Λ) : (stage D Λ).Valid Λ (.canonical _ δ)
  serves (q : Slate K.G (Probe Ω (p := v.p))) :
    ∃ s, ∀ᶠ D in atTop, ∀ Λ, Served ρ q s (stage D Λ) (basket D Λ)

def LaunchTheorem : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (v : FinPlace P) (ρ : Gp v.p → K.G) (σ : P →+* Cp v.p),
        (∀ x, ‖σ x‖ = v.toPlace.abv x) →
        (∀ g x, σ (GField.incl r.le (ρ g x)) = g • σ (GField.incl r.le x)) →
        ∀ (δ : ℝ), 0 < δ →
        ∀ (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ],
          ∃ S : Press r, S.Law ∧ S.Price c ∧ Nonempty (Launchpad Ω Ξ S v ρ δ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
