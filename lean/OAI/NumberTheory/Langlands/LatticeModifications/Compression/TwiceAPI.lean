module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Accuracy
public import OAI.NumberTheory.Langlands.LatticeModifications.Width.API
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-!
# API specification: two resolutions

Paper 4 `comp:twice`. Compare f (fine message) to c (coarse).
We take a common width R and work in physical coordinates.
We separate the comparison itself from the ray arguments feeding
into it and from the estimates on individual norms/lengths relative to
calibration (`RayAPI`). In particular, this lemma needs only one
positive short duration (`Shortens`) and requires no bounds on the log
size of the fine or scratch labels (the activation condition accounts
for the former).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

namespace Twice

variable {ι B : Type} [Fintype ι]
variable {F C : Lab finiteKit}

abbrev box (ι : Type) (a : Cell) : Box ι := fun _ => a

abbrev Gate (ι : Type) [Fintype ι] (F C : Lab finiteKit) (aux rest : Cell)
    (P : Lab finiteKit) :=
  Lab.Gate (F.prod (box ι aux).noise.lab) (C.prod ((box ι rest).noise.lab.prod P))

/-- The scales required:
R ≫ b ≫ σ ≫ τ ≫ σ₀ ≫ g, with successive ratios ≥ 1/ε;
b, τ divisibilities as specified; g/τ ≤ b/R.
`aux` with coarse blur, `rest` with fine blur. -/
structure Setup (L ε : ℝ)
    (f : Msg ι B F) (c : Msg ι B C) (aux rest : Cell) (P : Lab finiteKit)
    (W : Width ι) (R b σ τ σ₀ g : ℝ) (n : ℕ) : Prop where
  pos : 0 < g
  g_le : g ≤ ε * σ₀
  fine_le : σ₀ ≤ ε * τ
  mesh_le : τ ≤ ε * σ
  coarse_le : σ ≤ ε * b
  side_le : b ≤ ε * R
  ratio : g ≤ τ * (b / R)

  coarse : c.σ = fun _ => σ
  fine : f.σ = fun _ => σ₀
  coarse_none : c.smooth = none
  fine_none : f.smooth = none
  coarse_width : W.Fine (fun v => R⁻¹ • (c.m v).1) ((τ/R) * (b/R))
  fine_width : W.Fine (fun v => R⁻¹ • (f.m v).1) (g/R)
  coarse_side : aux.side σ = b
  coarse_mesh : aux.mesh σ = τ
  fine_side : rest.side σ₀ = b
  fine_mesh : rest.mesh σ₀ = g

  dvd : ∃ j : ℕ, τ = σ₀ * j
  scale : τ = g * n
  size : Nat.card F = Nat.card C * Nat.card P * n ^ Fintype.card ι

  dim : (Nat.card ι : ℝ) ≤ L
  width : W.C ≤ L
  log_size : Real.log (Nat.card C) ≤ L
  log_mesh : Real.log (R / τ) ≤ L

variable [AddCommGroup B]
variable {H : Geo finiteKit} {D : ALab finiteKit}

/-- Activation at both resolutions. -/
structure Active (w ε : ℝ)
    (f : Msg ι B F) (c : Msg ι B C)
    (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop where
  fine : OK w f J T x
  coarse : OK w c J T x
  fine_cost : (1 + Real.log (Nat.card F)) * cost f J T x ≤ ε * T * w
  coarse_cost : cost c J T x ≤ ε * T * w

/-- The short comparison datum, which may be the original one. -/
def Shortens (w ε : ℝ)
    (f : Msg ι B F) (c : Msg ι B C)
    (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
  ∃ (D' : ALab finiteKit) (J' : Mark ι B D') (x' : State H D'.lab),
    Active w ε f c J' (t*T) x' ∧
    calLen w c J' (t*T) x' = t * calLen w c J T x ∧
    dist (compress f J' (t*T) x') (interp 0 (compress f J T x) t)
      ≤ ε * (t*T) * √w ∧
    Wide J'.J c.σ 1

/-- A gate works uniformly. -/
def Works (L ε : ℝ)
    (f : Msg ι B F) (c : Msg ι B C) {aux rest : Cell} {P : Lab finiteKit}
    (e : Gate ι F C aux rest P) : Prop :=
 ∀ {w} {H : Geo finiteKit} {D : ALab finiteKit} {J : Mark ι B D}
   {T : ℝ} {x : State H D.lab},
   Active w ε f c J T x → (0 < T → Shortens w ε f c J T x) →
   let z := (box ι aux).thermal H T
   let l := (box ι rest).thermal H T
   let u := push e (compress f J T x ⊗ₑ z)
   |entropy (.fst ..) u + calLen w c J T x| ≤ L⁻¹ * T * w ∧
   dist (heat (.fst ..) u T)
     (warm (compress c J T x) T ⊗ₑ (l ⊗ₑ 0))
       ≤ L⁻¹ * T * √w ∧
   |calLen w f J T x + lon z - (calLen w c J T x + lon l)| ≤ L⁻¹ * T * w ∧
   |calSq w f J T x + dist z 0 ^ 2 - (calSq w c J T x + dist l 0 ^ 2)| ≤ L⁻¹ * T^2 * w

def Laws (K : ℕ) : Prop :=
  ∀ {L ε : ℝ} {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
    {F C : Lab finiteKit} {f : Msg ι B F} {c : Msg ι B C}
    {aux rest : Cell} {P : Lab finiteKit}
    {W : Width ι} {R b σ τ σ₀ g : ℝ} {n : ℕ},
    Accuracy K L ε →
    Setup L ε f c aux rest P W R b σ τ σ₀ g n →
    ∃ e : Gate ι F C aux rest P, Works L ε f c e

end Twice

def twiceK : ℕ := Classical.epsilon Twice.Laws

class TwiceAPI : Prop where
  twice : Twice.Laws twiceK

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
