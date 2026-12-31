module

public import OAI.LinearAlgebra.Langlands.MatrixTape.Defs
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.LinearAlgebra.Langlands.Vector

/-!
# Matrix frame data for the local Hodge estimate

Paper 8 `u-annuli` (single color).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.LinearAlgebra.Langlands.MatrixTape

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

open LinearAlgebra.Langlands

variable {ι : Type}

/-- Local representation matrices, as well as column/row coefficients for the two
markers at the reference root. Use with `Frame.Basic` and `Frame.Valid`. -/
structure Frame (p : ℕ) [Fact p.Prime] (d : ι → ℕ) (L : Type) [Field L] where
  rho : AbsGal ℚ_[p] →* Blocks d L
  cold : ι → L
  hot : ι → L

/-- (Integral) change of coordinates **post**-applied to the whole tape. -/
abbrev Post (d : ι → ℕ) (L : Type) [Field L] :=
  (Shape d → L) ≃ₗ[L] (Shape d → L)

variable {p : ℕ} [Fact p.Prime] {d : ι → ℕ} {L : Type}

section

variable [Field L]

/-- Column, generating the cold line (hidden). -/
def Frame.hidden (f : Frame p d L) (u : Post d L) (g : AbsGal ℚ_[p]) :
    Shape d → L :=
  u (col f.cold (f.rho g))

/-- Row, read by dot product for the hot quotient (exposed). -/
def Frame.exposed [Fintype ι] (f : Frame p d L) (u : Post d L) (g : AbsGal ℚ_[p]) :
    Shape d → L :=
  dotAdj u.symm.toLinearMap (row f.hot (f.rho g⁻¹))

/-- Base change relation. -/
structure Frame.MapsTo (f : Frame p d L) {L' : Type} [Field L'] (e : L →+* L')
    (f' : Frame p d L') : Prop where
  rho_map : ∀ g i, (f.rho g i).map e = f'.rho g i
  cold_map : ∀ i, e (f.cold i) = f'.cold i
  hot_map : ∀ i, e (f.hot i) = f'.hot i

end

/-- Integrality, primitivity and orthogonality. -/
structure Frame.Basic [Fintype ι] [NormedField L] (f : Frame p d L) : Prop where
  dim_pos : ∀ i, 0 < d i
  integral : ∀ g, ‖flat (f.rho g)‖ ≤ 1
  cold_norm : ‖f.cold‖ = 1
  hot_norm : ‖f.hot‖ = 1
  orthog : ∑ i, f.cold i * f.hot i * d i = 0

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
