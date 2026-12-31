module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Console
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size

/-!
# Deterministic padding for the curve

Pick capacity `cap`, accommodating sequences from given types.
Wire multiplicity is at least `2^cap`; this supports all palettes whose
model count and word cardinalities fit capacity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open Cardinal

namespace Padding

variable (V : Type) (C : Ac.{0}) (extra : Cardinal.{0})

private def root : Cardinal :=
  max (max 𝔠 extra) (max #V #(Σ X : C, Mor X X))

/-- Capacity for a wire set, ambient category and extra lower bound. -/
def cap : Cardinal := 2 ^ root V C extra

theorem continuum_cap : 2 ^ 𝔠 ≤ cap V C extra :=
  power_le_power_left (by simp) ((le_max_left ..).trans (le_max_left ..))

theorem extra_cap : extra ≤ cap V C extra :=
  ((le_max_right ..).trans (le_max_left ..)).trans (cantor _).le

theorem wire_cap : #V ≤ cap V C extra :=
  ((le_max_left ..).trans (le_max_right ..)).trans (cantor _).le

theorem end_cap (X : C) : #(Mor X X) ≤ cap V C extra :=
  (mk_le_of_injective (sigma_mk_injective (β := fun X => Mor X X) (i := X))).trans
    (((le_max_right ..).trans (le_max_right ..)).trans (cantor _).le)


theorem seq_cap : cap V C extra ^ ℵ₀ = cap V C extra := by
  unfold cap
  have h : ℵ₀ ≤ root V C extra :=
    aleph0_le_continuum.trans ((le_max_left ..).trans (le_max_left ..))
  rw [← power_mul, mul_eq_left h h aleph0_ne_zero]

/-- Global optional lower bound. Its role is that of an arbitrary but
fixed size convention; opacity means proofs need not use any properties
of the chosen value. We don't formalize changing the convention. -/
opaque margin : Cardinal.{0} := 0

def pool : Pool V :=
  Pool.ofCardinal V (max (2 ^ cap V C extra) margin)
    (((wire_cap ..).trans (cantor _).le).trans (le_max_left ..))
    (((cantor 𝔠).trans ((continuum_cap ..).trans_lt (cantor _))).trans_le (le_max_left ..))

theorem pool_size : (pool V C extra).κ = max (2 ^ cap V C extra) margin := le_antisymm le_rfl le_rfl

theorem power_le_pool : 2 ^ cap V C extra ≤ (pool V C extra).κ :=
  le_max_left ..

variable {V C extra}
variable {k : Type} [CommRing k] {M : Type}

def palette (m : M → Model k (pool V C extra))
    (hm : #M ≤ cap V C extra)
    (hw : ∀ a s, #((m a).onWord s) ≤ cap V C extra) : Palette m :=
  .fullChoice _ ((token_bound
    (aleph0_le_continuum.trans ((cantor 𝔠).le.trans (continuum_cap ..)))
    (wire_cap ..) ((cantor _).le.trans (power_le_pool ..)) hm hw).trans (power_le_pool ..))

theorem onWord_cap [Tensor C] {label : V → C} {sm : k → (X : C) → Mor X X}
    (D : Console (pool V C extra) label sm) (s) :
    #(D.model.onWord s) ≤ cap V C extra := by
  obtain ⟨w,rfl⟩ := Pool.exists_word _ s
  let g f : D.model.onWord w.rows := ⟨D.put w f,D.mem w f⟩
  have sur : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨f,rfl⟩ := D.exists_put w hx
    exact ⟨f,rfl⟩
  exact (mk_le_of_surjective sur).trans (end_cap ..)

