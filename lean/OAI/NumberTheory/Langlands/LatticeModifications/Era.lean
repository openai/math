module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stand
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Eras of carriers

A finite list (indexing type) of joint carriers is a Carton.
An era holds these cartons at various depths and is intended for a
second limit, where one pays for full jets. The common applicative
case is the packing construction, with
* price width fixed,
* one depth frame (the cone) at all carriers,
* box depths `R z` with `R` tending to infinity
  in the second limit.

The fields here are geometric only: there is no choice of a word
or of prices. In particular this uses one venue at the micro index
type `I` and holds that data fixed as the era index varies.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

open Filter
open scoped _root_.Topology

/-- A finite list of carriers. -/
structure Carton (v : I → Venue l y) (Z : Finset ℕ) where
  ι : Type
  [fin : Fintype ι]
  stand : ι → Stand v Z

attribute [instance] Carton.fin

structure Era (v : I → Venue l y) (Z : Finset ℕ) (J : Type*) where
  batch : J → Carton v Z
  cone : Set (S.Pegboard Z → ℝ)
  R : J → ℝ
  R_pos : ∀ j, 0 < R j

variable {v : I → Venue l y} {Z : Finset ℕ}

namespace Carton

variable (C : Carton v Z)

def area : ℝ := ∑ c, (C.stand c).area

lemma area_nonneg : 0 ≤ C.area := Finset.sum_nonneg fun _ _ => Stand.area_nonneg _

def one (B : Stand v Z) : Carton v Z where
  ι := Unit
  stand _ := B

@[simp]
lemma area_one (B : Stand v Z) : (one B).area = B.area :=
  (show ∑ _ : Unit, B.area = _ by simp)

end Carton

namespace Era

variable (E : Era v Z J)

def omega (j : J) : ℝ :=
  (E.batch j).area / E.R j ^ Fintype.card (S.Pegboard Z)

lemma omega_nonneg (j : J) : 0 ≤ E.omega j :=
  div_nonneg (Carton.area_nonneg _) (pow_nonneg (E.R_pos j).le _)

/-- Depth vector used in the zone test (before adding the base). -/
def depth (width : I → ℝ) (d : S.Pegboard Z → ℝ) (j : J) (i : I) : S.Pegboard Z → ℝ :=
  (width i * E.R j) • d

/-- A (possibly signed) scalar amount per carrier. -/
abbrev Fees := (j : J) → (E.batch j).ι → ℝ

def fees (h : ℝ) : E.Fees :=
  fun _ _ => h

/-- Geometry state in a depth era. We assume the depth frame exactly
agrees as a set across carriers. The origin depth is negligible in the limit. -/
structure Framed (V : UFrame J) (ω : ℝ) : Prop where
  limit : Tendsto E.omega V.f (𝓝 ω)
  dirs : Crystal.GoodCone E.cone
  common : ∀ᶠ j in V.f, ∀ c, ((E.batch j).stand c).cone = E.cone
  base (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in V.f, ∀ c k, ‖(((E.batch j).stand c).atSlot k).base‖ ≤ ε * E.R j

lemma Framed.nonneg {E : Era v Z J} {V : UFrame J} {ω : ℝ} (h : E.Framed V ω) : 0 ≤ ω :=
  ge_of_tendsto h.limit (Eventually.of_forall E.omega_nonneg)

end Era

end OAI.NumberTheory.Langlands.LatticeModifications
