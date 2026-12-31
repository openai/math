module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.Spot
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Eligibility at a root

A fixed string at residual tags. Only its equivalence class (agreement
through some positive depth) matters here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Tags.String
open Filter

namespace FieldSetup.Scope

variable (l : S.Scope p)

abbrev dawn (a : S.QuakeShape) : l.Quake :=
  ⟨a, fun _ => Tag.residual _ _⟩

abbrev RootDay (a : S.QuakeShape) := (l.dawn a).String false

variable {a : S.QuakeShape}

abbrev dayShift (j : l.J) (x : l.RootDay a) : l.RootDay a := l.field.shift _ j x

lemma synch_dayShift {t} {x y : l.RootDay a} (h : Synch t x y) (j : l.J) :
    Synch t (l.dayShift j x) (l.dayShift j y) :=
  ⟨fun _ => (h.lat _).smul (.refl ..), h.aux⟩

/-- Stabilizer of the residual point. -/
def dayK (x : l.RootDay a) : Subgroup l.J where
  carrier := {j | ∃ t > (0 : ℝ), Synch t x (l.dayShift j x)}
  mul_mem' := by
    rintro j k ⟨t,pt,ht⟩ ⟨s,ps,hs⟩
    refine ⟨_, lt_min pt ps, ?_⟩
    unfold dayShift
    erw [l.field.shift_mul]
    exact (ht.mono (min_le_left ..)).trans (l.synch_dayShift (hs.mono (min_le_right ..)) _)
  one_mem' := ⟨1, one_pos, by unfold dayShift; erw [l.field.shift_one]; exact Synch.refl _⟩
  inv_mem' := by
    rintro j ⟨t,p,h⟩
    refine ⟨t,p,?_⟩
    have := l.synch_dayShift h.symm j⁻¹
    unfold dayShift at this
    erw [← l.field.shift_mul, inv_mul_cancel, l.field.shift_one] at this
    exact this

lemma mem_dayK {x : l.RootDay a} {j} :
    j ∈ l.dayK x ↔ ∃ t > (0 : ℝ), Synch t x (l.dayShift j x) := .rfl

end FieldSetup.Scope

variable {l : S.Scope p} {a : S.QuakeShape}

abbrev Blot.foot (b : Blot S) (l : S.Scope p) : l.geometry.Foot :=
  ⟨b.d, b.mask⟩

def Blot.Reads (b : Blot S) (x : l.RootDay a) : Prop :=
  letI := l.action
  (b.foot l).Reads (l.dayK x)

namespace Fleck

variable {I J : Type*} {y : ℕ → S.QuakeShape} {j : ℕ}
  {v : I → Venue l y}

structure FirstLight (f : Fleck v j) (U : UFrame I) (x : l.RootDay (y j)) : Prop where
  reads : f.blot.Reads x
  near : ∃ t > (0 : ℝ), ∀ᶠ i in U.f, ∃ z ∈ f.center i, Synch t x z

lemma FirstLight.reindex {f : Fleck v j} {U x} (h : f.FirstLight U x)
    {V : UFrame J} (r : V.Reindex U) : (f.reindex r).FirstLight V x :=
  let ⟨t,p,n⟩ := h.near
  ⟨h.reads,t,p,r.tendsto.eventually n⟩
