module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Seal
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

/-! # Proposed lifts on harmonic legs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

variable (U X F m)

/-- Some complex-linear harmonic map inscribed on this chart. -/
def Composed : Prop :=
  ∃ h : K.V n →ₗ[ℂ] Γₘ U.family.O, Inscribed U X F m (h.restrictScalars ℝ)

/-- The proposal is inscribed; its domain and emitted lifts are given by seals. -/
structure Printed (l : U.Leaf (K.V n)) : Prop where
  inscribed : Inscribed U X F m (l.forms.restrictScalars ℝ)
  domain (a) : a ∈ l.domain ↔ Sealed U X F m a.1 a.2
  stampOk {a} : a ∈ l.domain → Seal U X F m a.1 a.2 (l.emit a)

/-- Lift proposal (operates when the chart valuation conditions hold). -/
@[no_expose] def leaf : U.Leaf (K.V n) :=
  letI : Nonempty (U.Leaf (K.V n)) := ⟨⟨0, ⊥, 0⟩⟩
  Classical.epsilon (Printed U X F m)

variable {U X F m}

namespace Page

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] [NeZero n]
variable (g : Page U X F m)
include g

theorem printed (h : Composed U X F m) : Printed U X F m (leaf U X F m) := by
  obtain ⟨h,hh⟩ := h
  let S : Submodule ℝ (K.T n × P) := {
    carrier := {a | Sealed U X F m a.1 a.2}
    zero_mem' := ⟨_, g.seal_zero⟩
    add_mem' := fun ⟨_,ha⟩ ⟨_,hb⟩ => ⟨_, g.seal_add ha hb⟩
    smul_mem' := fun c _ ⟨_,ha⟩ => ⟨_, g.seal_smul ha c⟩
  }
  let f : S →ₗ[ℝ] Γₘ U.ds := {
    toFun a := stamp U X F m a.val.1 a.val.2
    map_add' a b := g.stamp_add a.property b.property
    map_smul' c a := g.stamp_smul a.property c
  }
  obtain ⟨f',hf⟩ := f.exists_extend
  refine Classical.epsilon_spec ⟨⟨h,S,f'⟩, hh, fun _ => Iff.rfl, ?_⟩
  intro a ha
  have he : f' a = stamp U X F m a.1 a.2 := LinearMap.congr_fun hf ⟨a,ha⟩
  change Seal _ _ _ _ _ _ (f' a)
  rw [he]
  exact Sealed.stamped ha

end Page
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
