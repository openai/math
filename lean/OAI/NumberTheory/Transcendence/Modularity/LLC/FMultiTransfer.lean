module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FTransfer
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMicroInj
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMap

/-! # Transfer with auxiliary group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Representation

variable {Γ H k : Type*} [Group Γ] [Group H] [Field k]

namespace Approx

/-- Restrict the acting group. -/
def pull {U : ℕ → Subgroup Γ} (φ : Γ →* H) {V : Rep k H}
    (A : Approx (fun n => (U n).map φ) V) :
    Approx U (V.pull φ) where
  p n := (A.p n).pull φ
  fixed n g hg := A.fixed n (φ g) ⟨g,hg,rfl⟩
  nested := A.nested
  detect := A.detect

variable {U : ℕ → Subgroup Γ} {σ τ M : Rep k Γ} {V : Rep k (Γ × H)}
  (A : Approx (fun n => (U n).map (MonoidHom.inl Γ H)) V)
  {i : IntertwiningMap M.ρ σ.ρ.dual}

include A

lemma mult_subsingleton (hi : Reads U i)
    [Subsingleton M] : Subsingleton (V.mult σ) :=
  (A.pull (V := V) (MonoidHom.inl Γ H)).subsingleton hi

lemma mult_microInj (hi : Reads U i)
    (j : IntertwiningMap M.ρ τ.ρ.dual)
    (hj : Function.Injective j) :
    (V.mult σ).MicroInj (V.mult τ) := by
  intro L hL
  obtain ⟨T,hT,n,s,eq⟩ := (A.pull (V := V) (MonoidHom.inl Γ H)).transfer_injOn hi j hj L
  refine ⟨{ toLinearMap := T, isIntertwining' := ?_ },hT⟩
  intro h
  refine LinearMap.ext fun f => DFunLike.ext _ _ fun y => ?_
  change T ((V.mult σ).ρ h f) y = V.ρ (1,h) (T f y)
  rw [eq, eq]
  exact (A.p n).isIntertwining _ _ (1,h) _

end Approx

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
