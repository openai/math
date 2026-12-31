module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Secure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI

/-!
# Estimates for acted marks and creator costs

Derived from WTInjectAPI (weight program bounds).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open _root_.CategoryTheory
open AG AG.Space WTProgram

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
variable [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E]
variable [Good (pt R.k)] [WTProgram R] [WTInjectAPI R]
variable (A : Ordnance S) (hA : A.WTReady) (d : Dial S σ) (hd : d.Valid)
variable (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
include hA hd

local notation "M" => A.D.wtRep

theorem secure_inject {a} (x : Op (bounded R.p R.k R.σ (S.profile i).word a).toPt) :
    (A.alcove d).Secure j (fun μ => run A d i j e μ ∘ₗ MarkCH.inject M x) :=
  (WTInjectAPI.injectBound A hA d hd i j e).bound x

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem secure_of {T : Space R.k} (h : BProper T.toPt)
    (f : T ⟶ marked R.p R.k R.σ (S.profile i).word) (x : CH T) :
    (A.alcove d).Secure j (fun μ => run A d i j e μ ∘ₗ MarkCH.of M h f x) := by
  obtain ⟨_, p⟩ := MarkProper.mapsBounded h f
  rw [MarkCH.of_eq_inject _ h p]
  exact A.secure_inject hA d hd i j e _

variable [MarkActionLaws R.p R.k R.n R.E]

theorem secure_act_std (α : Corr R.p R.k [] (S.profile i).word) :
    (A.alcove d).Secure j
      (fun μ => run A d i j e μ ∘ₗ MarkCH.act M α ∘ₗ MarkCH.std M) := by
  have f : MarkCH.act M α ∘ₗ MarkCH.std M =
      MarkCH.run M α (.id _) (marked.std ..) (ptClass _) :=
    LinearMap.ext fun _ => MarkCH.act_run ..
  erw [f, MarkCH.run_def]
  exact A.secure_of hA d hd i j e _ _ _

theorem secure_cost
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) :
    (A.alcove d).Secure j (fun μ => μ.cost i j made) := by
  unfold ChartBook.Stamp.cost
  exact ChartBook.Secure.sum _ _ (fun _ => A.secure_act_std hA d hd i j _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
