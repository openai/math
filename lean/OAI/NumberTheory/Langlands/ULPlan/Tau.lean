module

public import OAI.NumberTheory.Langlands.DepthBasic
public import OAI.NumberTheory.Langlands.ULPlan.Map

/-!
# Variable depth scalars on an ultralimit

No size restriction: any `ULPlan`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, Tau (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]

/-- The action of a variable depth. -/
def step (t : I → ℝ) (X : P.cat) : Mor X X :=
  P.map X X (fun i => tau (t i) (X.rep i))

theorem step_nonpos {t : I → ℝ} (h : ∀ i, t i ≤ 0) (X : P.cat) :
    P.step t X = aid X := by
  unfold step
  rewrite [← P.map_aid]
  congr 1
  exact funext fun i => tau_nonpos (h i) _

theorem step_add {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) (X : P.cat) :
    P.step (fun i => s i + t i) X = P.step s X ≫ₐ P.step t X := by
  unfold step
  rewrite [← P.map_seq]
  congr 1
  exact funext fun i => tau_add (hs i) (ht i) _

theorem step_nat (t : I → ℝ) {X Y : P.cat} (f : Mor X Y) :
    P.step t X ≫ₐ f = f ≫ₐ P.step t Y := by
  symm
  refine P.natural (AF.id _) (AF.id _) (P.step t) ?_ f
  intro X Y g
  change P.map X Y g ≫ₐ P.step t Y = P.step t X ≫ₐ P.map X Y g
  unfold step
  rewrite [← P.map_seq, ← P.map_seq]
  congr 1
  exact funext fun i => (tau_nat _ (g i)).symm

/-- With no rescaling. -/
@[instance_reducible]
def constTau : Tau P.cat where
  tau t := P.step (fun _ => t)
  tau_nonpos h := P.step_nonpos (fun _ => h)
  tau_add hs ht := P.step_add (fun _ => hs) (fun _ => ht)
  tau_nat t := P.step_nat (fun _ => t)

/-- With no rescaling. -/
@[instance_reducible]
def constTauDepth : TauDepth P.cat :=
  @Tau.withDepth P.cat _ P.constTau

end OAI.NumberTheory.Langlands.ULPlan
