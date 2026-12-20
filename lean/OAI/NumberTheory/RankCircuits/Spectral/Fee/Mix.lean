/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Mix
public import OAI.NumberTheory.RankCircuits.Rich.Mask
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Mute

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Mix

open Arena Tally

set_option synthInstance.maxSize 1024

variable {G : Scale} {A : Arena G} {V : A.Obj} {I : NSA.Obj.{0}}

/-- Integrate the losses. -/
def loss (μ : Mix G I) (f : I → Loss V) (h : Legal f) : Loss V where
  toFun X := reval μ.raw (fun i => f i X)
  legal_to := by legal
  penalty := by rich
  convex := by intro X Y t p q; focus_sum; exact fun i => (f i).convex X Y p q
  shift := fun X a => by simp
  sort := fun X Y => by focus_sum; exact fun i => (f i).sort X Y
  nonneg := fun X => by focus_sum; exact fun i => (f i).nonneg X
  zero := by focus_sum; exact fun i => (f i).zero

@[legal] theorem legal_loss : Legal (@loss _ A V I) := by
  legal_intro K μ hm f hf h _h
  apply Loss.plot <;> dsimp only [loss] <;> rich

theorem loss_apply (μ : Mix G I) (f : I → Loss V) (h) (X) :
    μ.loss f h X = reval μ.raw (fun i => f i X) := rfl

variable (f : I → Loss V) (h : Legal f)

theorem mute_loss (μ : Mix G I) {S : Set V.Aut} (mute : ∀ i ∈ μ.supp, Loss.Mute S (f i)) :
    Loss.Mute S (μ.loss f h) := by
  intro w X Y d
  simp only [loss_apply, Dynamo.Weights.E]
  focus_sum +ae
  exact fun i hi => mute i hi w X Y d

theorem loss_zero : loss 0 f h = 0 := by
  ext; rw [loss_apply]
  exact zero_eval (by legal)

theorem loss_atom (i : I) : (atom i).loss f h = f i := by
  ext; rw [loss_apply]
  exact atom_eval i (by legal)

theorem loss_add (μ ν : Mix G I) : (μ+ν).loss f h = μ.loss f h + ν.loss f h := by
  ext; rw [loss_apply]
  exact add_eval μ ν (by legal)

theorem loss_scale (c) (μ : Mix G I) (mc) :
    (μ.scale c mc).loss f h = G.res c • μ.loss f h := by
  ext; rw [loss_apply]
  exact scale_eval c μ mc (by legal)

theorem loss_sum {J : NSA.Obj.{0}} [G.Small J] (μ : J → Mix G I) (l) :
    (sum μ l).loss f h = Loss.rsum (fun j => (μ j).loss f h) := by
  ext; rw [loss_apply, Loss.rsum_apply (by legal)]
  exact sum_eval μ l (by legal)

end OAI.NumberTheory.RankCircuits.NSA.Mix
