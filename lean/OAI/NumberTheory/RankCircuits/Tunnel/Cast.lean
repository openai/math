module
public import OAI.NumberTheory.RankCircuits.Lantern.Perusal
public import OAI.NumberTheory.EllipticRank.Oscillator.Sandwich

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth
set_option synthInstance.maxSize 4096

variable {g : Scale} {E : EC.Env}

theorem ravg_actor (f : Actor E → g.R) (l : Legal f) :
    ravg f = ravg fun b => ravg fun ρ => ravg fun d => ravg fun ω => f (satActor b ρ d ω) := by
  let k : (Tile ×ᵢ Registry E ×ᵢ Radio.Dirt ×ᵢ Ear E) ⟶ᵢ Actor E :=
    ★[r := rack, j := job E](⇑(Rack.stationSeat r j))
  have bij : Function.Bijective k := by
    unfold Function.Bijective Function.Injective Function.Surjective
    standardize
    exact (Rack.stationSeat ..).bijective
  rw [← ravg_reindex.{0,0} k (by legal) bij l]
  rw [ravg_prod.{0,0}]
  rotate_left
  · legal
  apply congrArg ravg; funext b
  rw [ravg_prod.{0,0}]
  rotate_left
  · legal
  apply congrArg ravg; funext ρ
  rw [ravg_prod.{0,0}]
  rotate_left
  · legal
  apply congrArg ravg; funext d
  apply congrArg ravg; funext ω
  congr 1
  standardize; rfl

@[simp] theorem satActor_fst (b : Tile) (ρ : Registry E) (d ω) :
    ifst (satActor b ρ d ω) = b := by standardize; rfl

theorem ravg_seen (f : Tile → Ear E → g.R) (l : Legal f) :
    (ravg fun a : Actor E => f (ifst a) (seen a)) =
      ravg fun b => ravg fun ω => f b ω := by
  rw [ravg_actor]; simp; legal

theorem tiny_actor (f : Actor E → g.R) {a : Scale}
    (h : ∀ b ρ d, a.Tiny (ravg fun ω => f (satActor b ρ d ω)).val)
    (ag : a ≤ g := by trop) (l : Legal f := by legal) : a.Tiny (ravg f).val := by
  rw [ravg_actor _ l]
  exact ravg_tiny fun b => ravg_tiny fun ρ => ravg_tiny (h b ρ)

end OAI.NumberTheory.RankCircuits.Igneous
