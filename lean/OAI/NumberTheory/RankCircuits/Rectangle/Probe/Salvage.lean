module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.HueLink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

namespace Ray
variable (R : Ray P S) {h : ℝ}

variable [Finite α]

lemma salvage (w : World S p α) [DecidableEq ι] {X : Plane P ι} {x y : α → ι → 𝓞 K}
    (mem : ∀ a, Over.ofR P.R ∘ y a ∈ X)
    {d : ι → P.T} (warp : ∀ i, Pi.single i (d i) ∈ X)
    (pad : ∀ i, P.overMap w.M.A (d i) ∣ wave w R.E R.c (fun a => x a i - y a i)) :
    waves w R.E R.c x ∈ extend X w.M.A := by
  let := Fintype.ofFinite α
  have my : waves w R.E R.c y ∈ extend X w.M.A := by
    have e : waves w R.E R.c y = ∑ a, Over.ofL K (R.flare w a) •
        (P.overMap w.M.A ∘ (Over.ofR P.R ∘ y a)) := by
      funext i
      rw [waves,←R.of_wave, overcast, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun a _ => Algebra.smul_def (R.flare w a) (P.overMap w.M.A _))
    rw [e]
    exact sum_mem (fun a _ => Submodule.smul_mem _ _ (extend_of (mem a)))
  choose z e using pad
  have t : waves w R.E R.c x = waves w R.E R.c y +
      ∑ i, z i • (P.overMap w.M.A ∘ Pi.single i (d i)) := by
    funext i
    rw [Pi.add_apply,waves,waves,Finset.sum_apply,Finset.sum_eq_single i]
    · rw [←sub_eq_iff_eq_add', ←map_sub, Pi.smul_apply,Function.comp_apply,Pi.single_eq_same,
        smul_eq_mul,mul_comm]
      exact e i
    · intro j _ h; simp [h.symm]
    · simp
  rw [t]
  exact add_mem my (sum_mem (fun i _ => Submodule.smul_mem _ _ (extend_of (warp i))))

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
