module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Quay
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Full-price nested lifts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

open scoped Matrix.Norms.Elementwise

variable {p} {c : Col} {x y : a.cord w c}

lemma Flash.sup (hx : p.Flash x) (hy : p.Flash y) (h : p.q y ≤ p.q x) :
    p.Flash (x ⊔ y) := by
  classical
  let t := still U (w := w) (M := M) 1
  have e := interior_subset (one_interior (ι := w.channel))
  have q := (p.q_sup x y).trans (sup_eq_left.mpr h)
  have r := (p.q_inf x y).trans (inf_eq_right.mpr h)
  have g := hx.sound.sup hy.sound
  refine p.via_flash g t one_interior ((p.cap g (q.symm ▸ hx.reg) t e).tight
    (p.cap (hx.sound.inf hy.sound) (r.symm ▸ hy.reg) t e) ?_
    (Eventually.of_forall (hx.sound.supmod hy.sound t.beam e)))
  rw [q,r]
  exact (hx.price t _).add (hy.price t _)

variable (p)

lemma above (hx : p.Flash x) {K} (hk : p.reg w c K) (h : p.q x ≤ K) :
    ∃ y, p.q y = K ∧ p.Flash y ∧ x ≤ y := by
  obtain ⟨z,rfl,g⟩ := p.flash hk
  exact ⟨_, (p.q_sup ..).trans (sup_eq_left.mpr h),g.sup hx h,le_sup_right⟩

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
