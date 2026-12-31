module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraGood
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumPlus
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Stable factors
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

namespace Camera
variable (a : Camera U Λ H)

variable {c d : Col}

lemma sound_bot (w c) : a.Sound (w := w) (c := c) ⊥ := fun _ => (a.good ..).bot
lemma sound_top (w c) : a.Sound (w := w) (c := c) ⊤ := fun _ => (a.good ..).top

lemma price_bot (b : Beam M U w J) (A i) : a.price b (c := c) A i ⊥ = 0 := by
  simp [price,Drum.cash_bot]

lemma price_top (b : Beam M U w J) (A i) : a.price b (c := c) A i ⊤ = 0 := by
  simp [price,(a.good w c i).cash_top]

def tie (x : a.cord w c) (y : a.cord w d) : a.cord w (c.plus d) :=
  fun i => (x i).prod (y i)

variable {a} {x z : a.cord w c} {y : a.cord w d}

lemma sound_tie : a.Sound (a.tie x y) ↔ a.Sound x ∧ a.Sound y :=
  (forall_congr' fun _ => (a.spool ..).reg_prod _ _).trans forall_and

namespace Sound
variable (hx : a.Sound x)
include hx

lemma tie (hy : a.Sound y) : a.Sound (a.tie x y) := sound_tie.mpr ⟨hx,hy⟩
lemma sup (hz : a.Sound z) : a.Sound (x ⊔ z) := fun i => Drum.reg_sup (hx i) (hz i)
lemma inf (hz : a.Sound z) : a.Sound (x ⊓ z) := fun i => (a.good ..).inf (hx i) (hz i)

lemma split (hy : a.Sound y) (b : Beam M U w J) (A i) :
    a.price b A i (a.tie x y i) = a.price b A i (x i) + a.price b A i (y i) := by
  have e : (a.drum w (c.plus d) i).cash (a.tie x y i) =
      (a.drum w c i).cash (x i) + (a.drum w d i).cash (y i) :=
    (a.spool_good ..).cash_prod (hx i) (hy i)
  simp only [price,e,M.add_eval,LinearMap.add_apply]

lemma supmod (hz : a.Sound z) (b : Beam M U w J) {A} (h : A ∈ tests J) (i) :
    a.price b A i (x i) + a.price b A i (z i) ≤
      a.price b A i ((x ⊔ z) i) + a.price b A i ((x ⊓ z) i) :=
  @(a.play b c i).supermod A h (x i) (z i) (hx i) (hz i)

end Sound

lemma untie (v : a.cord w (c.plus d)) :
    ∃ x : a.cord w c, ∃ y : a.cord w d,
      v ⊓ a.tie ⊤ ⊥ = a.tie x ⊥ ∧ v ⊔ a.tie ⊤ ⊥ = a.tie ⊤ y := by
  refine ⟨fun i => bip.fst.push ((v ⊓ a.tie ⊤ ⊥) i),
    fun i => bip.snd.push ((v ⊔ a.tie ⊤ ⊥) i),funext fun i => ?_,funext fun i => ?_⟩
  · exact (Sb.prod_interval (S := ⊥) (by simp) inf_le_right).symm
  · let r := (v ⊔ a.tie ⊤ ⊥) i
    have k : (⊤ : a.quay w c i).prod ⊥ ≤ r := le_sup_right
    change r = Sb.prod ⊤ (bip.snd.push r)
    ext t
    constructor
    · intro h; exact ⟨trivial,_,h,rfl⟩
    · rintro ⟨_,u,h,e⟩
      have : t - u ∈ r := k ⟨trivial, by simp [e]⟩
      simpa using r.add_mem this h

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
