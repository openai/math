module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Targeting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Dummy
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lane.TollLane

/-! Pad a plate for targeting. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}



def stripLane : (HullLane → ℤ) →+ Axis2 := readout fun i => ((),i)
variable [PhaseLaws] [TorsionLaws] [Random.API]
variable [Abel N] [Measured N] [SpaceTensor N]
variable [Degree.EnergyAPI.{0}] [SwayLaw] [MixtureLaw]

variable {Λ : Type} {τ : BaseToll Λ}
open scoped Classical

lemma Plate.arm (d : Plate W s) (h : W.Deep) (hx : 0 < len C X)
    (ht : ∀ l, (τ l).IsSymm) :
    ∃ (Z : N) (k : Skiff τ .leaf (s.amp Z) d.n),
      len C X * len N Z = 1 ∧ k.back W ∧ (∀ A : Sb X, k.Shields (A.tensor ⊤)) ∧
      ∀ {n} (F : FlagChain (Sb X) n) (p : HullLane → ℤ) q c,
        Near (d.par (stripLane p)) F.lo F.hi q c →
        Near (k.a.room.par d.n p)
          (fun i => (F.lo i).tensor ⊤) (fun i => (F.hi i).tensor ⊤) q c := by
  obtain ⟨Z,g,hz,hg⟩ := h.grid (Dummy.D HullLane) (inv_pos.mpr hx)
  let b := Dummy.drum g d.n
  obtain ⟨a,hp,ha⟩ := (d.backed.pre stripLane).pad (b:=b) hg h
  have hu (p) : b.q p = 0 := Dummy.q _

  refine ⟨Z, ⟨a,hp.iso (d.iso.pre _) hu,_,
    fun l x y => X ◁ₐ S.amp.map (Dummy.slide (Lane.symm τ ht .leaf l) g x y),
    hp.drives (Dummy.traction Matrix.isSymm_one g d.n), fun _ =>
      hp.drives (Dummy.traction _ g d.n)⟩,
    by rw [hz,mul_inv_cancel₀ hx.ne'],ha,fun A => ?_, fun _ p _ _ hab => ?_⟩
  · have he (f : Mor (S.amp Z) (S.amp Z)) : (X ◁ₐ f).push (A.tensor ⊤) ≤ A.tensor ⊤ :=
      by rw [Sb.push_tensor,Mor.aid_push]; exact Sb.tensor_mono le_rfl le_top
    exact ⟨fun _ _ => he _,fun _ _ _ => he _⟩
  · exact Near.pad ((hp.mixes (d.iso.pre _) hu).duet d.n p) hab
      (Mosaic.Isotope.sway (a:=Mantle.pill S b) (fun _ => hu) _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
