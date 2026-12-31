module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Accelerator
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lamp
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.SectorZero
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Booster

/-! Accelerating. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Entangle Var
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}



open Press
variable [Abel N] [Measured N] [SpaceTensor N]
variable [PhaseLaws] [TorsionLaws] [Random.API] [Curation]

private lemma acc (h : W.Deep) (L : S.Laws) (g : Glues S) :
    Boosts S (index M) (Origin S W) W.signs := by
  intro J σ _ _ _ _ w _ _ X r q B Y e a hr ha
  obtain ⟨m,hm,hb⟩ := Lamp.lit (e:=e) h hr ha
  let f : (Ports w J → ℤ) →+ (J ⊕ J → ℤ) :=
    ⟨⟨fun x => x ∘ Sum.inr,rfl⟩,fun _ _ => rfl⟩
  have ef j : f (Pi.single (.inr j) 1) = Pi.single j 1 := by
    change Pi.single _ _ ∘ _ = _
    funext; simp [Pi.single_apply]
  have d := hr.boost id B e
  obtain ⟨R,c⟩ := Curation.achieve (m.pre f) L
  obtain ⟨p,u⟩ := g d c.valid (Function.Embedding.inl) q
  refine ⟨p, ⟨⟨u.regular, ⟨w,inferInstance,_,_,_,_,_,d,hb.pre _,c,u⟩,u.left,
    fun hp _ => u.priceA hp⟩, fun s v => ?_, fun {U} hr => ?_⟩⟩
  · erw [u.right,← probeB,c.q]
    exact congrArg Int.cast (hm.value s (f v))

  · refine ⟨_,fun j => hm.cap (Pi.single j 1) U,fun hp => ?_⟩
    have hc : p.chart.reg U := by
      refine (u.reg U).mpr ⟨hr, c.units U ?_⟩
      change ∀ j, m.room.degree (f (Pi.single j 1)) U ≠ ⊥
      rintro (i | j)
      · rw [show f (Pi.single (.inl i) 1) = 0 by
              change (Pi.single (.inl i) 1 : Ports w J → ℤ) ∘ Sum.inr = 0
              funext; simp, m.room.degree_zero]
        simp
      · rw [ef]; exact (hp _).ne'
    refine ⟨hc, fun j => ?_⟩
    have k := u.priceD hc (Pi.single (.inr j) 1)
    rw [c.D,probeB] at k
    change m.room.degree (f (Pi.single _ _)) _ = _ at k
    rw [ef] at k
    rw [show (fun i => (Pi.single (.inr j) 1 : Ports w J → ℤ) i : Ports w J → ℝ) = Pi.single (.inr j) 1 by
      funext; simp [Pi.single_apply]] at k
    exact k.le

theorem accelerator : Accelerator where boosts := acc

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
