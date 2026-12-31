module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DuetCompare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Honors

/-!
# Program from an almanac
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG AG.Space Ordnance Lab

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

namespace Almanac

@[instance_reducible] def program (p : Almanac R) : WTProgram R where
  run A _ _ d i j e μ := strike (.smooth A.D) (p.sign A d i j e) μ

variable [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {p : Almanac R} {A : Ordnance S}

namespace Good

variable (h : p.Good A) {σ : Type} [Finite σ]
    (d : Dial S σ) (hd : d.Valid) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
include h hd

lemma enlarge (C : Canvas A.D) {τ : Type} [Finite τ] (D : Dial S τ) (hD : D.Valid)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (hf : d.Includes D f) (c : ℂ)
    {μ ν} (hμ : (A.alcove d).Trusted μ) (hν : (A.alcove D).Trusted ν)
    (up : (A.alcove d).FromBelow (A.alcove D) Eq f c μ ν) (z) :
    strike C (p.sign A D i j e) ν z = c * strike C (p.sign A d i j e) μ z := by
  have q := (h.room d hd i j e).compare A A (h.room D hD i j e) C
    (L := .id) (s := .equal) (f := (.plain _ f)) (g := .refl ..)
    hμ hν (Interval.listener hν (by simp)) up hν.selfBelow
    (fun a x => ⟨a,x,fun _ => rfl,fun _ _ => h.dial d D hd hD f hf i j e x⟩) z
  rw [Interval.ratio,one_mul,one_mul] at q
  exact q.symm

lemma state :
    letI := p.program
    WTProgram.State A d i j e := by
  let := p.program
  have k := h.room d hd i j e
  exact
    { grade := fun n _ hz _ t => k.grade (.smooth _) t n hz
      high := fun u hu _ t => k.high (.smooth _) t u hu
      bound := k.bound (.smooth _)
      linear := fun a b _ _ _ hm hn ho g => k.linear (.smooth _) a b hm hn ho g
      tendsto := fun z T y hy m _ l _ hm _ hn g => k.tendsto (.smooth _) z T y hy m l hm hn g
      includes := fun D hD f hf c _ _ hm hn g =>
        h.enlarge d hd i j e (.smooth _) D hD f hf c hm hn g }

lemma injectBound :
    letI := p.program
    WTProgram.InjectBound A d i j e := by
  let := p.program
  constructor
  intro a x T
  have k := h.room d hd i j e
  obtain ⟨c,hc,b⟩ := k.wide_bound (.smooth _) x T
  refine ⟨c,hc,?_⟩
  intro μ y m r hm f hr hy z
  change ‖strike (.smooth _) (p.sign A d i j e) μ (MarkCH.inject (Canvas.smooth A.D).rep x z)‖ ≤ _
  erw [k.strike_inject _ hm]
  exact ContinuousLinearMap.le_of_opNorm_le _ (b hm f hr hy) z


lemma honors {r} (x : Input S i r) {w} (hw : p.sign A d i j e x w) :
    letI := p.program
    WTProgram.Honors A d i j e x w := by
  let := p.program
  have k := h.room d hd i j e
  refine ⟨k.valid _ _ hw, fun μ t => ⟨_, k.receipt t x hw, fun z => ?_⟩⟩
  let C := Canvas.smooth A.D
  exact (k.strike_inject C t x (C.inc z)).trans (wide_inc C x z)

end Good
end Almanac
end WT

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
