module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sun
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Shade

/-! Mosaic surface sections. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code
open scoped Ac Space

set_option autoImplicit false

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X : C}


namespace Mosaic

open MirrorData

private lemma roots : RootCounts DeckMod := by
  intro a ha b
  have : NeZero a := ⟨ha⟩
  obtain ⟨t,rfl⟩ := red_surjective b
  let e : Fin (a.natAbs^2) ≃ Code.Grid a := (Fintype.equivFinOfCardEq (by simp [sq])).symm
  let k := e.trans (gridEquiv t)
  refine ⟨⟨Subtype.val ∘ k,Subtype.val_injective.comp k.injective⟩,
    fun z => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i,hi⟩ := k.surjective ⟨z,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (k i).property

private def sec (S : Tape Plane X) : Sections DeckMod (Sb X) where
  mass := S.mass
  read u v := spot S ![u,v]

private def lights (S : Tape Plane X) (s : Sections DeckMod (Sb X)) :=
  ∃ V ≤ S, s = sec V



private lemma hor (a s : P) :
    redV (along ![1,0] ![0,a] s) = ![red s,red a] := by
  funext i
  fin_cases i <;> simp [redV,along,Matrix.vecHead,Matrix.vecTail,vp]

private lemma gra (r : ℤ) (a s : P) :
    redV (along ![r,1] ![a,0] s) = ![MirrorData.line r (red a) (red s),red s] := by
  funext i
  fin_cases i <;> simp [redV,along,Matrix.vecHead,Matrix.vecTail,vp, MirrorData.line,← map_zsmul,zsmul_eq_mul,mul_comm]

variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [LengthComplete C]
variable {L : Type} [AddCommGroup L] (a : Mosaic L X)

private lemma system (y z : L) (n : ℕ) (w) :
    let S := a.surface (duo n y z) (glass w) 0
    MirrorData.System (a.probes y n) (fun r => a.probes (z + r • y) n) w S.mass (lights S) := by
  intro S
  refine ⟨⟨_,⟨S,le_rfl,rfl⟩,le_rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨V,hv,rfl⟩ h
    refine (spot_empty hv (glass_symm w) (fun v => ?_)).le
    have e : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    rw [← e]
    exact h (v 0) (v 1)
  · rintro _ ⟨V,hv,rfl⟩ u
    obtain ⟨t,rfl⟩ := red_surjective u

    have g := spot_read hv (glass_symm w) ![1,0] ![0,t]
      (A:=(sec V).horiz (red t)) (fun s => by rw [hor]; rfl)
    rw [duo_left,glass_left] at g
    exact ⟨_,rfl,g⟩
  · rintro _ ⟨V,hv,rfl⟩ r u F
    obtain ⟨t,rfl⟩ := red_surjective u
    obtain ⟨U,hu,hf,he⟩ := spot_impose hv (glass_symm w) ![r,1] ![t,0]
      (A:=(sec V).graph r (red t)) (fun s => by rw [gra]; rfl) (fun _ => F)
    rw [duo_line,glass_line] at he
    refine ⟨_,rfl,_,⟨U,hu.trans hv,rfl⟩, fun _ _ => Tape.image_mono _ hu, ?_, he⟩
    intro v
    obtain ⟨s,rfl⟩ := red_surjective v
    specialize hf s; rw [gra] at hf; exact hf


lemma realizes [Random.API] [SurfaceLaws] [TorsionLaws] :
    a.data.Realizes a.probes where
  torsion := torsion
  roots := roots
  probes := a.probing
  systems x y := by
    obtain ⟨K,h⟩ := a.glass_mass x y
    refine ⟨_, a.polar x y,K,h.mono (fun n hn w hc he => ?_)⟩
    rw [← hn w hc he]
    exact ⟨_,a.system x y n w⟩

end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
