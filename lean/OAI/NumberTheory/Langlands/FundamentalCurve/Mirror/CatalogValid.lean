module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.PlatePair
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Zoom

/-! Album validity once coins available. -/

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


variable [PhaseLaws] [TorsionLaws] [Random.API]

private lemma cost (d : Plate W s) (p) {n} (F : FlagChain (Sb X) n) {g c}
    (h : Bill (d.par p) F.lo F.hi g c) : ∑ i, F.mass i * g i = 0 := by
  obtain ⟨r,b,e,-,hb,-,he⟩ := h
  have hm i : F.mass i = r i := (he i).mass
  simp only [← (he _).bias, Finset.sum_sub_distrib,sub_eq_zero] at hb
  simp only [hm,mul_comm _ (g _),← hb]
  rw [← Finset.sum_sub_distrib,F.sum_sub (fun u => (d.par p u).toReal)]
  have ht : d.par p ⊤ = 0 := Mosaic.Isotope.par_top (a:=d.a.room) d.iso _ _
  simp [ht]

lemma Rides.mean {r : Roll W s} {n} {F : FlagChain (Sb X) n} {t w}
    (h : Rides r F t w) (j) : ∑ i, F.mass i * t i j = 0 := by
  have z p : ∑ i, F.mass i * diag (t i) (way p) = 0 := by
    obtain ⟨f,c,hf,-,hc⟩ := h.2 p
    apply tendsto_nhds_unique (tendsto_finsetSum _
      (fun i _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hf i)))
    exact tendsto_const_nhds.congr (fun k => (cost (r k) p F (hc k)).symm)
  have a := z ![1,0]
  have b := z ![0,1]
  have u := z ![1,-1]

  simp [diag,form,way,mul_add,Finset.sum_add_distrib] at a b u
  fin_cases j <;> linarith!

theorem catalog_valid [Abel N] [Measured N] [SpaceTensor N]
    [Degree.EnergyAPI.{0}] [SwayLaw] [MixtureLaw]
    (h : W.Deep) (hc : Change S W) : (catalog S W).Valid where
  coin := hc
  quality hr _ := ⟨Rides.mean hr, hr.1⟩
  scale r _ hx :=
    let ⟨_,f⟩ := Roll.scale r hx
    ⟨_,fun hr _ => f hr⟩
  tree a b _ _ hx _ := by
    choose c hp using fun i => Plate.pair h (a i) (b i)
    exact ⟨c,fun hr hs _ _ _ _ _ _ hg hv => Rides.pair hp hx hr hs hg hv⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
