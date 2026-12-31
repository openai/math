module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Loading
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LoadAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.Trim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate.Fallback
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.BillScaled

/-! Joint placements. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}


open Entangle Matrix AlignCal
open scoped Matrix.Norms.Elementwise

variable [PhaseLaws] [TorsionLaws] [Random.API] [Degree.EnergyAPI.{0}]


section
omit [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws]
  [Random.API] [Degree.EnergyAPI]

private lemma clear_den {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ (n : ℤ) (_ : NeZero n) (g : ι → ℤ), ∀ i, (g i : ℝ) = n * (f i : ℝ) := by
  let d := ∏ i, (f i).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (f i).den_ne_zero)
  choose k hk using fun i => show (f i).den ∣ d from Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨d, ⟨by exact_mod_cast hd⟩, fun i => k i * (f i).num,fun i => ?_⟩
  rw [hk i]
  exact_mod_cast show (k i : ℚ) * (f i).num = ((f i).den : ℚ) * k i * f i by
    rw [mul_comm ((f i).den : ℚ),mul_assoc,Rat.den_mul_eq_num]

variable {σ J : Type} [Fintype σ] [Fintype J]



set_option backward.isDefEq.respectTransparency.types false in
private lemma clear_plane (B : Matrix J (Fin 2) ℝ) (h : ∀ i j, ∃ r : ℚ, B i j = r) :
    ∃ (n : ℤ) (_ : NeZero n) (w : Axis2 →+ J → ℤ), ∀ p,
      probeB (w p) = (gain n : ℝ) • probe 1 (B *ᵥ way p) := by
  choose q hq using h
  obtain ⟨n,_,g,hg⟩ := clear_den (fun i : J × Fin 2 => q i.1 i.2)
  let A : Matrix J (Fin 2) ℤ := of fun i j => g (i,j)
  let w : Axis2 →+ J → ℤ := ⟨⟨_,A.mulVec_zero⟩,A.mulVec_add⟩
  refine ⟨n, inferInstance,w,fun p => ?_⟩
  have he : (fun i => (w p i : ℝ)) = (n:ℝ) • (B *ᵥ way p) := by
    change (fun i => ((A *ᵥ p) i : ℝ)) = _
    funext i
    simp [A,mulVec,dotProduct,way,hq,hg,mul_assoc,mul_add]
  rw [probeB,he,probe_smul]
  rfl

end

variable {σ J : Type} [Fintype σ] [Fintype J] {X : σ → C} {P : Placard X J}


lemma Origin.playsFor (h : Origin S W P) : (catalog S W).PlaysFor P := by
  obtain ⟨_,_,r,a,R,i,q,hr,ha,u,g⟩ := h
  intro hlen
  refine ⟨r.sheet,Equiv.refl _,i,q,{
    valid := hr.sheet
    weight := hr.rk_sector
    sector := g.left
    price h _ := g.priceA h
    sleeve _ h := g.sleeve h hlen
    energy _ h := g.widthA h
    ride := ?_
  }⟩
  intro B h hz
  obtain ⟨d,_,w,e⟩ := clear_plane B h
  have flat j (hj : 0 < rk (r.sheet.sector j)) p :
      ((a.pre w).tile j).q p = 0 := by
    erw [hr.rk_sector] at hj
    have hi : R.slope j (probeB (w p)) = P.slope j (probeB (w p)) := (g.right _ _).symm
    rw [u.q,e,map_smul,hz _ hj,smul_zero] at hi
    rw [Mantle.q_pre]
    exact_mod_cast hi
  obtain ⟨b,hb,iso,hd⟩ := Mantle.trim (ha.pre w) flat
  let D : Plate W r.sheet := ⟨b,d,hb,iso,NeZero.ne d⟩
  refine ⟨fun _ => D,
    ⟨_,(Fintype.equivFin _).symm,D.fallback ..⟩,?_⟩
  intro n F hg t ht
  refine D.rides (fun _ => div_nonneg (residue_nonneg hg (probe_mem _ _)) hlen.le) (fun p => ?_)

  have he : D.par p = (gain d)⁻¹ • R.D (w p) := by
    change (gain d)⁻¹ • b.room.degree p = _
    rw [u.D,hd]
    rfl
  simp only [ht,he]
  refine bill_scaled hg (probe_mem _ _) (e p) (gain_ne d)
    (fun h => g.priceD h _) (g.cellD _) ?_
  dsimp only [Album.variance]
  rw [Sb.rk_top,mul_div_cancel₀ _ hlen.ne']


theorem Loading.proved [LoadAPI] : Loading where
  load _ _ hs := by
    apply LoadAPI.loaded
    obtain ⟨K,hK,h⟩ := hs
    refine ⟨K,hK,fun ε he n => ?_⟩
    obtain ⟨_,hn,_,hr,u,w⟩ := h ε he n
    exact ⟨_,hn,_,hr,u.playsFor,w⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
