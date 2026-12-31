module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Grow

/-! Special case of panning used for measurements through plans. -/

set_option autoImplicit false

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Wall WT

open Lab Film AG Space _root_.Filter Euler Ordnance ChartBook _root_.Topology
open scoped CoeffNorm

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ : Type} [Finite σ] [Finite τ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  {d : Dial S σ} {g : Dial S τ}

variable [PlateauAPI R]
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    (good : (charged R).Good A) (b : A.Body) (a : A.Armed)
    (inc : d.Includes g f) (hd : d.Valid) (hg : g.Valid)

include good b a inc hd hg

lemma grow_equal [R.Valid] (C : Canvas A.D)
    {M : Matinee (A.alcove d)} {G : Matinee (A.alcove g)}
    (v : M.Valid) (w : G.Valid) (pan : Matinee.Pan Eq f 1 M (fun _ => G)) (z) :
    watch (.ofRat f) (feature C ((charged R).sign A g i j e) G z)
      = feature C ((charged R).sign A d i j e) M z := by
  have l := grow_pan good b a inc hd hg C v (fun _ => w) pan (fun _ => rfl)
    (fun _ _ => ⟨_,tendsto_const_nhds⟩) (j := j) (e := e) z
  rw [Complex.ofReal_one, one_smul] at l
  exact tendsto_nhds_unique tendsto_const_nhds l

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
