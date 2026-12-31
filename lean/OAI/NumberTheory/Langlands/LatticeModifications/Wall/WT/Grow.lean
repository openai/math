module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.QuayGood
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact.Quayside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.CompactProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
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

lemma grow_channel : Channel (Freight.widen (A.alcove d) (A.alcove g) f) i j e :=
  ⟨compact good hd (scaffold b a hd),scaffold b a hd,scaffold b a hg,
    (chamber_into A inc).widen_good a b (chamber_valid b hd)⟩

lemma grow_charge (z) :
    shipped (Freight.widen (A.alcove d) (A.alcove g) f) i j e z = measure A g i j e z := by
  have h := grow_channel (i := i) (j := j) (e := e) good b a inc hd hg
  refine (h.compact.shipped h.sa h.pg z).unique ?_ h.pg h.sa
  rw [measure,measure,← good.tally_dial b a hd hg inc]
  exact (chamber_into A inc).carries b hd h.sa (h.compact.stable z)

variable [R.Valid] (C : Canvas A.D)

lemma grow_broadcast {F : Matinee (A.alcove g)} (v : F.Valid) :
    broadcast (Freight.widen (A.alcove d) (A.alcove g) f) i j e C v =
    feature C ((charged R).sign A g i j e) F := by
  have h := grow_channel (i := i) (j := j) (e := e) good b a inc hd hg
  apply MarkCH.inject_ext
  intro n x y
  refine C.embark_dense.induction_on y (isClosed_eq (h.continuous C v x)
    ((good.room _ hg i j e).feature_continuous C v x)) ?_
  intro w
  rw [h.step, grow_charge good b a inc hd hg,
    (compact good hg h.sb).feature_step h.sb (good.room _ hg i j e)]


theorem grow_pan
    {M : Matinee (A.alcove d)} {G : ℕ → Matinee (A.alcove g)}
    (v : M.Valid) (w : ∀ n, (G n).Valid)
    {k : ℝ} (pan : Matinee.Pan Eq f k M G)
    {D : ℕ} (deg : ∀ n, (G n).dim = D)
    (mass : ∀ ⦃z⦄, z ∈ (orthant σ).ctube →
      ∃ c : ℝ, Tendsto (fun n => (G n).mass (Route.ofRat f z))
        UFrame.omega.f (𝓝 c)) (z) :
    Tendsto (fun n => watch (.ofRat f)
        (feature C ((charged R).sign A g i j e) (G n) z))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature C ((charged R).sign A d i j e) M z)) := by
  have h := (grow_channel good b a inc hd hg).pan_feature C (good.room _ hd i j e)
    v w pan deg mass z
  simp_rw [grow_broadcast good b a inc hd hg] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
