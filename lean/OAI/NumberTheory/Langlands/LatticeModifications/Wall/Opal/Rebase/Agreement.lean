module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Rebase
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleCurtain

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+}

open _root_.Filter WT Lamp Mint Lab

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] {i : R.I} {j : ℕ} {k : (S.profile i).Aux → ℕ}

open ChartBook Film Euler _root_.Topology
open scoped CoeffNorm

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)] [R.Valid]

/-- Via a Pan (e.g., actual economic comparison), horizontally
restricting the feature gives the earlier one in the limit,
even across the zoom. -/
theorem Rebase.feature_limit (h : Rebase A B e d w f i j k)
    (room : Chamber (A.usingLabels B.D) d i j k
      ((charged R).sign (A.usingLabels B.D) d i j k))
    {M : Matinee ((A.usingLabels B.D).alcove d)}
    {G : ℕ → Matinee (B.alcove w)}
    (m : M.Valid) (g : ∀ n, (G n).Valid)
    {s : ℝ} (pan : Matinee.Pan (fun x y => x = earlier A e y) f s M G)
    {D : ℕ} (deg : ∀ n, (G n).dim = D)
    (mass : ∀ ⦃z⦄, z ∈ (orthant σ).ctube →
      ∃ c : ℝ, Tendsto (fun n => (G n).mass (Route.ofRat f z))
        UFrame.omega.f (𝓝 c))
    (C : Canvas B.D) (z) :
    Tendsto (fun n => watch (.ofRat f)
        (feature C ((charged R).sign B w i j k) (G n) z))
      UFrame.omega.f
      (𝓝 ((s : ℂ) • feature (A := A.usingLabels B.D) C
        ((charged R).sign (A.usingLabels B.D) d i j k) M z)) := by
  have := h.channel.pan_feature (A := A.usingLabels B.D) C room m g pan deg mass z
  simp_rw [h.continuous] at this
  exact this

variable [Subsingleton R.I]

theorem Rebase.feature_eq (h : Rebase A B e d d LinearMap.id i j k)
    (l : Launch R) (a : Roomy (A.usingLabels B.D)) (p : B.D.Portrait)
    (vd : d.Valid)
    {M : Matinee ((A.usingLabels B.D).alcove d)}
    {G : Matinee (B.alcove d)} (m : M.Valid) (g : G.Valid)
    (pan : Matinee.Pan (fun x y => x = earlier A e y) LinearMap.id 1 M (fun _ => G))
    (C : Canvas B.D) :
    feature (A := A.usingLabels B.D) C ((charged R).sign (A.usingLabels B.D) d i j k) M =
      feature C ((charged R).sign B d i j k) G := by
  apply LinearMap.ext
  intro z
  have room := (l.sound (a.ready p)).room _ vd i j k
  have t := h.feature_limit room m (fun _ => g) pan (fun _ => rfl)
    (fun _ _ => ⟨_,tendsto_const_nhds⟩) C z
  rw [Route.ofRat_id, Complex.ofReal_one, one_smul] at t
  refine (tendsto_nhds_unique t tendsto_const_nhds).trans ?_
  refine rune_ext fun ys => ?_
  rw [runeAt_watch, map_zero, show ys.map (Route.id _).vec = ys from List.map_id _]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
