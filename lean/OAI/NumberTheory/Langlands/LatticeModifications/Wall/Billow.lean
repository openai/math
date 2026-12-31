module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Build
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Soil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.AG.Anchor
import OAI.NumberTheory.Langlands.AG.Ops

/-! # Building from a K-invariant vertical height -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Crewed Filter
section
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {N : Precision S} {m : ℕ} {h : VHeight (O.param T)}
  [AirAPI S] [ClimateAPI S]

lemma Model.Nice.harvest {M : Model O T}
    (z : M.Nice) (hz : h.IsModel M.map) :
    ∃ d, M.Captures h d ∧ M.Yielding d := by
  obtain ⟨n,L,npos,hL,ha⟩ := hz.polarized
  have hp : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨V,e,u⟩ := z.climate.vertical L
  let p := RealCoeff.of V.div
  let d := - ((n : ℝ)⁻¹ • p)
  have de : n • (-d) = p := by
    dsimp [d]
    rw [neg_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp]
  refine ⟨d, ?_, n,npos,V,de, by rwa [e]⟩
  unfold Model.Captures
  apply nsmul_right_injective npos.ne'
  dsimp only
  rw [← map_nsmul, ← neg_neg (n • d), ← smul_neg, de, map_neg, neg_eq_iff_eq_neg]
  refine (VHeight.ofDivR_of V.div).trans ((VHeight.ofDiv_bare V.div).symm.trans ?_)
  rw [u]; exact hL

variable [ChartedAPI R.k] [AmpleAPI] [LandAPI S] [SwayAPI S]

omit [AirAPI S] [ClimateAPI S] in
public lemma Layer.Valid.makes
    (v : O.Valid) (hv : h.Verdant) (i : Layer.Keeps N m h) :
    ∃ M : Model O T, M.Nice ∧ M.Loose N ∧ h.IsModel M.map := by
  obtain ⟨M,z,l,a,e,-,hz⟩ := (v.seed_nice T).make (O.seedSlack T N m)
    (h := h) hv i
  have : a.map = M.map := by
    have j := a.over
    rw [e] at j
    exact j
  rw [this] at hz
  exact ⟨M,z,l,hz⟩

variable [AnchorAPI R.k] {F : FieldOver R.toGround} {t : unitBall F.K}


omit [ClimateAPI S] [SwayAPI S] in
public lemma Layer.AtNudge.keeps (v : O.Valid) (hv : h.Verdant)
    (h₀ : t ≠ 0) (h₁ : ‖t‖ < 1)
    (inv : Layer.AtNudge t h N m) :
    Layer.Keeps N m h := by
  let M := O.seed T
  let s := O.seedSlack T N m
  let L : Link M.farm.job := (vane T N M.jobLift m).link s.drift
  have q : L.Fine := ((v.seed_nice T).test s).toFine
  let a : L.job.param.Away (O.param T) L.src := L.away
  let b : L.job.param.Away (O.param T) L.dst := q.away
  have atls : ∀ p : L.job.space.Pt, ∃ (A : R.Alg) (f : Spec A ⟶ L.job.space),
      Etale f ∧ p ∈ Set.range (ptMap f) := by
    intro p; obtain ⟨_,_,-,-,w⟩ := q.normal p; exact ⟨_,_,w⟩
  have sa := hv.pull_of_atlas a atls
  have sb := hv.pull_of_atlas b atls
  let K := F.naturalEnv
  have : IsAlgClosed K.K :=
    IsAlgClosed.of_ringEquiv F.K K.K (RingEquiv.refl _)
  have hp : 0 < K.val (K.ι t) := by
    change 0 < -Real.log ‖t‖ / 1
    rw [div_one,neg_pos]; exact Real.log_neg (norm_pos_iff.mpr h₀) h₁
  have test (y : sway T N M.jobLift m K.R) hy (e : L.job.param.val y = t) :
      VHeight.pull b h K ⟨y,hy⟩ = VHeight.pull a h K ⟨y,hy⟩ :=
    inv y.src.1 e y.src.2 y.actor y.fits _ _
  have eq := le_antisymm
    (sa.anchor_le q.charted K t h₀ hp sb (fun y hy e => (test y hy e).ge))
    (sb.anchor_le q.charted K t h₀ hp sa (fun y hy e => (test y hy e).le))
  intro A x e actor fits hx _
  let y : sway T N M.jobLift m A.R := ⟨(x,e),actor,fits⟩
  exact congrArg (· A ⟨y,hx⟩) eq
end

public theorem billow (R : Roster)
    [ChartedAPI R.k] [AmpleAPI] [AnchorAPI R.k]
    [∀ S : Shape R, LandAPI S]
    [∀ S : Shape R, SwayAPI S]
    [∀ S : Shape R, AirAPI S]
    [∀ S : Shape R, ClimateAPI S] :
    BuildAPI R where
  build v hv h₀ h₁ inv := by
    obtain ⟨M,z,l,hz⟩ := v.makes hv (inv.keeps v hv h₀ h₁)
    exact ⟨M,z,l,z.harvest hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
