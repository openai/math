module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tempo
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Award at a fixed slot, by a horizontal limit
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Schatten
attribute [local instance low] InnerProductSpace.complexToReal
open Topology

variable {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι]
variable {F : Parade B.P r q.G d}
variable {x : ι → d → GaussRat} {y : ι → e → GaussRat}
variable {u v : ι → (lie q).harmonic} {w : ℝ} {f g : Profile q.G}

variable {G : ℕ → Diagram e (lie q).H.B} {V : ℕ → ι → (lie q).harmonic}

public lemma Rhythm.limitDrop (a : Rhythm l u x F) (b : Cantus v y G V) (hw : 0 < w) :
    Tendsto (fun n => B.heightScalar.stripDrop (F.T w) ((lie q).realDiagram (G n))
      (F.domain w) x y) atTop (𝓝 (‖glis (lie q).harmonic.quat (spread u v)‖^2)) := by
  rw [norm_glis_spread_sq]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  simp_rw [a.chord hw,a.skew hw]
  have e : (⟪u i,u j⟫_ℂ * star ⟪v i,v j⟫_ℂ).re =
      (⟪u j,u i⟫_ℂ * star ⟪v j,v i⟫_ℂ).re := by
    rw [← Complex.conj_re, map_mul, inner_conj_symm]
    congr 2; simp
  rw [Complex.add_re,e,← Complex.add_re]
  exact (Complex.continuous_re.tendsto _).comp
    (((b.chord i j).star.const_mul _).add ((b.skew i j).star.const_mul _))

public lemma Cantus.limitSpread (b : Cantus v y G V) (u) :
    Tendsto (fun n => spread u (V n)) atTop (𝓝 (spread u v)) :=
  tendsto_finsetSum _ fun i _ =>
    (((PTensor.tmul ℝ (u i)).continuous.tendsto _).comp (b.vec i)).const_smul (2:ℕ)

public lemma Rhythm.limitResidue (a : Rhythm l u x F) (b : Cantus v y G V) (hw : 0 < w) (τ) :
    Tendsto (fun n => residue F w ((lie q).realDiagram (G n)) x y u (V n) τ)
      atTop (𝓝 (2 * dist (spread u v) τ ^ 2)) := by
  have h := (a.limitDrop b hw).sub
    ((((glis (lie q).harmonic.quat).continuous.tendsto _).comp
      (b.limitSpread u)).norm.pow 2)
  rw [sub_self] at h
  have k := ((((b.limitSpread u).dist (tendsto_const_nhds (x := τ))).pow 2).const_mul 2).add h
  rw [add_zero] at k
  exact k

omit [Fintype ι] in
public lemma Cantus.limitReliance (b : Cantus v y G V) (i) :
    Tendsto (fun n => (lie q).reliance ((lie q).realDiagram (G n)) (y i) (v i))
      atTop (𝓝 0) := by
  simp_rw [reliance, b.hits _ i]
  change Tendsto (fun n => _ + _ - 2 * ⟪v i,V n i⟫_ℝ) _ _
  have e : ⟪v i,v i⟫_ℝ + ‖v i‖^2 - 2 * ⟪v i,v i⟫_ℝ = 0 := by
    rw [real_inner_self_eq_norm_sq]; ring
  rw [← e]
  exact ((((Complex.continuous_re.tendsto _).comp (b.chord i i)).add_const _).sub
    ((tendsto_const_nhds.inner (𝕜 := ℝ) (b.vec i)).const_mul 2))

public lemma Rhythm.limitBlot (a : Rhythm l u x F) (b : Cantus v y G V)
    (hf : l.Badge f) (hm : 0 < f.mass) (w) :
    Tendsto (fun n => blot u v
      (fun i => (lie q).reliance (F.slot w f) (x i) (u i))
      (fun i => (lie q).reliance ((lie q).realDiagram (G n)) (y i) (v i)))
      atTop (𝓝 (∑ i, 2 * (√((lie q).pulse f (u i)) * ‖v i‖))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  dsimp only
  rw [a.beat _ hf hm]
  refine Tendsto.const_mul _ ?_
  simpa using (((b.limitReliance i).sqrt.const_mul (‖u i‖ + √((lie q).pulse f (u i)))).const_add
     (√((lie q).pulse f (u i)) * ‖v i‖))

variable [HaveMotionSpectrum] [ModesTheory.{0}] [SetupPricesAPI]

public lemma Tempo.win {S} (h : Tempo l S) (s : l.RunSetup (T.motion q))
    {τ} {δ : ℝ} (hf : l.Badge f) (hm : 0 < f.mass)
    (hc : 2 * l.slotCost f ≤ δ * f.mass)
    (hg : l.Badge g) (p : (lie q).Pays τ g)
    (k : ∀ i, u i ∈ S)
    (hr : 2 * dist (spread u v) τ ^ 2 < δ * f.mass)
    (hb : (∑ i, 2 * (√((lie q).pulse f (u i)) * ‖v i‖)) + dist (spread u v) τ < δ) :
    Award l f g τ δ := by
  obtain ⟨d,_,x,F,a⟩ := h.rhythm k
  obtain ⟨e,_,y,G,V,b⟩ := h.cantus v
  have pw := add_pos_of_pos_of_nonneg hm g.mass_nonneg
  obtain ⟨n,rain,aim⟩ := (((a.limitResidue b pw τ).eventually (gt_mem_nhds hr)).and
    (((a.limitBlot b hf hm (f.mass + g.mass)).add_const _).eventually (gt_mem_nhds hb))).exists
  exact ⟨d,e,ι, inferInstance,inferInstance,inferInstance,u,v,x,y,F,G n,a.valid,a.grows,
    b.horizontal n,b.rank n,fun z eq => rain_right_le s a.hears (b.hits n)
      hf hg z (a.right hf z) eq p hc rain.le,aim.le⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
