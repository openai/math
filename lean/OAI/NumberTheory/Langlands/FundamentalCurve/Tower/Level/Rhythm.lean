module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tempo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Clef
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cantus
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Playing the vertical part
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
attribute [local instance low] InnerProductSpace.complexToReal
variable {d ι : Type} [Fintype d] {x : ι → d → GaussRat} {u : ι → (lie q).harmonic}
variable {w : (d → ℂ) →ₗ[ℂ] (lie q).harmonic} {F : Parade B.P r q.G d}

section
variable (rF : F.Realizes l (T.motion q) B.heightScalar (close := true) w)
variable (k : F.Facts l B.heightScalar) (e : ∀ i, w (nc (x i)) = u i)
include rF k e

private lemma hears : Hears l F x u := by
  intro t f hf i
  rw [k.rank _ hf.ok]
  rcases f.mass_nonneg.eq_or_lt with z | p
  · have m : f.mean (lie q).heightRep = 0 :=
      (Profile.mean_congr (q := 0) _ (f.mass_eq_zero_iff.mp z.symm)).trans (Profile.mean_zero _)
    rw [m, ← z,zero_smul]; rfl
  · rw [← e,← Complex.coe_smul]
    exact rF.vec t hf.ok p _

private lemma beat (v) {f} (hf : l.Badge f) (hp : 0 < f.mass) (i) :
    (lie q).reliance (F.slot v f) (x i) (u i) = (lie q).pulse f (u i) := by
  have h := hears rF k e v f hf i
  rw [k.rank _ hf.ok] at h
  have b : B.heightScalar.vec (F.slot v f) (nc (x i)) =
      (f.mass⁻¹ • f.mean (lie q).heightRep (u i)).val := by
    change _ = f.mass⁻¹ • (f.mean _ (u i)).val
    rw [← h,inv_smul_smul₀ hp.ne']
  rw [reliance,pulse,b,k.slot_gram_score rF.shift_eq v hf.ok hp,e,
    inner_self_eq_norm_sq_to_K,mul_div_assoc]
  congr 2
  change ((‖u i‖:ℂ)^2 * _).re = _
  rw [← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end

variable [ParadeAPI] [ParadeLiftAPI]
variable (s : l.RunSetup (T.motion q)) (v : B.heightScalar.Valid)
variable (a : TapeAgreement l (T.motion q) B.heightScalar true)
include s v a

private lemma toRhythm
    (rF : F.Realizes l (T.motion q) B.heightScalar (close := true) w)
    (e : ∀ i, w (nc (x i)) = u i)
    (c : ∀ i, u i ∈ coveredModes (lie q).heightRep (LinearMap.range w))
    {z : d → GaussRat} (p : w (nc z) ≠ 0) : Rhythm l u x F := by
  classical
  have k := ParadeAPI.facts s v rF.toValid
  refine ⟨rF.toValid,?_,hears rF k e,?_,?_,fun _ => beat rF k e _,?_⟩
  · refine ⟨1 + Width.sq z, Width.positive_one.add_nonneg (Width.nonneg_sq _), ?_⟩
    rw [rF.toValid.score.add]
    apply add_pos_of_nonneg_of_pos (rF.toValid.score.nonneg Width.positive_one.nonneg)
    rw [rF.shift_eq, score_sq]
    exact pow_pos (norm_pos_iff.mpr p) _
  · intro w hw i j
    rw [(a rF hw).gram, e, e]
  · intro w hw i j
    rw [(a rF hw).omega (.inl (by rw [e]; exact c i)), e, e]
    exact (lie q).omega_harmonic _ _
  · intro f hf t
    have b := (ParadeLiftAPI.liftKit s v rF.toValid true).pennant 0
    exact ⟨b.slotOK_right hf.ok t, hf.lsc.comp (continuous_id.mul_const _)⟩

public lemma hasRhythm [Nontrivial (lie q).height] [Fintype ι]
    (f : FixedClaims l (T.motion q) B.heightScalar)
    (h : ∀ i, u i ∈ Clef (lie q).heightRep) :
    ∃ (d : Type) (_ : Fintype d) (x : ι → d → GaussRat), ∃ F, Rhythm l u x F := by
  obtain ⟨b,p⟩ := exists_ne (0 : (lie q).height)
  obtain ⟨S,F,c⟩ := Clef.cover h
  let := F.fintype
  obtain ⟨x,w,e⟩ := keyRows (Sum.elim u (Sum.elim (fun y : S => y.val) (fun _ : Unit => b)))
  obtain ⟨A,rA⟩ := f.parade (close := true) w
  exact ⟨_,inferInstance,fun i => x (.inl i),A,
    toRhythm s v a rA (fun i => e (.inl i))
      (c _ fun y hy => ⟨_, e (.inr (.inl ⟨y,hy⟩))⟩)
      ((e (.inr (.inr ()))).trans_ne p)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
