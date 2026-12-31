module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tunes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Mute
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps

/-!
# From crafted tunes to literal attainment
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level}

attribute [local instance low] InnerProductSpace.complexToReal

open Forms
variable [SecondCountableTopology T.K]
variable [B.Valid] [T.Valid] [HaveHeightSpectrum]
variable [Points B.k] [Points.FramesAPI B.k] [L.CoreScores]

variable {P : Permission L.ground.Z}
variable {s : ListOn P} {t : Tens P.n L.height} {h ρ : Profiles P}
variable {d₀ : Dial} {ε : ℝ} {D : Trop B.k (Screen L P.n)} {N : ℕ}

omit [B.Valid] [T.Valid] [HaveHeightSpectrum] [Points B.k]
  [Points.FramesAPI B.k] [L.CoreScores] in
lemma Tune.recorded (hd : Tune t d₀ (ε/4) D) (he : 0 < ε) (hn : 0 < N)
    {x y : Screen L P.n} (pass : Passes s N h (ε • ρ) x y)
    (quiet : Quiet s (N • D) x y (N * ε)) :
    Recorded s t h ρ d₀ ε := by
  obtain ⟨d,_,f,w,X,a,R,A,α,z,r,tuned,pivot,rfl,close,hx,hy⟩ := hd x y
  refine ⟨N,d,_,f.repeats N,w,X,a,R,A,α,z,r,⟨x,hx⟩,⟨y,hy⟩,hn,tuned,pivot,?_,pass,?_⟩
  · rw [Script.tensor_repeats, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (N : ℝ) ≠ 0)]
    exact close.trans (by linarith)
  · rw [Roll.sound, Script.song_repeats, map_nsmul]
    exact quiet

abbrev mainPanel (P : Permission L.ground.Z) := (house L).full (room L P.n)

variable [(orders P).Law] [Points.HeightAPI B.k]

theorem attained (prices : Prices L.metering (room L P.n)) (craft : Crafted L)
    (mute : Muting P) (tail : Repeal P)
    (aligned : Aligned (orders P) (board P) (mainPanel P) L.metering t h) :
    Attained t h := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  obtain ⟨s,ρ,a⟩ := aligned
  obtain ⟨s',le,st,m⟩ := mute s
  refine ⟨s',ρ,st,a.nonneg,a.fit.trans le,a.fits.trans le,fun d₀ ε he => tail ?_⟩
  obtain ⟨D,x,tune,hd,hx⟩ := craft _ P.pos t d₀ (ε/4) (by positivity)
  obtain ⟨N,u,hn,test,slim⟩ := rechoose a prices he hx hd
  have soft : Soft s (N • D) u (N * ε) := by
    intro p j
    exact lt_of_le_of_lt (slim p j) (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  obtain ⟨y,z,pass,quiet⟩ := m test soft
  exact tune.recorded he hn pass quiet

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
