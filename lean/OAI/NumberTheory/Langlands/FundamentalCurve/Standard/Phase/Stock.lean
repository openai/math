module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Events

/-!
# Cheap phase carriers on singletons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Shadow Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]


/-- Rank and degree scaling of translation. -/
class Rolls : Prop where
  scales (z : T.Z) : (T.high.D.translate false z).g.Scales 1
  cost (z : T.Z) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ X, ((T.high.D.translate false z).bundle X).deg = d * X.deg

/-- How floors are allowed to depend on deletion and quotient. -/
def Safe (q : LieQuotient T.K) (b : Nat.Primes → ℝ) : Prop :=
  ∀ ⦃S⦄, Clear T.canvas S q → ∀ p ∈ S.val, b p = 0

/-- Equivariance and depth. -/
structure Live (u : T.canvas.Dial) : Prop where
  cov {e} : Thin e → ∀ k : T.K,
    T.high.score.tr (1,k) (u e) = u ((· * k⁻¹) ⁻¹' e)
  floor (q : LieQuotient T.K) :
    ∃ b, Safe T q b ∧ ∀ e, Through q e → Floor T b (u e)

variable {T} {X Y : T.high.H.Bundle} {w v : B.pool.Word}

variable (T)

/-- Exhibit for an operator dial. -/
structure Clip (u : T.canvas.Dial) where
  w : B.pool.Word
  X : T.high.H.Bundle
  reel : Reel T.K X
  camera : Camera T.high X w
  shot {e} : Thin e → camera.see (reel.proj e) = u e
  live : Live T u

/-- Carriers for simultaneous labeling at all deletions. -/
def Stock (i : B.pool.I) (u : T.canvas.Dial) :=
  ∃ a : Clip T u, a.w.rows = {i}

variable {T} {u : T.canvas.Dial}

lemma Live.rat (l : Live T u) {e} (h : Thin e) : T.high.score.rat (u e) := by
  obtain ⟨q,a⟩ := h
  obtain ⟨_,_,b⟩ := l.floor q
  exact (b _ a).rat

lemma Live.advance (l : Live T u) (t p) :
    Live T (T.canvas.advance u t p) := by
  let z : T.Z := time T.canvas.G t
  let s := T.high.score
  change Live T (fun e => B.model.move p (s.tr z (u e)))
  refine ⟨fun {e} h k => ?_,fun q => ?_⟩
  · have c : z * (1,k) = (1,k) * z := by ext <;> simp [z,time]
    change s.tr _ (B.model.move p (s.tr z (u e))) = _
    rw [(s.pres_move p).tr _ (s.rat_tr _ (l.rat h)),← s.tr_mul _ _ (l.rat h),c,
      s.tr_mul _ _ (l.rat h)]
    rw [← l.cov h k]
  · obtain ⟨b,a,f⟩ := l.floor q
    refine ⟨_,fun _ h p i => ?_,fun e h => ((f _ h).tr z).move p⟩
    rw [Pi.smul_apply,a h p i,smul_zero]

lemma Stock.advance [Rolls T] {i} (h : Stock T i u) (t) (p : B.pool.Move) :
    Stock T (p i) (T.canvas.advance u t p) := by
  obtain ⟨a,r⟩ := h
  let z : T.Z := time T.canvas.G t
  let m := T.high.D.translate false z
  obtain ⟨d,o,g⟩ := Rolls.cost z
  refine ⟨⟨_,_,a.reel.transfer m.toAddMap o g (Rolls.scales z),
    (a.camera.advance z).move p, ?_, a.live.advance t p⟩,?_⟩
  · intro e t
    change _ = B.model.move p (T.high.score.tr z (u e))
    rw [Camera.see_move,← a.shot t]
    exact congrArg _ (a.camera.see_advance _ (a.reel.rat t))
  · change (a.w.move p).rows = _
    simp [r]

lemma Clip.univ (a : Clip T u) : u Set.univ = 1 := by
  rw [← a.shot .univ,a.reel.univ,a.camera.see_aid]

lemma Clip.emits (a : Clip T u) (S) : Emits S u where
  univ := a.univ
  empty := by rw [← a.shot .empty,a.reel.empty,a.camera.see_zero]
  compl h := by
    rw [← a.shot h.thin, ← a.shot h.thin.compl,a.reel.compl h.thin,
      Camera.see_sub,Camera.see_aid]
  inter h g := by
    rw [← a.shot h.thin, ← a.shot g.thin, ← Camera.see_seq,
      a.reel.inter g.thin h.thin,Set.inter_comm,a.shot (h.inter g).thin]

lemma Clip.mem (a : Clip T u) {e} (h : Thin e) : u e ∈ B.model.onWord a.w.rows :=
  a.shot h ▸ a.camera.mem _

lemma Stock.unary [Meshes] {i} (h : Stock T i u) (S) :
    (notes T.canvas).Unary S i u := by
  obtain ⟨a,r⟩ := h
  refine ⟨(a.emits S).tests,fun t => ?_,fun t g => (a.emits S).commute t g,?_,
    fun t => a.live.cov (Shown.thin t)⟩
  · rw [← r]; exact a.mem (Shown.thin t)
  · rintro _ ⟨q,c,t⟩
    obtain ⟨_,s,f⟩ := a.live.floor q
    exact (f _ t).hard (s c)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
