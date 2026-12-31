module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PortWarp
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.PortMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.FlatTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RopeApprox
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # A clock tracking all ports -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


open WireSys WinRead

structure Clock.Tracks [RankQuotients.{0}] (y i : J) (c : T.Clock J) : Prop where
  hi : i ≠ y
  same (P : T.Port y i) (ζ : P.Pt) (s : ℝ) :
    (c.read (P.addr ζ) s).Same (P.read ζ s)
  line (z) : WinRead.Lines (c.read z)
  tangent (z) : Tangent (c.read z) (T.const y) (c.res z)

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem Port.same (P Q : T.Port y i) (ζ : P.Pt) (η : Q.Pt) (e : P.addr ζ = Q.addr η) (s) :
    (P.read ζ s).Same (Q.read η s) := by
  have k : Warp (P.read ζ) (Q.read η) (fun x => x) (scale (1:T.Z)) :=
    P.warp ζ Q η (.id _) 1 1 (fun h => h) (fun _ => by simp) (fun _ => by simp) (by simp [e])
  intro W I X t x a
  simpa using (k.val s t x a).symm

private theorem attained_const (T : Tower B) [T.Valid] [SecondCountableTopology T.K] (y : J) :
    (T.const y).sys.Attained := by
  exact ((T.actionAt y).attainClosed_fix _).attained

private theorem Port.exists_tangent (P : T.Port y i) (ζ : P.Pt) :
    ∃ r, Tangent (P.read ζ) (T.const y) r := by
  have := attained_const T y
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  apply tangent_of_flat (K := (T.axis y).range) (P.line ζ).good (P.lights ζ)
  · rintro X _ ⟨x,rfl⟩
    exact ⟨_, T.axis_const P.hi.symm _, P.matches_axis ζ x⟩
  · exact A.flatDense_of_rungs (fun l _ x =>
      Eventually.of_forall fun s => l.flat A (P.sound ζ A s) x)

theorem exists_tracks (T : Tower B) [T.Valid] [SecondCountableTopology T.K] (hi : i ≠ y) :
    ∃ c : T.Clock J, c.Tracks y i := by
  choose P ζ e using Port.exists_point T hi
  choose r t using fun z => (P z).exists_tangent (ζ z)
  refine ⟨⟨fun z => (P z).read (ζ z), r⟩, hi, ?_, fun z => (P z).line _, t⟩
  exact fun Q η s => (P _).same Q _ η (e _) s

namespace Clock.Tracks
variable {c : T.Clock J} (h : c.Tracks y i)
include h

theorem sound (A : T.Atlas) [A.Valid] (z s) :
    Atlas.SoundBook (A.page y y) (c.read z s).sp := by
  obtain ⟨P,ζ,rfl⟩ := Port.exists_point T h.hi z
  exact (P.sound ζ A s).same (Same.symm (h.same P ζ s))

omit [SecondCountableTopology T.K] in
theorem port_tangent (P : T.Port y i) (ζ : P.Pt) :
    Tangent (P.read ζ) (T.const y) (c.res (P.addr ζ)) where
  good := (P.line ζ).good
  lights := P.lights ζ
  mem := (h.tangent _).mem
  matches' x := ((h.tangent _).matches' x).congr fun d =>
    congrArg (· / d) (Same.dist_sp (h.same P ζ d) ..)

theorem res_axis (z) (x : T.unary.pred X) :
    c.res z (T.axis y x) = T.axis i (T.D.action.act z x) := by
  obtain ⟨P,ζ,rfl⟩ := Port.exists_point T h.hi z
  exact (h.port_tangent P ζ).unique (P.matches_axis ζ x) (T.axis_const h.hi.symm _)

theorem warp {y' i' : I} {c' : T.Clock I} (k : c'.Tracks y' i')
    (f : (T.prod J).Emb (T.prod I)) (a g : T.Z)
    (hc : ∀ {X} {x : (T.prod J).pred X}, (T.const y).mem x → (T.const y').mem (f x))
    (hi : ∀ {X} (x : T.unary.pred X), f (T.axis i x) = T.axis i' (T.D.action.act a x))
    (hy : ∀ {X} (x : T.unary.pred X), f (T.axis y x) = T.axis y' (T.D.action.act g x))
    (z : T.Z) :
    Warp (c.read z) (c'.read (g⁻¹ * z * a)) f.app (scale g) := by
  obtain ⟨P,ζ,rfl⟩ := Port.exists_point T h.hi z
  obtain ⟨Q,η,e⟩ := Port.exists_point T k.hi (g⁻¹ * P.addr ζ * a)
  rw [← e]
  refine ⟨scale_pos g, ?_⟩
  intro s X V L t x u
  rw [k.same Q η, h.same P ζ]
  exact (P.warp ζ Q η f a g hc hi hy e).val s t x u

theorem warp_act (v : J → T.Z) (z : T.Z) :
    Warp (c.read z) (c.read ((v y)⁻¹ * z * v i)) (T.act v).app (scale (v y)) :=
  h.warp h _ _ _ (fun m => (T.act_mem_const ..).mpr m) (T.act_axis v _) (T.act_axis v _) z

theorem res_act (v : J → T.Z) (z : T.Z) (x : (T.prod J).pred X) :
    c.res ((v y)⁻¹ * z * v i) (T.act v x) = T.act v (c.res z x) :=
  (h.tangent _).unique ((h.warp_act v z).send ((h.tangent _).matches' _))
    ((T.act_mem_const ..).mpr ((h.tangent _).mem _))

theorem warp_reindex (g : J ↪ I) {c' : T.Clock I} (k : c'.Tracks (g y) (g i)) (z : T.Z) :
    Warp (c.read z) (c'.read z) (T.reindex g).app 1 := by
  simpa using h.warp k (T.reindex g) 1 1 (fun m => (T.reindex_mem_const ..).mpr m)
    (fun x => by simp [T.reindex_axis]) (fun x => by simp [T.reindex_axis]) z

theorem res_reindex (g : J ↪ I) {c' : T.Clock I} (k : c'.Tracks (g y) (g i))
    (z : T.Z) (x : (T.prod J).pred X) :
    c'.res z (T.reindex g x) = T.reindex g (c.res z x) :=
  (k.tangent _).unique ((h.warp_reindex g k z).send ((h.tangent _).matches' _))
    ((T.reindex_mem_const ..).mpr ((h.tangent _).mem _))

theorem warp_i (z a : T.Z) :
    Warp (c.read z) (c.read (z*a)) (T.actAt i a).app 1 := by
  classical
  simpa [T.actAt_eq, h.hi, h.hi.symm] using h.warp_act (T.here i a) z

end Clock.Tracks
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
