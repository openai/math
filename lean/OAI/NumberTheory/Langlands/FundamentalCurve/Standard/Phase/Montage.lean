module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Tandem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Camera.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.CastLab

/-!
# Relative phases in one display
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


open Set

/-- Two carrier clips combined on a pair of disjoint words. -/
structure Montage (u v : T.canvas.Dial) (I : Finset B.pool.I) where
  a : Clip T u
  b : Clip T v
  apart : Disjoint a.w.rows b.w.rows
  rows : (a.w.pair b.w apart).rows = I
  m : Langlands.Meter (a.X.tensor b.X).Cut (T.K × T.K)
  duet : Duet a.reel b.reel m

namespace Montage

variable {T} {u v : T.canvas.Dial} {I : Finset B.pool.I} (P : Montage T u v I)

abbrev cam := P.a.camera.pair P.b.camera P.apart
abbrev read := P.cam.shot P.m

def relative : T.canvas.Dial :=
  fun e => P.read (ratio ⁻¹' e)

lemma mem (e) : P.relative e ∈ B.model.onWord I := by
  have h := P.cam.mem (P.m.proj (ratio ⁻¹' e))
  rw [P.rows] at h
  exact h

variable {e d : Set T.K}

lemma rect (h : Thin e) (g : Thin d) : P.read (e ×ˢ d) = u e * v d := by
  rw [read, Camera.shot,P.duet h g,cam,Camera.see_pair,
    P.a.shot h,P.b.shot g]

lemma fst (h : Thin e) : P.read (Prod.fst ⁻¹' e) = u e := by
  rw [← Set.prod_univ, P.rect h .univ,P.b.univ,mul_one]

lemma snd (h : Thin e) : P.read (Prod.snd ⁻¹' e) = v e := by
  rw [← Set.univ_prod, P.rect .univ h,P.a.univ,one_mul]

lemma emits (S) : Emits S P.relative where
  univ := P.cam.shot_univ _
  empty := P.cam.shot_empty _
  compl h := P.cam.shot_compl _ (h.thin.measurableSet.preimage measurable_ratio)
  inter h g := (P.cam.shot_inter _ (h.thin.measurableSet.preimage measurable_ratio)
    (g.thin.measurableSet.preimage measurable_ratio)).symm

lemma simultaneous {c} (h : Thin e) (g : Thin d) (k : Thin c)
    (nz : u e * v d * P.relative c ≠ 0) :
    ∃ x ∈ e, ∃ y ∈ d, x * y⁻¹ ∈ c := by
  rw [← P.rect h g,relative,← P.cam.shot_inter _
    (h.measurableSet.prod g.measurableSet) (k.measurableSet.preimage measurable_ratio)] at nz
  have : (e ×ˢ d ∩ ratio ⁻¹' c).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun a => nz (by rw [a, Camera.shot_empty]))
  exact let ⟨_,⟨l,m⟩,n⟩ := this; ⟨_,l,_,m,n⟩

variable [Meshes] {S : Cof}

abbrev cells (S : Cof) (z : T.canvas.Dial) := (notes T.canvas).cells S z

private lemma builds {q : LieQuotient T.K} (c : Clear T.canvas S q)
    (z : T.canvas.Dial) {f : T.K × T.K → T.K} (mf : Measurable f)
    (a : ∀ e, Thin e → P.read (f ⁻¹' e) = z e)
    {U : Set (q.G × q.G)} (h : MeasurableSet U) :
    T.canvas.Builds (cells S z ∪ cells S v)
      (P.read ((fun x => (q.proj (f x), q.proj x.2)) ⁻¹' U)) := by
  have m := q.proj.continuous.measurable
  have b : Measurable (fun x => (q.proj (f x), q.proj x.2)) :=
    (m.comp mf).prodMk (m.comp measurable_snd)
  refine P.cam.rectScreen _ b b (receives_builds T _) (fun E D h g => ?_) h
  have i := Through.of q h
  have j := Through.of q g
  change T.canvas.Builds _ (P.read (f ⁻¹' (q.proj ⁻¹' E) ∩ Prod.snd ⁻¹' (q.proj ⁻¹' D)))
  have eq : P.read _ = z (q.proj ⁻¹' E) * v (q.proj ⁻¹' D) :=
    (P.cam.shot_inter P.m (i.measurableSet.preimage mf) (j.measurableSet.preimage measurable_snd)).trans
      (congrArg₂ (· * ·) (a _ i.thin) (P.snd j.thin))
  rw [eq]
  intro r o
  exact ⟨_,mul_mem
    (Algebra.subset_adjoin (.inl ⟨_,⟨_,c,i⟩,rfl⟩))
    (Algebra.subset_adjoin (.inr ⟨_,⟨_,c,j⟩,rfl⟩)),
    by simpa using o.le⟩

lemma forward (h : Shown T.canvas S e) :
    T.canvas.Builds (cells S u ∪ cells S v) (P.relative e) := by
  obtain ⟨q,c,E,t,rfl⟩ := h
  have : ratio ⁻¹' (q.proj ⁻¹' E) =
      (fun x => (q.proj x.1, q.proj x.2)) ⁻¹' (ratio ⁻¹' E) := by ext; simp [ratio]
  rw [relative,this]
  exact P.builds c u measurable_fst (fun _ => P.fst)
    (t.measurableSet.preimage measurable_ratio)

lemma backward (h : Shown T.canvas S e) :
    T.canvas.Builds (cells S P.relative ∪ cells S v) (u e) := by
  rw [← P.fst h.thin]
  obtain ⟨q,c,E,t,rfl⟩ := h
  have : Prod.fst ⁻¹' (q.proj ⁻¹' E) =
      (fun x => (q.proj (ratio x), q.proj x.2)) ⁻¹' ((fun y => y.1 * y.2) ⁻¹' E) := by
    ext; simp [ratio]
  erw [this]
  exact P.builds c _ measurable_ratio (fun _ _ => rfl)
    (t.measurableSet.preimage (measurable_fst.mul measurable_snd))

/-- On ratio-through-q cells, fog witnesses use a *single* floor for
all realizations and translations. -/
lemma haze (q : LieQuotient T.K) :
    ∃ b, Safe T q b ∧ ∀ k e, Through q e →
      fog T (Chip T I b k) (P.relative e) (P.relative e) := by
  obtain ⟨x,s,l⟩ := P.a.live.floor q
  obtain ⟨y,t,h⟩ := P.b.live.floor q
  refine ⟨x+y,fun _ c p m => by rw [Pi.add_apply,s c p m,t c p m,add_zero],?_⟩
  rintro k _ ⟨U,a,rfl⟩
  let g := fun p : T.K × T.K => (p.1 * k⁻¹,p.2 * k⁻¹)
  have m := measurable_test q
  have n : Measurable (test q ∘ g) := m.comp
    ((measurable_fst.mul measurable_const).prodMk (measurable_snd.mul measurable_const))
  have eq : ratio ⁻¹' (q.proj ⁻¹' U) = test q ⁻¹' (ratio ⁻¹' U) := by
    ext; simp [ratio,test]
  have eq' : ratio ⁻¹' (q.proj ⁻¹' U) = (test q ∘ g) ⁻¹' (ratio ⁻¹' U) := by
    ext; simp [ratio,test,g,mul_assoc]
  unfold relative
  nth_rw 1 [eq]
  rw [eq']
  refine P.cam.rectScreen P.m m n (chip_fog ..) (fun E D b c => ?_)
    (a.measurableSet.preimage measurable_ratio)
  have p := Through.of q b
  have r := Through.of q c
  let d := q.proj ⁻¹' E
  let e := q.proj ⁻¹' D
  refine exactFog ⟨?_,?_,?_⟩
  · have hh := P.cam.mem (P.m.proj (d ×ˢ e))
    rw [P.rows] at hh
    exact hh
  · change Floor T _ (P.read (d ×ˢ e))
    rw [P.rect p.thin r.thin]
    exact (l _ p).mul (h _ r)
  · change T.high.score.tr (1,k) (P.read (d ×ˢ e)) =
      P.read (((· * k⁻¹) ⁻¹' d) ×ˢ ((· * k⁻¹) ⁻¹' e))
    rw [P.rect p.thin r.thin, P.rect (p.thin.slide _) (r.thin.slide _),
      T.high.score.mul.tr _ (l _ p).rat (h _ r).rat,P.a.live.cov p.thin,P.b.live.cov r.thin]
    rfl

variable [ResolutionAPI false] [B.R.Spot] [T.WireTransition] [T.high.H.Coherent]

lemma scalar (v' : Veil T) (h : Shown T.canvas S e) :
    T.canvas.X.OK S.val (P.relative e) := by
  obtain ⟨q,c,l⟩ := h
  obtain ⟨b,s,f⟩ := P.haze q
  exact background T v' (s c) (P.mem _) (P.cam.see_rat (P.duet.rat l.thin)) (fun k => f k _ l)

end Montage

variable [Meshes]

variable [ResolutionAPI false] [B.R.Spot] [T.WireTransition] [T.high.H.Coherent]

lemma stock_pair (hv : Veil T) {i j u v} (m : Stock T i u) (n : Stock T j v)
    (ne : i ≠ j) (S) : ∃ w, (notes T.canvas).Pair S i j u v w := by
  obtain ⟨a,r⟩ := m
  obtain ⟨b,s⟩ := n
  obtain ⟨p,d⟩ := duet_exists a.reel b.reel
  classical
  let P : Montage T u v {i,j} :=
    ⟨a,b,by simp [r,s,ne],by simp [r,s],p,d⟩
  exact ⟨P.relative,(P.emits S).tests,fun _ => P.mem _,fun t => P.scalar hv t,
    fun t g h => P.simultaneous (Shown.thin t) (Shown.thin g) (Shown.thin h),
    fun t => P.forward t,fun t => P.backward t⟩

lemma casting [Rolls T] (hv : Veil T) (h : ∃ i u, Stock T i u) :
    ∃ L, Casting T L :=
  ⟨⟨notes T.canvas,Stock T,h,Stock.advance,Stock.unary,stock_pair T hv⟩,
    Iff.rfl,Iff.rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
