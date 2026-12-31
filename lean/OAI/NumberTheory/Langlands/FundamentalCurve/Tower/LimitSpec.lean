module

public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.UnionOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import Mathlib.Tactic.Linarith

/-!
# Full spectrum from Lie spectra

Show points agree when restrictions agree on every Lie quotient:
wire shadings agree there and extend by density.
Surjectivity down to each Lie level is given by the Lie lifting theorem.
The inverse limit and kernel-fiber statements now follow by compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith WireSys.SubRightAct
open Set Filter Topology

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

abbrev actor (q : LieQuotient T.K) := (T.motion q).D
abbrev rd (q : LieQuotient T.K) := T.D.res (T.actor q)
abbrev timeProj (q : LieQuotient T.K) := (TimeGroup.map q.proj).toMonoidHom

structure Star : Prop where
  top : T.D.Bright
  star (q) : (T.actor q).Bright
  good (q) : (T.actor q).Structured
  change {q r} (le : q ≤ r) : (T.actor r).QuotientPoints (T.actor q)
    (TimeGroup.map (LieQuotient.projOfLE le)).toMonoidHom
  complete : T.Complete


namespace Star

variable {T} (h : T.Star) {q r : LieQuotient T.K}
include h

theorem qa (q) : T.D.QuotientAction (T.actor q) (T.timeProj q) :=
  h.complete.quotient q

theorem sub (q) : (T.actor q).sub ≤ T.D.sub :=
  (h.qa q).sub_le

theorem approx {X} {p : B.R.wires.pred X} (hp : T.D.sub.mem p) {ε : ℝ} (he : 0 < ε) :
    ∃ q p', (T.actor q).sub.mem p' ∧ dist p p' < ε := by
  obtain ⟨p',⟨q,k⟩,l⟩ :=
    Metric.mem_closure_iff.mp ((h.complete.completedBy.mem_iff p).mp hp) ε he
  exact ⟨q,p',k,l⟩

variable [HaveRestricts]

theorem chain (le : q ≤ r) (x) :
    (T.actor r).res (T.actor q) (T.rd r x) = T.rd q x :=
  res_trans (h.sub r) (h.change le).le x

theorem surj (q) : Function.Surjective (T.rd q) :=
  surjective_res (h.sub q) (h.good q).toSeparated

variable [IntervalAPI]

theorem equiv (q) (z : T.Z) (x) :
    T.rd q (T.D.actPoint z x) = (T.actor q).actPoint (T.timeProj q z) (T.rd q x) :=
  h.top.res_act (h.star q) (h.sub q) z (T.timeProj q z) (fun _ _ hp => (h.qa q).eval z hp) x

theorem ext {x y : T.D.Spec} (e : ∀ q, T.rd q x = T.rd q y) : x = y := by
  apply h.top.gap_ext
  intro X p t hp ht
  refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add ?_) dist_nonneg)
  intro ε he
  rw [zero_add]
  obtain ⟨i,p',hp',dp⟩ := h.approx hp (half_pos (half_pos he))
  obtain ⟨j,t',ht',dt⟩ := h.approx ht (half_pos (half_pos he))
  let q := i ⊔ j
  have p0 : (T.actor q).sub.mem p' := (h.change le_sup_left).le hp'
  have t0 : (T.actor q).sub.mem t' := (h.change le_sup_right).le ht'
  have b : T.D.wspGap x p' t' = T.D.wspGap y p' t' := by
    rw [← h.top.gap_res (h.star q) (h.sub q) x p0 t0, ← h.top.gap_res (h.star q) (h.sub q) y p0 t0]
    exact congrArg (fun x => (T.actor q).wspGap x p' t') (e q)
  refine (dist_triangle _ (T.D.wspGap x p' t') _).trans ?_
  have est (x) : dist (T.D.wspGap x p t) (T.D.wspGap x p' t') ≤ ε / 2 :=
    (h.top.gap_lip x hp ht (h.sub i hp') (h.sub j ht')).trans
      ((add_le_add dp.le dt.le).trans_eq (add_halves _))
  exact (add_le_add (est x) (by rw [b,dist_comm]; exact est y)).trans_eq (add_halves ε)



omit [IntervalAPI] in
theorem family {K : Set T.D.Spec} (k : IsCompact K)
    (y : (q : LieQuotient T.K) → (T.actor q).Spec)
    (c : ∀ ⦃q r⦄, q ≤ r → (T.actor r).res (T.actor q) (y r) = y q)
    (g : ∀ q, ∃ x ∈ K, T.rd q x = y q) :
    ∃ x ∈ K, ∀ q, T.rd q x = y q := by
  let V q := K ∩ {x | T.rd q x = y q}
  have dir : Directed (· ⊇ ·) V := by
    apply directed_of_isDirected_le
    intro q r le x hx
    refine ⟨hx.1,?_⟩
    change T.rd q x = _
    rw [← h.chain le, hx.2, c le]
  have cp q : IsCompact (V q) :=
    k.inter_right (isClosed_eq (T.D.continuous_res _) continuous_const)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    V dir g cp (fun i => (cp i).isClosed)
  exact ⟨x,(mem_iInter.mp hx ⊥).1,fun q => (mem_iInter.mp hx q).2⟩

theorem mem {K : Set T.D.Spec} (k : IsCompact K) {x : T.D.Spec}
    (a : ∀ q, ∃ y ∈ K, T.rd q y = T.rd q x) : x ∈ K := by
  obtain ⟨y,m,e⟩ := h.family k _ (fun _ _ le => h.chain le x) a
  exact h.ext e ▸ m


theorem specLimit [HavePointCore] : T.SpecLimit := by
  have c : Continuous T.lieSpecs :=
    continuous_pi (fun _ => Level.continuous_restrictSpec _)
  constructor
  · apply (c.isClosedEmbedding _).isEmbedding
    intro x y e
    exact h.ext (fun q => congrFun e q)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩ q r le
      exact h.chain le x
    · intro hy
      have c : ∀ ⦃q r⦄, q ≤ r → (T.actor r).res (T.actor q) (y r) = y q :=
        fun _ _ le => hy le
      obtain ⟨x,-,e⟩ := h.family isCompact_univ y c (by
        intro q
        obtain ⟨x,k⟩ := h.surj q (y q)
        exact ⟨x,trivial,k⟩)
      exact ⟨x,funext e⟩

theorem quotient (q) : T.D.QuotientPoints (T.actor q) (T.timeProj q) := by
  apply h.top.quotient (h.star q) (h.qa q) (h.good q).toSeparated
  intro x y eq
  let f := fun g : T.K => T.D.actPoint (1,g) x
  have cf : Continuous f :=
    Continuous.actPoint _ (continuous_const.prodMk continuous_id) continuous_const
  suffices y ∈ f '' (q.kernel : Set T.K) by
    obtain ⟨g,m,k⟩ := this
    exact ⟨(1,g), Prod.ext rfl ((q.proj_eq_one _).mpr m), k⟩
  apply h.mem (q.isClosed_kernel.isCompact.image cf)
  intro r
  let i := q ⊔ r
  have a : q ≤ i := le_sup_left
  have b : r ≤ i := le_sup_right
  obtain ⟨⟨z,u⟩,m,k⟩ := (h.change a).fiber
    ((h.chain a x).trans (eq.trans (h.chain a y).symm))
  obtain ⟨g,rfl⟩ := i.proj_surjective u
  have z1 : z = 1 := congrArg Prod.fst m
  subst z
  have g1 : q.proj g = 1 :=
    (LieQuotient.projOfLE_proj a g).symm.trans (congrArg Prod.snd m)
  have e : T.rd i (f g) = T.rd i y := (h.equiv i _ _).trans k
  exact ⟨f g,⟨g,(q.proj_eq_one _).mp g1,rfl⟩,by rw [← h.chain b, e, h.chain b]⟩

end Star
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
