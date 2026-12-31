module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Bright
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShellLift
import Mathlib.Tactic.Linarith

/-!
# Some tools for unions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve

variable {R : Arith} [R.NeutralTensor]
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (D : R.wires.SubRightAct G) (E : R.wires.SubRightAct H)

open Set Filter Topology

variable {D E} {x : D.Spec}

section

omit [TopologicalSpace G] [TopologicalSpace H]

theorem res_trans {J : Type} [Group J] {F : R.wires.SubRightAct J}
    [HaveRestricts] (a : E.sub ≤ D.sub) (b : F.sub ≤ E.sub) (x : D.Spec) :
    E.res F (D.res E x) = D.res F x :=
  HaveRestricts.trans b a x

theorem generic_res [HaveRestricts] (le : E.sub ≤ D.sub) (hx : x.IsGeneric) :
    (D.res E x).IsGeneric := by
  obtain ⟨m,e⟩ := res_map le
  rw [e]
  exact hx.restrict m

end

/-- Compact collectors contain every separated nongeneric point. -/
theorem Separated.mem_of_collects (s : D.Separated) (hx : ¬ x.IsGeneric) {K : Set D.Spec}
    (k : IsCompact K) (c : Collects K (D.sub.horiz false).R.deg) :
    x ∈ K := by
  by_contra hn
  obtain ⟨t,hi,lo⟩ := (PointTest.booster _).separate k (isCompact_singleton (x := x))
    (by
      rintro y hy _ rfl
      exact Point.exists_resp_lt (fun l => hn (Set.mem_of_eq_of_mem (s.maximal ⟨_,hx⟩ y l) hy)))
    (1/3) (by norm_num) (1/3) (by norm_num)
  let r := (D.sub.horiz false).R.rk t.tgt.obj
  have b : x t.f.range.quot ≤ 1/3 * r :=
    Point.ratioSet_subset (s := {a | a t.f.range.quot ≤ 1/3 * r})
      (isClosed_le (continuous_apply _) continuous_const)
      (fun N _ p => (div_le_iff₀ p).mpr (c N _ _ (fun y hy =>
        (t.quot y).trans_le (mul_le_mul_of_nonneg_right (by linarith only [hi y hy]) t.pos.le))))
      (s.ratio ⟨x,hx⟩)
  have l := le_of_mul_le_mul_right ((t.quot x).symm.trans_le b) t.pos
  linarith only [l, lo x (mem_singleton x)]


namespace QuotientPoints

variable [HaveRestricts]

theorem mk_res {f : G →* H} (le : E.sub ≤ D.sub) (sur : Function.Surjective f)
    (onto : Function.Surjective (D.res E))
    (act : ∀ x z, D.res E (D.actPoint z x) = E.actPoint (f z) (D.res E x))
    (fiber : ∀ x y, D.res E x = D.res E y → ∃ z, f z = 1 ∧ D.actPoint z x = y) :
    D.QuotientPoints E f := by
  have h := HaveRestricts.restricts le
  refine ⟨h, sur, fun hm => ?_⟩
  unfold res at *
  rw [h.eq_restrict hm] at onto act fiber
  exact ⟨onto,act, fiber _ _⟩

theorem of_id {f : G →* G} (e : ∀ z, f z = z) : D.QuotientPoints D f := by
  have r : D.res D = id := HaveRestricts.refl _
  apply mk_res le_rfl (fun z => ⟨z,e z⟩)
  · rw [r]; exact Function.surjective_id
  · intro x z; rw [r,e]; rfl
  · rw [r]; exact fun _ _ h => ⟨1,e _, (D.actPoint_one _).trans h⟩


theorem comp {J : Type} [Group J] [TopologicalSpace J] {F : R.wires.SubRightAct J}
    {f : G →* H} {g : H →* J} (a : D.QuotientPoints E f) (b : E.QuotientPoints F g) :
    D.QuotientPoints F (g.comp f) := by
  have e : D.res F = E.res F ∘ D.res E := funext fun _ => (res_trans a.le b.le _).symm
  apply mk_res (b.le.trans a.le) (b.surjective.comp a.surjective)
  · rw [e]
    exact b.onto.comp a.onto
  · intro x z
    simp only [e, Function.comp_apply, res, a.equivariant, b.equivariant, MonoidHom.comp_apply]
  · intro x y h
    rw [e] at h
    obtain ⟨w,hw,eq⟩ := b.fiber (x := D.res E x) (y := D.res E y) h
    obtain ⟨z,rfl⟩ := a.surjective w
    obtain ⟨u,hu,eq⟩ := a.fiber ((a.equivariant x z).trans eq)
    exact ⟨u*z, by rw [MonoidHom.comp_apply,map_mul,hu,one_mul,hw],
      (D.actPoint_mul ..).trans eq⟩

end QuotientPoints


namespace Bright

variable (h : D.Bright) (k : E.Bright) {X} {p q r s : R.wires.pred X}

abbrev OwnedAnswer (D : R.wires.SubRightAct G) (x : D.Spec) (p q : R.wires.pred X) :=
  WireClass.all.Answer D.sub x (X := X) p q

include h

include k in
theorem answer_res [HaveRestricts] (le : E.sub ≤ D.sub) (hp : E.sub.mem p) :
    OwnedAnswer E (D.res E x) p q ↔ OwnedAnswer D x p q := by
  constructor
  · intro a
    refine ⟨le hp,a.clear,?_⟩
    change D.wspGap x p q + D.wspGap x q p = 0
    have hq : E.sub.mem q := a.has'
    rw [← h.gap_res k le _ hp hq, ← h.gap_res k le _ hq hp]
    exact a.zero
  · intro a
    refine ⟨hp,a.clear,?_⟩
    have hq := E.sub.deck_mem a.clear
    change E.wspGap _ p q + E.wspGap _ q p = 0
    rw [h.gap_res k le _ hp hq, h.gap_res k le _ hq hp]
    exact a.zero


theorem answer (c : (D.sub.stage false).Clear x) (hp : D.sub.mem p) :
    ∃ q, OwnedAnswer D x p q := by
  have a := h.wsp (X := X) (p := p) c hp
  exact ⟨_,a⟩

theorem clear [ClearAPI]
    (a : ∀ ⦃X⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p → ∃ q, OwnedAnswer D x p q) :
    (D.sub.stage false).Clear x := by
  have r : WireClass.all.Rings D.sub x := fun {X} {p} hp => a (X := X) (p := p) hp
  exact h.rings_iff.mp r

theorem dist_descend (hp : D.sub.mem p) (hq : D.sub.mem q) :
    dist (D.descend p) (D.descend q) = dist p q := by
  let W := WireClass.all (R := R)
  change dist (W.own D.sub (X := X) p) (W.own D.sub (X := X) q) = _
  rw [← (W.display D.sub).dist_eq, h.show_own (p := p) hp, h.show_own (p := q) hq]

theorem gap_lip (x : D.Spec) (hp : D.sub.mem p) (hq : D.sub.mem q)
    (hr : D.sub.mem r) (hs : D.sub.mem s) :
    dist (D.wspGap x p q) (D.wspGap x r s) ≤ dist p r + dist q s := by
  rw [← h.dist_descend hp hr, ← h.dist_descend hq hs]
  exact x.spGap_lipschitz ..


theorem answer_approx (hp : D.sub.mem p)
    (a : ∀ ε : ℝ, 0 < ε → ∃ r q, dist p r < ε ∧ OwnedAnswer D x r q) :
    ∃ q, OwnedAnswer D x p q := by
  let W := WireClass.all (R := R)
  have : (D.sub.horiz false).R.Coherent := h.good.coherent
  have n : ((D.sub.horiz false).bundle X).Neutral := h.neutral X
  have e : ∃ v, x.Echo _ (D.descend p) v := by
    refine x.echo_of_approx n ?_
    intro ε he
    obtain ⟨r,q,d,o⟩ := a ε he
    refine ⟨D.descend q, ?_, (x.spDist_triangle _ _ (D.descend r) _).trans_lt ?_⟩
    · have := h.clear_own (X := X) (p := q) o.clear
      exact this
    · have z : x.spDist _ (D.descend r) (D.descend q) = 0 := o.zero
      rw [z,add_zero]
      exact (x.spDist_le ..).trans_lt ((h.dist_descend hp o.has).trans_lt d)
  obtain ⟨v,e⟩ := e
  have vEcho : (show W.space D.sub from x).Echo (W.board D.sub X) (W.own D.sub p) v := e
  have b := WireClass.Answer.of_echo h.toBody hp vEcho
  exact ⟨_,b⟩

end Bright
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
