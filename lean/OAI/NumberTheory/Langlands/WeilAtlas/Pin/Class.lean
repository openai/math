module

public import OAI.NumberTheory.Langlands.WeilAtlas.Atlas
public import OAI.GroupTheory.Langlands.TopAb

/-!
# Field class by transfer
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.WeilAtlas.Pin

open GroupTheory.Langlands Langlands

open Langlands.CFT Langlands.Relative

variable {S : Site} {P : Formation S}
  {K F : S.Obj} {T : Atlas P K} {a : Arrow K F}
  {D : Type} [Group D] [TopologicalSpace D]
  (p : Pin T a D)
  {n : ℕ} {b : GArrow F (T.L n)}

theorem sub_proj (d : Cut (T.f n) a b) (x) :
    d.sub (p.proj b x) = (T.f n).q (T.gal (p.incl x)) :=
  (d.sub_q _).trans (congrArg _ (p.comm x).symm)

private theorem exists_chart (d : Cut (T.f n) a b) :
    ∃ R : Relative (p.proj b) (P.ρ b),
      (T.rel n).Pulls R p.incl.toMonoidHom ∧ R.cls = P.u b := by
  obtain ⟨R, hR, hc⟩ := (T.rel n).exists_pull p.incl.toMonoidHom d.sub d.inj (P.e_sub d)
    (fun x => (p.sub_proj d x).symm)
    (fun w hw => p.lift w (d.le (((T.f n).one_iff _).mp hw))) (p.onto b)
  have ht : (T.rel n).cls = P.u (T.f n) := T.C.cls n
  exact ⟨R, hR, by rw [hc, ht, P.u_sub]⟩

def chart (d : Cut (T.f n) a b) : Relative (p.proj b) (P.ρ b) :=
  (p.exists_chart d).choose

theorem pulls (d : Cut (T.f n) a b) :
    (T.rel n).Pulls (p.chart d) p.incl.toMonoidHom :=
  (p.exists_chart d).choose_spec.1

theorem chart_cls (d : Cut (T.f n) a b) : (p.chart d).cls = P.u b :=
  (p.exists_chart d).choose_spec.2

theorem universal (d : Cut (T.f n) a b) : (p.chart d).Universal :=
  (p.chart d).universal (by rw [p.chart_cls]; exact P.fundamental b)
    ((p.pulls d).onto (T.C.onto n))

private theorem has_value (d : Cut (T.f n) a b) (x) :
    ∃ y, P.map b.base y = (p.chart d).trace x :=
  P.descent _ _ ((p.chart d).trace_fixed _)

private theorem agree (d : Cut (T.f n) a b) (x) (y)
    (h : P.map b.base y = (p.chart d).trace x) {m} (e : n ≤ m) :
    ∃ (c : GArrow F (T.L m)) (d' : Cut (T.f m) a c),
      P.map c.base y = (p.chart d').trace x := by
  induction e with
  | refl => exact ⟨b, d, h⟩
  | @step m _ ih =>
    obtain ⟨c, cd, hy⟩ := ih
    have eq : ((T.i m).comp c.toArrow).comp a = (T.f (m+1)).toArrow := by
      rw [Arrow.assoc, cd.eq, (T.cut m).eq]
    let c' : GArrow F (T.L (m+1)) := ⟨_, (T.f (m+1)).gal_right eq⟩
    have cd' : Cut (T.f (m+1)) a c' := ⟨eq⟩
    refine ⟨_, cd', ?_⟩
    change P.map ((T.i m).base.comp c.base) y = _
    rw [P.comp, MonoidHom.comp_apply, hy]
    have he : (T.rel (m+1)).Refines (T.rel m) (T.cut m).down (P.map (T.i m).base) :=
      T.C.refines m
    exact he.trace_pull (p.pulls cd') (p.pulls cd) p.emb.injective x

private theorem exists_value (x : D) : ∃ y, ∀ {m} {c} (d : Cut (T.f m) a c),
    P.map c.base y = (p.chart d).trace x := by
  obtain ⟨n, b, d⟩ := (T.eventually_cut a).exists
  obtain ⟨y, hy⟩ := p.has_value d x
  refine ⟨y, fun {m c} d' => ?_⟩
  obtain ⟨z, hz⟩ := p.has_value d' x
  obtain ⟨i, di, hi⟩ := p.agree d x y hy (le_max_left n m)
  obtain ⟨j, dj, hj⟩ := p.agree d' x z hz (le_max_right n m)
  obtain rfl := di.unique dj
  obtain rfl := (P.emb i.good).injective (hi.trans hj.symm)
  exact hz

include p in
theorem tg : IsTopologicalGroup D :=
  p.emb.isEmbedding.isInducing.isTopologicalGroup p.incl

private theorem exists_cl : ∃ c : D →ₜ* P.A F, IsProperMap c ∧
    ∀ {m} {b} (d : Cut (T.f m) a b) (x), P.map b.base (c x) = (p.chart d).trace x := by
  have := p.tg
  choose y hy using p.exists_value
  obtain ⟨n, b, d⟩ := (T.eventually_cut a).exists
  have e := (P.emb b.good).isEmbedding
  have hp : IsProperMap (P.map b.base ∘ y) := by
    rw [show P.map b.base ∘ y = (p.chart d).trace from funext fun x => hy x d]
    have pr : (T.rel n).Proper := T.C.proper n
    exact ((p.pulls d).proper pr p.emb.isProperMap).trace (P.proper_norm b)
  have hc := e.continuous_iff.mpr hp.continuous
  let c : D →ₜ* P.A F := {
    toFun := y
    continuous_toFun := hc
    map_one' := e.injective (by rw [hy _ d, map_one, map_one])
    map_mul' _ _ := e.injective (by rw [hy _ d, map_mul, map_mul, hy _ d, hy _ d]) }
  exact ⟨c, isProperMap_of_comp_of_inj hc e.continuous hp e.injective, fun d x => hy x d⟩

def cl : D →ₜ* P.A F := p.exists_cl.choose

theorem proper : IsProperMap p.cl := p.exists_cl.choose_spec.1

theorem map_cl (d : Cut (T.f n) a b) (x) :
    P.map b.base (p.cl x) = (p.chart d).trace x :=
  p.exists_cl.choose_spec.2 d x

theorem surjective : Function.Surjective p.cl := by
  intro y
  obtain ⟨n, b, d⟩ := (T.eventually_cut a).exists
  obtain ⟨x, hx⟩ := (p.universal d).lift _ (P.maps_fixed b y)
  exact ⟨x, (P.emb b.good).injective ((p.map_cl d x).trans hx)⟩

private theorem approx_chart (d : Cut (T.f n) a b) (x) (hx : p.cl x = 1)
    {B : Type} [CommGroup B] (j : D →* B) :
    ∃ y, j y = j x ∧ (T.f n).q (T.gal (p.incl y)) = 1 ∧
      (T.rel n).ψ (p.incl y) = 1 := by
  let H := (p.chart d).kerHom.ker.map (j.comp (p.proj b).ker.subtype)
  have h : (QuotientGroup.mk' H) (j x) = 1 :=
    (p.universal d).kernel ((QuotientGroup.mk' H).comp j)
      (fun y hy hy' => (QuotientGroup.eq_one_iff _).mpr ⟨⟨y, hy⟩, hy', rfl⟩)
      x (by rw [← p.map_cl d, hx, map_one])
  obtain ⟨y, hy, he⟩ := (show j x ∈ H from (QuotientGroup.eq_one_iff _).mp h)
  exact ⟨y, he, ((p.pulls d).ker y).mpr y.prop, ((p.pulls d).psi y y.prop).symm.trans hy⟩

private theorem eventual_choose {B : Type} [Nonempty B] {r : ℕ → B → Prop}
    (h : ∀ᶠ n in atTop, ∃ y, r n y) : ∃ y : ℕ → B, ∀ᶠ n in atTop, r n (y n) :=
  ⟨fun n => Classical.epsilon (r n), h.mono fun _ => Classical.epsilon_spec⟩

/-- Since the kernels of the relative maps approximate 1, the
finite-level transfer theorem gives an actual topological abelianization. -/
theorem isTopAb [IsTopologicalGroup D] : IsTopAb p.cl where
  isOpenQuotientMap := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (p.proper.isClosedMap.isQuotientMap p.proper.continuous p.surjective)
  ker := by
    refine le_antisymm ?_ (commutator_topologicalClosure_le_ker p.cl)
    rw [← (TopAb.isTopAb_mk D).ker]
    intro x hx
    have h : ∀ᶠ n in atTop, ∃ y, TopAb.mk D y = TopAb.mk D x ∧
        (T.f n).q (T.gal (p.incl y)) = 1 ∧ (T.rel n).ψ (p.incl y) = 1 :=
      (T.eventually_cut a).mono (by
        rintro n ⟨b, d⟩; exact p.approx_chart d x hx (TopAb.mk D).toMonoidHom)
    obtain ⟨y, hy⟩ := eventual_choose h
    have ht : Tendsto y atTop (𝓝 1) := by
      rw [p.emb.isEmbedding.tendsto_nhds_iff, map_one]
      exact T.C.approx _ (hy.mono fun _ hm => hm.2)
    have hg : Tendsto (TopAb.mk D ∘ y) atTop (𝓝 (TopAb.mk D 1)) :=
      ((TopAb.mk D).continuous.tendsto _).comp ht
    rw [map_one] at hg
    exact tendsto_nhds_unique (by exact (tendsto_congr'
      (hy.mono fun _ hm => hm.1)).mpr tendsto_const_nhds) hg

/-- Class on the high-level kernel. -/
theorem cl_kernel (d : Cut (T.f n) a b) (x) (hx : (T.f n).q (T.gal (p.incl x)) = 1) :
    p.cl x = P.norm b.base ((T.rel n).ψ (p.incl x)) := by
  let := Fintype.ofFinite b.base.Gal
  have h := ((p.pulls d).ker x).mp hx
  apply (P.emb b.good).injective
  rw [p.map_cl d, ← P.coeff_norm]
  have he : (p.chart d).ψ x = (T.rel n).ψ (p.incl x) := (p.pulls d).psi x h
  rw [← he]
  exact (p.chart d).trace_ker x h

theorem cl_stage {a : Arrow K (T.L n)} (p : Pin T a D) (ha : a = (T.f n).toArrow)
    (x) : p.cl x = (T.rel n).ψ (p.incl x) := by
  let b : GArrow (T.L n) (T.L n) := ⟨.id _, (T.f n).gal_right ((Arrow.id_comp _).trans ha)⟩
  have d : Cut (T.f n) a b := ⟨(Arrow.id_comp _).trans ha⟩
  have : Subsingleton b.base.Gal :=
    ⟨fun g h => RingHom.Gal.ext fun y => (g.fix y).trans (h.fix y).symm⟩
  let := Fintype.ofFinite b.base.Gal
  have h : p.proj b x = 1 := Subsingleton.elim _ _
  have e : P.map b.base = .id _ := P.id _
  let : Unique b.base.Gal := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  have hc := p.map_cl d x
  rw [e, MonoidHom.id_apply, (p.chart d).trace_ker x h, Fintype.prod_unique,
    show default = (1 : b.base.Gal) from Subsingleton.elim _ _, act_one] at hc
  exact hc.trans ((p.pulls d).psi x h)

end OAI.NumberTheory.Langlands.WeilAtlas.Pin
