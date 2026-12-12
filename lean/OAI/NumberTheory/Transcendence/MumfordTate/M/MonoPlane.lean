module

public import OAI.NumberTheory.Transcendence.Lefschetz.Support
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Lefschetz.Deform

/-!
# A plane local-to-global principle

Two ingredients for our Picard-Lefschetz argument, concerning
a proper map over the plane:

* localization near a single point, to move any failure of
  specialization into a "Milnor ball" (the only region where we
  need to analyze the singularity);
* globalizing on the plane by convex cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Plane

open Set Function Filter Topology Betti
open scoped unitInterval

/-! ## Localizing failure of specialization

Near a point in the base, suppose we have a proper map, satisfying
`CanMove` except possibly inside a certain open set U in its domain.

Given y in the base we want to deform to the fiber over y.
We might not be able to due to the bad points in U. However,
we can *locally* (over a small enough disc) deform *either* to U
or into the fiber over y, enough to detect vanishing by restriction
to U. To see this, include y in the space, and deform into the
y-fiber near the compact set of points in the central fiber but
outside U. For points in U on the central fiber we want to see what
happens nearby. But we only need to inspect what happens when the
base point we're trying to flow to is the central point, and then
these points are fixed!
-/

variable {X : Type} [TopologicalSpace X] (p : C(X,ℂ))

private def height (z : X × ℂ) := -dist (p z.1) z.2

private def rel (z w : X × ℂ) :=
  z.2 = w.2 ∧ (z = w ∨ height p z < height p w)

private lemma fixed {z w : X × ℂ} (h : rel p z w) (e : p z.1 = z.2) : w = z := by
  rcases h.2 with rfl|h
  · rfl
  · unfold height at h
    rw [e,dist_self,neg_lt_neg_iff] at h
    exact (not_lt_of_ge dist_nonneg h).elim

private def towards (a : I × (X × ℂ)) : ℂ :=
  a.2.2 + (1-a.1.1) • (p a.2.1 - a.2.2)

private lemma towards_zero (z) : towards p (0,z) = p z.1 := by simp [towards]

private lemma improved {z : X × ℂ} (t : I) (h : towards p (t,z) ≠ p z.1) :
    dist (towards p (t,z)) z.2 < dist (p z.1) z.2 := by
  have ne : p z.1 ≠ z.2 := fun e => h (by simp [towards,e])
  have ht : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun e => h (by simp [towards,← e]))
  simp only [towards, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
  exact mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne) (by linarith)

private lemma near_fibers {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsClosedMap f) {P : A → Prop} {b : B}
    (h : ∀ x, f x = b → ∀ᶠ x' in 𝓝 x, P x') :
    ∀ᶠ y in 𝓝 b, ∀ x, f x = y → P x := by
  let s := interior {x | P x}
  have : b ∈ (f '' sᶜ)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x e))
  filter_upwards [(hf sᶜ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds this]
    with y hy x e
  exact interior_subset (show x ∈ s from by_contra (fun hx => hy ⟨x,hx,e⟩))

private lemma step (z : X × ℂ) (e : p z.1 = z.2) (move : CanMove p ∅ z.1) :
    ∃ F : I × (X × ℂ) → X × ℂ,
      (∀ᶠ y in 𝓝 z, F (0,y) = y ∧ ∀ t, ContinuousAt F (t,y) ∧ rel p y (F (t,y))) ∧
      (∀ᶠ y in 𝓝 z, p (F (1,y)).1 = (F (1,y)).2) := by
  obtain ⟨g, hg⟩ := CanMove.iff_exists.mp move
  let k (a : I × (X × ℂ)) := (a.2.1, towards p a)
  have ck : Continuous k := by unfold k towards; fun_prop
  have he : ∀ᶠ y in 𝓝 z, ∀ a, a.2 = y →
      ContinuousAt g (k a) ∧ p (g (k a)) = (k a).2 ∧
        (g (k a) ∈ (∅ : Set X) ↔ (k a).1 ∈ (∅ : Set X)) ∧
        ((k a).2 = p (k a).1 → g (k a) = (k a).1) := by
    apply near_fibers isClosedMap_snd_of_compactSpace
    rintro ⟨t,y⟩ (rfl : y = z)
    have c := ck.tendsto (t,y)
    rw [show k (t,y) = (y.1,p y.1) from Prod.ext rfl (by simp [k,towards,e])] at c
    exact c.eventually hg
  refine ⟨fun a => (g (k a), a.2.2), ?_, ?_⟩
  · filter_upwards [he] with y hy
    refine ⟨Prod.ext ((hy (0,y) rfl).2.2.2 (towards_zero ..)) rfl, fun t => ?_⟩
    obtain ⟨cg,eq,_,fix⟩ := hy (t,y) rfl
    refine ⟨(cg.comp ck.continuousAt).prodMk continuousAt_snd.snd, rfl, ?_⟩
    by_cases same : towards p (t,y) = p y.1
    · exact .inl (Prod.ext (fix same).symm rfl)
    right
    change -dist _ _ < -dist (p (g (k (t,y)))) y.2
    rw [eq,neg_lt_neg_iff]
    exact improved p t same
  · filter_upwards [he] with y hy
    exact (hy (1,y) rfl).2.1.trans (by simp [k,towards])

/-- Deform to a nearby fiber, allowing failure in U. -/
lemma localize [T2Space X] (hp : IsProperMap p) (b : ℂ) {U : Set X} (hu : IsOpen U)
    (move : ∀ x, p x = b → x ∉ U → CanMove p ∅ x) :
    ∃ D ∈ 𝓝 b, ∀ y ∈ D,
      ∃ F : C(I × X, X), (∀ x, F (0,x) = x) ∧
        (∀ t x, p x = y → F (t,x) = x) ∧
        ∀ x, p x ∈ D →
          (∀ᶠ z in 𝓝 x, p (F (1,z)) = y) ∨
          F (1,x) ∈ U := by
  have : SigmaCompactSpace X :=
    ⟨_, fun n => hp.isCompact_preimage (isCompact_compactCovering ℂ n),
      by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨k,c,h⟩ := exists_compact_mem_nhds (p x)
    exact ⟨_, hp.isCompact_preimage c, (p.continuous.tendsto x) h⟩⟩
  let K := (p ⁻¹' {b} \ U) ×ˢ {b}
  let G := {z : X × ℂ | p z.1 = z.2}
  have sub : K ⊆ G := fun _ hz =>
    (show _ = b from hz.1.1).trans (show _ = b from hz.2).symm
  obtain ⟨H,cH,h0,r,h1⟩ := deform (height p) G K (rel p)
    (by unfold height; fun_prop)
    (((hp.isCompact_preimage isCompact_singleton).diff hu).prod isCompact_singleton)
    (fun _ => ⟨rfl,.inl rfl⟩)
    (fun {x y z} a b => by
      rcases a.2 with rfl|l
      · exact b
      rcases b.2 with rfl|m
      · exact a
      exact ⟨a.1.trans b.1, .inr (l.trans m)⟩)
    (fun h => h.2)
    (fun h e => (fixed p h e).symm ▸ e)
    (fun h e => Or.inl ((fixed p h (sub e)).symm ▸ e))
    (fun z hz => by
      obtain ⟨F,a,b⟩ := step p z (sub hz) (move _ hz.1.1 hz.1.2)
      exact ⟨F,a,.inr b⟩)
  have near : ∀ᶠ a in 𝓝 (b,b), ∀ z, Prod.map p id z = a →
      (∀ᶠ w in 𝓝 z, H (1,w) ∈ G) ∨ (H (1,z)).1 ∈ U := by
    refine near_fibers (hp.prodMap isProperMap_id).isClosedMap ?_
    intro z e
    have h : p z.1 = b := congrArg Prod.fst e
    have h' : z.2 = b := congrArg Prod.snd e
    by_cases hz : z.1 ∈ U
    · have c : Continuous (fun w => (H (1,w)).1) := by fun_prop
      rw [← fixed p (r 1 z) (h.trans h'.symm)] at hz
      exact ((c.tendsto z).eventually (hu.eventually_mem hz)).mono fun _ => Or.inr
    · exact (eventually_eventually_nhds.mpr (h1 z ⟨⟨h,hz⟩,h'⟩)).mono fun _ => Or.inl
  obtain ⟨S,hs,T,ht,h⟩ := mem_nhds_prod_iff.mp near
  refine ⟨_, inter_mem hs ht, fun y hy =>
    ⟨⟨fun q => (H (q.1,q.2,y)).1, by fun_prop⟩,
     fun x => congrArg Prod.fst (h0 (x,y)),
     fun t x hx => congrArg Prod.fst (fixed p (r t (x,y)) hx),
     fun x hx => ?_⟩⟩
  specialize h (show (p x, y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩) (x,y) rfl
  exact h.imp_left fun win =>
    (((continuous_id.prodMk continuous_const).tendsto x).eventually win).mono fun w hw =>
      (show p (H (1,w,y)).1 = _ from hw).trans (r 1 (w,y)).1.symm

/-- Near b we detect failure to lift across `p⁻¹(D)` by testing
in a chart. In the PL argument b is a critical value. -/
lemma detection [T2Space X] (hp : IsProperMap p) (b : ℂ)
    {T : Type} [TopologicalSpace T] (j : C(T,X)) (hj : IsOpenEmbedding j)
    (move : ∀ x, p x = b → x ∉ range j → CanMove p ∅ x) :
    ∃ D ∈ 𝓝 b, ∀ y ∈ D,
      ∀ (R : Type) [Ring R] (n : ℤ)
        (c : subH R (p ⁻¹' {y}) n)
        (s : Set T) (m : MapsTo j s (p ⁻¹' {y})),
        j ⁻¹' (p ⁻¹' {y}) = s →
        subPull R j m n c = 0 →
        Support.res R (p ⁻¹' D) (p ⁻¹' {y}) n c = 0 := by
  obtain ⟨D,hD,h⟩ := localize p hp b hj.isOpen_range move
  refine ⟨D,hD,?_⟩
  intro y hy R _ n c s m r zero
  obtain ⟨F,h0,fixed,win⟩ := h y hy
  let U := p ⁻¹' D
  let H : C(I × U,X) := ⟨fun a => F (a.1,a.2.1), by fun_prop⟩
  let f : C(U,X) := ⟨fun x => H (1,x), by fun_prop⟩
  have mh : MapsTo H (Prod.snd ⁻¹' Support.part U (p ⁻¹' {y})) (p ⁻¹' {y}) := by
    intro x hx
    change p (F (x.1,x.2.1)) = y
    rw [fixed _ x.2.1 hx]; exact hx
  have e := subPull_eq_of_homotopy R (subVal U) f (mapsTo_preimage _ _)
    (fun x hx => mh (x := (1,x)) hx) H (fun x => h0 _) (fun _ => rfl) mh n
  rw [Support.res, e]
  apply Support.zero_of_cover R _ _ j m hj.isEmbedding r zero
  intro x
  rcases win _ x.property with h|h
  · left
    exact mem_interior_iff_mem_nhds.mpr ((continuous_subtype_val.tendsto x).eventually h)
  · right
    rw [(hj.isOpen_range.preimage f.continuous).interior_eq]
    exact h

/-! ## Cutting the plane -/

variable {U V : Set ℂ}

/-- Convex open domain; empty allowed. -/
structure Region (U : Set ℂ) : Prop where
  convex : Convex ℝ U
  isOpen : IsOpen U

lemma Region.inter (u : Region U) (v : Region V) : Region (U ∩ V) :=
  ⟨u.convex.inter v.convex,u.isOpen.inter v.isOpen⟩

lemma Region.univ : Region (univ : Set ℂ) := ⟨convex_univ,isOpen_univ⟩

variable (P : Set ℂ → Prop) (bad : Set ℂ) (hb : bad.Finite)

def Joins : Prop :=
  ∀ U V, Region U → Region V → Region (U ∪ V) →
    Disjoint (U ∩ V) bad → P U → P V → P (U ∪ V)

include hb

/-- Plane cut principle: a property of convex open sets, known when
they miss the bad finite set, known locally near each bad point,
and preserved by joining with clean overlap, holds everywhere. -/
theorem cut (clean : ∀ U, Region U → Disjoint U bad → P U)
    (near : ∀ x ∈ bad, ∃ D ∈ 𝓝 x, ∀ U ⊆ D, Region U → x ∈ U → P U)
    (join : Joins P bad)
    (u : Region U) : P U := by
  by_contra contra
  obtain ⟨W, ⟨reg,fail⟩, minimal⟩ := (measure (fun V => (V ∩ bad).ncard)).wf.has_min
    {V | Region V ∧ ¬ P V} ⟨U,u,contra⟩
  obtain ⟨x,xW,xb⟩ : (W ∩ bad).Nonempty := by
    by_contra disj
    exact fail (clean W reg (disjoint_left.mpr (fun _ a b => disj ⟨_,a,b⟩)))
  obtain ⟨D,hD,ok⟩ := near x xb
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp hD
  let err V := Region V ∧ V ⊆ W ∧ x ∈ V ∧ ¬ P V
  have cut (f : ℂ →L[ℝ] ℝ) {V} (h : err V) :
      ∃ L ⊆ V, err L ∧ ∀ z ∈ L, f (z-x) < r/2 := by
    let b := f x
    let s := (f '' bad) \ {b}
    have nb : b ∈ sᶜ := fun h => h.2 rfl
    obtain ⟨a,ba,sub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds
      (inter_mem ((show s.Finite from (hb.image f).sdiff).isClosed.isOpen_compl.mem_nhds nb)
        (gt_mem_nhds (show b < b + r/2 by linarith))))
    change b < a at ba
    let L := V ∩ {z | f z < a}
    let R := V ∩ {z | b < f z}
    have lr : L ∪ R = V := by
      rw [show L ∪ R = _ from (inter_union_distrib_left V _ _).symm]
      exact inter_eq_self_of_subset_left fun z _ => (lt_or_ge (f z) a).imp_right (ba.trans_le ·)
    have ll : Region L := h.1.inter ⟨convex_halfSpace_lt f.isLinear _,
      isOpen_lt f.continuous continuous_const⟩
    have rr : Region R := h.1.inter ⟨convex_halfSpace_gt f.isLinear _,
      isOpen_lt continuous_const f.continuous⟩
    have disj : Disjoint (L ∩ R) bad := disjoint_left.mpr fun z hz hzb => by
      have hfg : b < f z := hz.2.2
      exact (sub ⟨hfg.le,hz.1.2⟩).1 ⟨⟨_,hzb,rfl⟩, hfg.ne'⟩
    have pr : P R := by
      by_contra no
      apply minimal R ⟨rr,no⟩
      exact ncard_lt_ncard ⟨fun _ hz => ⟨h.2.1 hz.1.1,hz.2⟩, fun k =>
        lt_irrefl b (k (a := x) ⟨xW,xb⟩).1.2⟩ (hb.subset inter_subset_right)
    have pl : ¬ P L := fun yes => h.2.2.2 (lr ▸ join L R ll rr
      (lr.symm ▸ h.1) disj yes pr)
    refine ⟨L,inter_subset_left,
      ⟨ll,inter_subset_left.trans h.2.1,⟨h.2.2.1,ba⟩,pl⟩, fun z hz => ?_⟩
    rw [map_sub]
    change f z - b < _
    rcases lt_or_ge (f z) b with h|h
    · exact (sub_neg.mpr h).trans (by positivity)
    · exact sub_lt_iff_lt_add'.mpr (sub ⟨h,hz.2⟩).2
  have strip (f : ℂ →L[ℝ] ℝ) {V} (h : err V) :
      ∃ L ⊆ V, err L ∧ ∀ z ∈ L, |f (z-x)| < r/2 := by
    obtain ⟨_,a,h,c⟩ := cut f h
    obtain ⟨_,b,i,g⟩ := cut (-f) h
    exact ⟨_,b.trans a,i,fun z hz => abs_lt.mpr ⟨neg_lt.mp (g z hz),c z (b hz)⟩⟩
  obtain ⟨_,_,h,re⟩ := strip Complex.reCLM (V := W) ⟨reg, subset_rfl, xW,fail⟩
  obtain ⟨V,a,k,im⟩ := strip Complex.imCLM h
  refine k.2.2.2 (ok V (fun z hz => d ?_) k.1 k.2.2.1)
  rw [Metric.mem_ball,dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_lt_add (re z (a hz)) (im z hz)).trans_eq (add_halves _))

omit hb

private def avoid (x b : ℂ) : Set ℂ :=
  {z | ((z-x)/(b-x)).im ≠ 0}

private lemma avoid_open (x b : ℂ) : IsOpen (avoid x b) :=
  isOpen_ne_fun (by fun_prop) continuous_const

private lemma avoid_dense {x b : ℂ} (hne : b ≠ x) : Dense (avoid x b) := by
  intro z
  by_cases h : ((z-x)/(b-x)).im = 0
  · rw [mem_closure_iff_nhds]
    intro s hs
    let f (t : ℝ) := z + (t * Complex.I) * (b-x)
    have cf : Tendsto f (𝓝 0) (𝓝 z) := by
      simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
    obtain ⟨t,ht,nz⟩ := (mem_closure_iff_nhds.mp (dense_compl_singleton (0:ℝ) 0))
      _ (cf hs)
    exact ⟨f t, ht, by
      change ((z + _ - x)/(b-x)).im ≠ 0
      rw [add_sub_right_comm,add_div,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne),
        Complex.add_im,h]
      simpa using (show t ≠ 0 from nz)⟩
  · exact subset_closure h

private lemma avoid_join {x z : ℂ}
    (r : Region U) (hx : x ∈ U \ bad) (hz : z ∈ U)
    (h : ∀ b ∈ bad, z ∈ avoid x b) : JoinedIn (U \ bad) x z := by
  have j := ((convex_segment (𝕜 := ℝ) x z).isPathConnected ⟨x,left_mem_segment ..⟩).joinedIn
    x (left_mem_segment ..) z (right_mem_segment ..)
  refine j.mono fun b hb' => ⟨r.convex.segment_subset hx.1 hz hb', fun hb => ?_⟩
  rw [segment_eq_image'] at hb'
  obtain ⟨t,_,eq⟩ := hb'
  have e : (t:ℂ) * (z-x) = b-x := (eq_sub_iff_add_eq'.mpr eq)
  have ne : b-x ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hb hx.2)
  have ee : (t:ℂ) * ((z-x)/(b-x)) = 1 := by rw [← mul_div_assoc,e,div_self ne]
  have w : (z-x)/(b-x) = (t:ℂ)⁻¹ := (inv_eq_of_mul_eq_one_right ee).symm
  exact h b hb (by rw [w, ← Complex.ofReal_inv, Complex.ofReal_im])

variable {bad}

include hb in
lemma Region.joined (r : Region U)
    {x y : ℂ} (hx : x ∈ U \ bad) (hy : y ∈ U \ bad) : JoinedIn (U \ bad) x y := by
  let f b := avoid x b ∩ avoid y b
  have d : Dense (⋂₀ (f '' bad)) := by
    apply (hb.image f).dense_sInter
    · rintro _ ⟨b,_,rfl⟩
      exact (avoid_open _ _).inter (avoid_open _ _)
    · rintro _ ⟨b,h,rfl⟩
      exact (avoid_dense (ne_of_mem_of_not_mem h hx.2)).inter_of_isOpen_left
        (avoid_dense (ne_of_mem_of_not_mem h hy.2)) (avoid_open _ _)
  obtain ⟨z,zu,hz⟩ := d.inter_open_nonempty U r.isOpen ⟨x,hx.1⟩
  have h (b) (hb : b ∈ bad) : z ∈ f b := mem_sInter.mp hz _ ⟨_,hb,rfl⟩
  exact (avoid_join _ r hx zu (fun b hb => (h b hb).1)).trans
    (avoid_join _ r hy zu (fun b hb => (h b hb).2)).symm

lemma Region.crossing (u : Region U) (v : Region V) (r : Region (U ∪ V))
    (hu : U.Nonempty) (hv : V.Nonempty) :
    (U ∩ V).Nonempty :=
  (r.convex.isPreconnected U V u.isOpen v.isOpen subset_rfl
    (hu.mono (subset_inter subset_union_left subset_rfl))
    (hv.mono (subset_inter subset_union_right subset_rfl))).mono inter_subset_right

end OAI.NumberTheory.Transcendence.MumfordTate.M.Plane
