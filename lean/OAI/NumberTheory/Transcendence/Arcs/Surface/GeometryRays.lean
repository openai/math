module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometrySaddle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
/-!
# Ray continuation

Give every straight path a root parameter (registering both displacement and
sheet). Conversely every root parameter occurs on a straight path: continue
even past collisions. These weak rays form a proper multivalued function, with
singleton fibers over the reached region.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface
namespace GeometryProof

open Topology Set
open Filter hiding mk
open Curves (πpath)
open Path.Homotopic.Quotient
open scoped unitInterval

attribute [local instance] pathGeometry

variable {B : Profile} {α : Raw B} {x y z : B.X} {p : Path x y} {v w : ℂ}

lemma often_gt {t : I} (h : t < 1) : ∃ᶠ u in 𝓝 t, t < u :=
  have := nhdsGT_neBot_of_exists_gt ⟨_, h⟩
  frequently_gt_nhds _

lemma roots_finite (n : ℕ) (hn : 0 < n) (a : ℂ) :
    {z | z ^ n = a}.Finite :=
  (Polynomial.nthRootsFinset n a).finite_toSet.subset
    (fun _ hz => (Polynomial.mem_nthRootsFinset hn a).mpr hz)

lemma has_root (n : ℕ) (hn : 0 < n) (a : ℂ) :
    ∃ z, z ^ n = a :=
  ⟨a ^ (n : ℂ)⁻¹, by rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), Complex.cpow_one]⟩

lemma front_apply (p : Path x y) (t u : I) : front p t u = p (u*t) := by
  change p (Icc.convexComb 0 t u) = _
  congr 1; ext; simp

lemma front_lt {t u : I} (ht : 0 < t) (hu : 0 < u) (hu' : u < 1) :
    0 < u*t ∧ u*t < t :=
  ⟨mul_pos (show (0:ℝ) < u from hu) ht, mul_lt_of_lt_one_left (show (0:ℝ) < t from ht) hu'⟩

structure WeakRay (α : Raw B) (w : ℂ) (p : Path x y) : Prop where
  intro ::
  straight : α.Straight p
  ev : α.c.ev (mk p) = w ^ B.k x
  germ : ∀ᶠ t : I in 𝓝 0, α.uniformizer x (p t) = B.shrink x t • w

lemma weak (h : α.Ray w p) : WeakRay α w p := ⟨h.straight, h.ev, h.germ⟩

lemma weak_of_straight (hp : α.Straight p) : ∃ w, WeakRay α w p := by
  have e := α.centered_uniformizer x
  obtain ⟨d,hd,h⟩ := exists_Ico_subset_of_mem_nhds
    (small_sub' p 0 (by simpa using e.nhds)) ⟨1,zero_lt_one⟩
  let f (t : I) := (B.shrink x t)⁻¹ • α.uniformizer x (p t)
  have ne (t : I) (ht : t ∈ Ioo 0 d) := (shrink_pos B x ht.1).ne'
  have sm (t : I) (ht : t ∈ Ioo 0 d) :
      B.shrink x t • f t = α.uniformizer x (p t) := smul_inv_smul₀ (ne t ht) _
  have sub (t : I) (ht : t ∈ Ioo 0 d) :
      range (p.subpath 0 t) ⊆ (α.uniformizer x).source := h ⟨ht.1.le,ht.2⟩
  have cf : ContinuousOn f (Ioo 0 d) :=
    (((continuous_shrink B x).comp continuous_subtype_val).continuousOn.inv₀ ne).smul
      ((α.uniformizer x).continuousOn.comp p.continuous.continuousOn
        fun t ht => sub _ ht (p.subpath 0 t).target_mem_range)
  have val (t : I) (ht : t ∈ Ioo 0 d) : α.c.ev (mk p) = f t ^ B.k x := by
    rw [← smul_right_inj (show (t:ℝ) ≠ 0 from ne_of_gt ht.1), ← hp,
      Raw.dev, e.prim _ (sub _ ht)]
    rw [← shrink_smul_pow B x t.prop.1]
    simp [sm t ht, e.zero, (B.k_pos x).ne']
  have fin : (f '' Ioo 0 d).Finite :=
    (roots_finite _ (B.k_pos x) _).subset (image_subset_iff.mpr fun t ht => (val t ht).symm)
  have ss := (isPreconnected_Ioo.image f cf).isDiscrete_iff_subsingleton.mp fin.isDiscrete
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hd
  refine ⟨_, hp, val t ht, ?_⟩
  filter_upwards [eventually_lt_nhds hd] with u hu
  rcases (unitInterval.nonneg' (t := u)).eq_or_lt with eq|lt
  · simp [← eq, e.zero, shrink_zero]
  rw [ss (mem_image_of_mem f ht) (mem_image_of_mem f ⟨lt,hu⟩), sm u ⟨lt,hu⟩]

namespace WeakRay

lemma ray (h : WeakRay α w p) (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks) :
    α.Ray w p := ⟨h.straight,h.ev,hi,h.germ⟩

lemma refl (α : Raw B) (x : B.X) : WeakRay α 0 (.refl x) := by
  constructor
  · intro t; simp [dev_refl]
  · simp [(B.k_pos x).ne']
  · simp [(α.centered_uniformizer x).zero]

lemma cast (h : WeakRay α w p) (e : z = y) : WeakRay α w (p.cast rfl e) := by
  subst z; exact h

lemma length (h : WeakRay α w p) : α.length (mk p) = ‖w‖ ^ B.k x := by
  rw [Raw.length_straight h.straight,h.ev,norm_pow]

lemma cost (h : WeakRay α w p) : α.Cost p (‖w‖ ^ B.k x) := by
  simpa only [h.ev,norm_pow] using cost_straight h.straight

lemma d_le (h : WeakRay α w p) : α.d x y ≤ ‖w‖ ^ B.k x :=
  h.length ▸ α.d_le_length (mk p)

lemma front_ray (h : WeakRay α w p) (t : I) :
    WeakRay α (B.shrink x t • w) (front p t) := by
  constructor
  · intro u
    simpa [front,dev_cast] using sub_straight h.straight 0 t u
  · rw [ev_front, h.straight, h.ev, shrink_smul_pow B x t.prop.1]
  · have tend : Tendsto (· * t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u => u*t) from by fun_prop).tendsto (0:I)
    filter_upwards [tend.eventually h.germ] with u hu
    rw [front_apply, hu, smul_smul, ← shrink_mul B x u.prop.1 t.prop.1]
    rfl

lemma link_unique (h : WeakRay α v p) {q : Path x z} (k : WeakRay α w q)
    (e : ∀ t, p t = q t) : v = w := by
  obtain ⟨t,ht,a,b⟩ := ((often_gt zero_lt_one).and_eventually (h.germ.and k.germ)).exists
  rw [← smul_right_inj (shrink_pos B x ht).ne', ← a, ← b, e]

lemma eq_of_ray (h : WeakRay α w p) {q : Path x z} (k : α.Ray w q) : ∀ t, p t = q t := by
  have e := α.centered_uniformizer x
  have same : q =ᶠ[𝓝 0] p := by
    filter_upwards [p.continuous.continuousAt (by simpa using e.nhds),
      q.continuous.continuousAt (by simpa using e.nhds),
      h.germ, k.germ] with t a b c d
    exact (α.uniformizer x).injOn b a (d.trans c.symm)
  exact fun t => (straight_unique k.straight h.straight k.internal same t).symm

lemma constant (h : WeakRay α 0 p) (t : I) : p t = x := by
  have le : α.d x (p t) ≤ 0 := by simpa [(B.k_pos x).ne'] using (h.front_ray t).d_le
  exact (α.d_eq_zero.mp (le.antisymm (α.d_nonneg ..))).symm

lemma unique (hw : w ∈ α.Reach x) (h : WeakRay α w p)
    {q : Path x z} (k : WeakRay α w q) : ∀ t, p t = q t := by
  rcases hw with rfl|⟨_,_,r⟩
  · intro t; rw [h.constant,k.constant]
  · intro t; rw [h.eq_of_ray r,k.eq_of_ray r]

lemma star (h : WeakRay α w p) (hw : w ∈ α.Reach x) : α.star x w = y := by
  unfold Raw.star
  split
  next k =>
    obtain ⟨_,r⟩ := k.choose_spec
    simpa using (h.eq_of_ray r 1).symm
  next k =>
    have := Or.resolve_right hw k
    subst w
    simpa using (h.constant 1).symm

lemma front_to_ray (h : WeakRay α w p) {t : I} (ht : 0 < t)
    (hi : ∀ u : I, 0 < u → u < t → p u ∉ B.marks) :
    α.Ray (B.shrink x t • w) (front p t) := by
  refine (h.front_ray t).ray fun u hu hu' => ?_
  rw [front_apply]
  exact hi _ (front_lt ht hu hu').1 (front_lt ht hu hu').2

end WeakRay

lemma reach_zero (α : Raw B) (x) : 0 ∈ α.Reach x := .inl rfl

lemma reach_of_ray (h : α.Ray w p) : w ∈ α.Reach x := .inr ⟨_,_,h⟩

lemma star_ray (h : α.Ray w p) : α.star x w = y :=
  (weak h).star (reach_of_ray h)

lemma star_zero (α : Raw B) (x) : α.star x 0 = x :=
  (WeakRay.refl α x).star (reach_zero ..)

lemma reach_ray (hw : w ∈ α.Reach x) (ne : w ≠ 0) :
    ∃ p : Path x (α.star x w), α.Ray w p := by
  obtain ⟨y,p,h⟩ := Or.resolve_left hw ne
  rw [star_ray h]
  exact ⟨_,h⟩

lemma reach_weak (hw : w ∈ α.Reach x) :
    ∃ p : Path x (α.star x w), WeakRay α w p := by
  by_cases z : w = 0
  · rw [z,star_zero]; exact ⟨_,.refl ..⟩
  obtain ⟨_,h⟩ := reach_ray hw z
  exact ⟨_,weak h⟩

lemma shorten_ray (hp : α.Ray w p) (t : I) (ht : 0 < t) :
    α.Ray (B.shrink x t • w) (front p t) :=
  (weak hp).front_to_ray ht fun u h k => hp.internal u h (k.trans_le unitInterval.le_one')

lemma star_ray_shrink (hp : α.Ray w p) (t : I) :
    α.star x (B.shrink x t • w) = p t := by
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with e|h
  · simp [← e,shrink_zero,star_zero]
  exact star_ray (shorten_ray hp t h)

lemma ray_of_straight (hp : α.Straight p)
    (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks) :
    ∃ w, α.Ray w p :=
  (weak_of_straight hp).imp fun _ h => h.ray hi

lemma tiny (α : Raw B) (x) :
    ∀ᶠ w in 𝓝 0, w ∈ α.Reach x ∧
      α.star x w = (α.uniformizer x).symm w ∧
      (w ≠ 0 → α.star x w ∉ B.marks) := by
  have e := α.centered_uniformizer x
  obtain ⟨u,c,sub,e₁,e₂,r,hr,tr⟩ := e.disk (Profile.eventually_regular_or_eq x)
  let D : Disk α x := ⟨u,c,r,hr,tr⟩
  filter_upwards [u.open_target.mem_nhds c.target] with w hw
  by_cases z : w = 0
  · simp [z,reach_zero,star_zero,e.symm_zero]
  obtain ⟨p,hp,h,g⟩ := D.radial (u.map_target hw)
  have val : D.e (u.symm w) = w := u.right_inv hw
  have reg (t : I) (ht : 0 < t) : p t ∉ B.marks := by
    refine Or.resolve_right (sub (hp (mem_range_self t))).2 (fun he => ?_)
    exact smul_ne_zero (shrink_pos B x ht).ne' z (by simpa [val,he,D.centered.zero] using (g t).symm)
  have ray : α.Ray w p := by
    refine ⟨h,by rw [D.ev hp,val],fun t ht _ => reg t ht,Eventually.of_forall fun t => ?_⟩
    rw [← e₁]
    simpa [val] using g t
  rw [star_ray ray, ← e₂]
  exact ⟨reach_of_ray ray, rfl, fun _ => by simpa using reg 1 zero_lt_one⟩

lemma reach_nhds_zero (α : Raw B) (x) : α.Reach x ∈ 𝓝 0 :=
  (tiny α x).mono fun _ h => h.1

lemma star_germ (α : Raw B) (x) : α.star x =ᶠ[𝓝 0] (α.uniformizer x).symm :=
  (tiny α x).mono fun _ h => h.2.1

lemma tendsto_shrink_zero (B : Profile) (x : B.X) (w : ℂ) :
    Tendsto (fun t : I => B.shrink x t • w) (𝓝 0) (𝓝 0) := by
  simpa [shrink_zero] using
    (((continuous_shrink B x).comp continuous_subtype_val).tendsto (0:I)).smul
      (tendsto_const_nhds (x := w))

lemma weak_limit {A : Type*} {l : Filter A} [l.NeBot]
    {v : A → ℂ} {z : A → B.X} {q : ∀ i, Path x (z i)}
    (tv : Tendsto v l (𝓝 w))
    (tq : Tendsto (fun i => (q i).toContinuousMap) l (𝓝 p.toContinuousMap))
    (h : ∀ i, WeakRay α (v i) (q i)) :
    WeakRay α w p := by
  let := α.metricSpace
  have t (t : I) : Tendsto (fun i => q i t) l (𝓝 (p t)) := tq.eval tendsto_const_nhds
  have tz : Tendsto z l (𝓝 y) := by simpa using t 1
  have ev : α.c.ev (mk p) = w ^ B.k x := by
    obtain ⟨_,u,f,hf⟩ := α.primitive_local α.c x
    obtain ⟨_,a,g,hg⟩ := α.primitive_local α.c y
    have tp : Tendsto (fun i => g (z i) - g y + α.c.ev (mk p)) l (𝓝 (α.c.ev (mk p))) := by
      simpa using ((((α.primitive_continuousAt hg a).tendsto.comp tz).sub_const (g y)).add_const (α.c.ev (mk p)))
    refine tendsto_nhds_unique_of_eventuallyEq tp (tv.pow _) ?_
    filter_upwards [(disks α).nearby_ev tq u a hf hg] with i hi
    rw [(h i).ev, sub_self, sub_zero] at hi
    exact (sub_eq_iff_eq_add.mp hi).symm
  refine ⟨straight_if_cost _ ?_, ev, ?_⟩
  · rw [ev,norm_pow,α.cost_iff]
    intro a b
    exact le_of_tendsto_of_tendsto' ((t a).dist (t b))
      ((tv.norm.pow _).mul_const _) (fun i => (α.cost_iff ..).mp (h i).cost a b)
  · let e := α.uniformizer x
    filter_upwards [(tendsto_shrink_zero B x w).eventually
      ((tiny α x).eventually_nhds.and
        (e.open_target.eventually_mem (α.centered_uniformizer x).target))] with a ha
    have tv' := tv.const_smul (B.shrink x a)
    have eq : p a = e.symm (B.shrink x a • w) := by
      refine tendsto_nhds_unique_of_eventuallyEq (t a) ((e.symm.continuousAt ha.2).tendsto.comp tv') ?_
      filter_upwards [tv'.eventually ha.1] with i hi
      exact (((h i).front_ray a).star hi.1).symm.trans hi.2.1
    rw [eq]
    exact e.right_inv ha.2

lemma closed_weak_proj (α : Raw B) (x) {s : Set C(I,B.X)} (hs : IsClosed s) :
    IsClosed {w | ∃ (y : B.X) (p : Path x y), WeakRay α w p ∧ p.toContinuousMap ∈ s} := by
  let := α.metricSpace
  apply IsSeqClosed.isClosed
  intro v w h tv
  choose y q h m using h
  obtain ⟨a,ha⟩ := exists_gt (‖w‖ ^ B.k x)
  have b : ∀ᶠ i in atTop, (q i).toContinuousMap ∈ pathSet α a := by
    filter_upwards [(tv.norm.pow _).eventually (eventually_lt_nhds ha)] with i hi
    exact (α.cost_iff ..).mp (cost_mono (h i).cost hi.le)
  obtain ⟨f,-,φ,hφ,t⟩ := (compact_pathSet α a).tendsto_subseq' b.frequently
  have fx : f 0 = x := tendsto_nhds_unique (t.eval (tendsto_const_nhds (x := 0))) (by
    simp)
  refine ⟨_,⟨f,fx,rfl⟩,weak_limit (q := fun i => q (φ i))
    (tv.comp hφ.tendsto_atTop) t (fun i => h (φ i)), ?_⟩
  exact hs.mem_of_tendsto t (Eventually.of_forall fun i => m (φ i))

lemma weak_extend {t : I} (ht : 0 < t) (ht' : t < 1)
    (hp : WeakRay α (B.shrink x t • w) p)
    {q : Path y z} (hq : α.Straight q) (e : α.c.ev (mk q) = (1-(t:ℝ)) • w ^ B.k x) :
    ∃ r : Path x z, WeakRay α w r := by
  obtain ⟨r,h⟩ := exists_split p q ht ht'
  have ev : α.c.ev (mk r) = w ^ B.k x := by
    rw [← h.trans,Cocycle.trans,hp.ev,shrink_smul_pow B x t.prop.1,e,← add_smul,
      add_sub_cancel,one_smul]
  have st : α.Straight r := by
    refine straight_if_cost _ (h.cost ?_ ?_)
    · rw [ev,dist_eq ht.le,mul_comm]
      simpa only [show ((0:I):ℝ)=0 from rfl, sub_zero, hp.ev,shrink_smul_pow B x t.prop.1,norm_smul,
        Real.norm_of_nonneg t.prop.1] using cost_straight hp.straight
    · rw [ev,dist_eq ht'.le,mul_comm]
      simpa only [show ((1:I):ℝ)=1 from rfl,e,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.prop.2)] using cost_straight hq
  obtain ⟨v,hv⟩ := weak_of_straight st
  have eq := (hv.front_ray t).link_unique hp h.left
  rw [smul_right_inj (shrink_pos B x ht).ne'] at eq
  exact ⟨r, eq ▸ hv⟩

lemma exists_weak (α : Raw B) (x) (w : ℂ) :
    ∃ (y : B.X) (p : Path x y), WeakRay α w p := by
  let s := {t : I | ∃ (y : B.X) (p : Path x y), WeakRay α (B.shrink x t • w) p}
  have cs : IsCompact s := by
    apply IsClosed.isCompact
    have c : Continuous (fun t : I => B.shrink x t • w) :=
      ((continuous_shrink B x).comp continuous_subtype_val).smul continuous_const
    simpa [s,preimage_ofPred_eq] using (closed_weak_proj α x isClosed_univ).preimage c
  obtain ⟨a,ha,hw⟩ := ((often_gt zero_lt_one).and_eventually
    ((tendsto_shrink_zero B x w).eventually (reach_nhds_zero α x))).exists
  have ma : a ∈ s := ⟨_,reach_weak hw⟩
  obtain ⟨t,mt,max⟩ := cs.exists_isMaxOn ⟨_,ma⟩ continuousOn_id
  have ht : 0 < t := ha.trans_le (max ma)
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with rfl|ht'
  · simpa [s,shrink_one] using mt
  obtain ⟨y,p,hp⟩ := mt
  obtain ⟨v,hv⟩ := has_root _ (B.k_pos y) (w ^ B.k x)
  have ty : Tendsto (fun u : I => B.shrink y ((u:ℝ)-t) • v) (𝓝 t) (𝓝 0) := by
    simpa [shrink_zero] using
      (((continuous_shrink B y).comp (continuous_subtype_val.sub
        (continuous_const (y := (t:ℝ))))).tendsto t).smul (tendsto_const_nhds (x := v))
  obtain ⟨u,hu,r⟩ := ((often_gt ht').and_eventually (ty.eventually (reach_nhds_zero α y))).exists
  obtain ⟨q,hq⟩ := reach_weak r
  exfalso
  apply hu.not_ge
  apply max
  have pos : 0 < (u:ℝ) := ht.trans hu
  have h₀ := div_pos (show 0 < (t:ℝ) from ht) pos
  have h₁ := (div_lt_one pos).mpr hu
  let d : I := ⟨_,h₀.le,h₁.le⟩
  have dt : (d:ℝ) * u = t := div_mul_cancel₀ _ pos.ne'
  refine ⟨_,weak_extend (t := d) h₀ h₁ (p := p) ?_ hq.straight ?_⟩
  · rw [smul_smul, ← shrink_mul B x d.prop.1 u.prop.1,dt]
    exact hp
  · rw [hq.ev, shrink_smul_pow B y (sub_nonneg.mpr (show (t:ℝ) ≤ u from hu.le)), hv,
      shrink_smul_pow B x u.prop.1, smul_smul, sub_mul, dt, one_mul]

lemma tendsto_weak (hw : w ∈ α.Reach x) (hp : WeakRay α w p)
    {z : ℂ → B.X} {q : ∀ v, Path x (z v)}
    (h : ∀ v, WeakRay α v (q v)) :
    Tendsto (fun v => (q v).toContinuousMap) (𝓝 w) (𝓝 p.toContinuousMap) := by
  refine (nhds_basis_opens _).tendsto_right_iff.mpr fun s ⟨hs,o⟩ => ?_
  have c := closed_weak_proj α x o.isClosed_compl
  filter_upwards [c.isOpen_compl.mem_nhds (x := w) (by
    rintro ⟨_,r,hr,m⟩
    have : p.toContinuousMap = r.toContinuousMap := ContinuousMap.ext (hp.unique hw hr)
    exact m (this ▸ hs))] with v hv
  exact not_not.mp fun m => hv ⟨_,_,h v,m⟩

lemma continuousOn_star (α : Raw B) (x) : ContinuousOn (α.star x) (α.Reach x) := by
  intro w hw
  choose z q h using exists_weak α x
  have t := (tendsto_weak hw (h w) h).eval (tendsto_const_nhds (x := 1))
  simp at t
  rw [ContinuousWithinAt,(h w).star hw]
  refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact ((h v).star hv).symm

lemma star_chart (hw : w ∈ α.Reach x)
    {U : Set B.X} (hU : U ∈ 𝓝 (α.star x w))
    {f} (hf : Primitive α.c U f) :
    ∀ᶠ v in 𝓝[α.Reach x] w, f (α.star x v) - f (α.star x w) = v ^ B.k x - w ^ B.k x := by
  choose z q h using exists_weak α x
  obtain ⟨p,hp⟩ := reach_weak hw
  obtain ⟨_,u,g,hg⟩ := α.primitive_local α.c x
  have near := (disks α).nearby_ev (tendsto_weak hw hp h) u hU hg hf
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v h₁ h₂
  rw [(h v).ev,hp.ev,sub_self,sub_zero] at h₁
  rw [(h v).star h₂,h₁]

lemma initial_regular (α : Raw B) (x) (w : ℂ) :
    ∀ᶠ a : ℂ × I in 𝓝 (w,0), ∀ ⦃y⦄ (p : Path x y), WeakRay α a.1 p →
      a.1 ≠ 0 → 0 < a.2 → p a.2 ∉ B.marks := by
  have t : Tendsto (fun a : ℂ × I => B.shrink x a.2 • a.1) (𝓝 (w,0)) (𝓝 0) := by
    have c : Continuous (fun a : ℂ × I => B.shrink x a.2 • a.1) :=
      (((continuous_shrink B x).comp continuous_subtype_val).comp continuous_snd).smul continuous_fst
    simpa [shrink_zero] using c.tendsto (w,0)
  filter_upwards [t.eventually (tiny α x)] with a ha y p hp ne pos
  rw [← (hp.front_ray a.2).star ha.1]
  exact ha.2.2 (smul_ne_zero (shrink_pos B x pos).ne' ne)

lemma reach_nhds (hw : w ∈ α.Reach x) (reg : α.star x w ∉ B.marks) :
    α.Reach x ∈ 𝓝 w := by
  by_cases ne : w = 0
  · exact ne ▸ reach_nhds_zero α x
  obtain ⟨p,hp⟩ := reach_ray hw ne
  choose y q h using exists_weak α x
  suffices ∀ᶠ v in 𝓝 w, ∀ t ∈ (univ : Set I), v ≠ 0 → 0 < t → q v t ∉ B.marks by
    filter_upwards [this,eventually_ne_nhds ne] with v hv vn
    exact reach_of_ray ((h v).ray fun t ht _ => hv _ trivial vn ht)
  refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with rfl|pos
  · exact (initial_regular α x w).mono fun a ha => ha _ (h a.1)
  have rt : p t ∉ B.marks := by
    rcases (unitInterval.le_one' (t := t)).eq_or_lt with rfl|lt
    · simpa
    · exact hp.internal t pos lt
  exact ((((tendsto_weak hw (weak hp) h).comp (continuous_fst.tendsto (w,t))).eval
    continuous_snd.continuousAt.tendsto).eventually (B.regular_open.eventually_mem rt)).mono
    (fun _ m _ _ => m)

lemma hit_of_not_reach (hw : w ∉ α.Reach x) :
    ∃ t : I, 0 < t ∧ t < 1 ∧ ∃ y ∈ B.marks, ∃ p : Path x y, α.Ray (B.shrink x t • w) p := by
  have ne : w ≠ 0 := fun z => hw (.inl z)
  obtain ⟨_,p,h⟩ := exists_weak α x w
  have bad : ¬ ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks :=
    fun hi => hw (reach_of_ray (h.ray hi))
  push Not at bad
  obtain ⟨a,apos,alt,m⟩ := bad
  obtain ⟨d,pos,sub⟩ := exists_Ico_subset_of_mem_nhds
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (initial_regular α x w)) ⟨1,zero_lt_one⟩
  have b {t : I} (ht : 0 < t) (mt : p t ∈ B.marks) : t ∈ Ici d ∩ p ⁻¹' B.marks :=
    ⟨le_of_not_gt fun lt => sub ⟨ht.le,lt⟩ p h ne ht mt, mt⟩
  obtain ⟨t,⟨le,mem⟩,min⟩ :=
    (isClosed_Ici.inter (B.finite.isClosed.preimage p.continuous)).isCompact.exists_isMinOn
      ⟨_, b apos m⟩ continuousOn_id
  have tp := pos.trans_le le
  exact ⟨_,tp,lt_of_le_of_lt (min (b apos m)) alt,_,mem,_,h.front_to_ray tp
    (fun u hu lt z => lt.not_ge (min (b hu z)))⟩

lemma finite_saddle (α : Raw B) (x y : B.X) (r : ℝ) :
    {p : Path x y | α.Saddle p ∧ ‖α.c.ev (mk p)‖ ≤ r}.Finite := by
  have single (w : ℂ) : {p : Path x y | α.Ray w p}.Finite := by
    refine Set.Subsingleton.finite fun p hp q hq => ?_
    ext t
    exact (weak hp).eq_of_ray hq t
  refine ((α.finite_length_le x y r).biUnion (fun p _ =>
    (roots_finite _ (B.k_pos x) (α.c.ev p)).biUnion (fun w _ => single w))).subset ?_
  rintro p ⟨h,b⟩
  obtain ⟨w,k⟩ := ray_of_straight h.straight h.internal
  exact mem_biUnion (show α.length (mk p) ≤ r from (Raw.length_straight h.straight).trans_le b)
    (mem_biUnion k.ev.symm k)

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
