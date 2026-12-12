module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoVanPacket
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoMilnor
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPlane
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoReader
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame

/-! # Picard–Lefschetz

Our rational vanishing packet has a separating conjugacy class of
rank-one variations. We prove this on relative cohomology directly.

Use a pencil to extend classes in H(total, fiber) to H(total, pencil
over region). Over clean convex open regions, extension is automatic
and unique. Near singularities, it holds for classes fixed by local
monodromy, using the Morse model with odd complex dimension (or given
nontrivial local monodromy). We use
cutting + excision to reach the whole plane, where (by our hypotheses)
the only class is zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Set Function Filter Topology Betti Pencil Milnor Curves Plane
open scoped unitInterval

namespace VanPacket

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (F : VanPacket X (B × ℂ)) (s : B)

/-! ## Geometry of the pullback -/

abbrev PB := Pencil.PB F.f s
def pr : C(F.PB s,ℂ) := ⟨_,continuous_subtype_val.snd⟩
def fst : C(F.PB s,X) := ⟨_,continuous_subtype_val.fst⟩

lemma pr_proper : IsProperMap (F.pr s) :=
  (TopCart.pullback F.f.continuous (line s).continuous).flip.isProperMap_f F.proper

lemma fst_square (z) : F.f (F.fst s z) = line s (F.pr s z) := z.2

lemma fst_embedding : IsEmbedding (F.fst s) :=
  IsEmbedding.of_comp (F.fst s).continuous (continuous_id.prodMk F.f.continuous.snd) (by
    rw [show (fun x => (id x, (F.f x).2)) ∘ F.fst s = Subtype.val from
      funext fun z => Prod.ext rfl (show (F.f (F.fst s z)).2 = z.1.2 from
        congrArg Prod.snd (F.fst_square s z))]
    exact .subtypeVal)

lemma fst_range_fiber (y : ℂ) :
    range ((F.fst s).comp (subVal (F.pr s ⁻¹' {y}))) = F.f ⁻¹' {line s y} := by
  ext x
  constructor
  · rintro ⟨⟨z,h : F.pr s _ = _⟩,rfl⟩
    exact (F.fst_square s z).trans (congrArg (line s) h)
  · exact fun hx => ⟨⟨⟨(x,y),hx⟩,rfl⟩,rfl⟩

/-- Pencil region preimage. -/
def Z (U : Set ℂ) : Set X :=
  {x | (F.f x).1 = s ∧ (F.f x).2 ∈ U}

variable {U V : Set ℂ}

lemma Z_mono (h : U ⊆ V) : F.Z s U ⊆ F.Z s V :=
  fun _ hx => ⟨hx.1,h hx.2⟩

lemma Z_open (o : IsOpen U) : IsOpen (Support.part (F.Z s V) (F.Z s U)) := by
  have e : Support.part (F.Z s V) (F.Z s U) = (fun x => (F.f x.1).2) ⁻¹' U :=
    Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2.1,h⟩⟩
  rw [e]
  exact o.preimage (by fun_prop)

lemma fst_range_Z :
    range ((F.fst s).comp (subVal (F.pr s ⁻¹' U))) = F.Z s U := by
  ext x
  constructor
  · rintro ⟨⟨z,h⟩,rfl⟩
    change (F.f (F.fst s z)).1 = s ∧ (F.f (F.fst s z)).2 ∈ U
    rw [F.fst_square]
    exact ⟨rfl,h⟩
  · exact fun hx => ⟨⟨⟨(x,(F.f x).2),Prod.ext hx.1 rfl⟩,hx.2⟩,rfl⟩

lemma fst_range_univ : range (F.fst s) = F.Z s univ := by
  rw [← fst_range_Z, ContinuousMap.coe_comp, range_comp,
    show range (subVal (F.pr s ⁻¹' univ)) = univ from Subtype.range_val, image_univ]

/-! ## Extending classes over regions -/

structure Over (U : Set ℂ) (a : F.good) : Prop where
  eq : a.1.1 = s
  mem : a.1.2 ∈ U

variable {F s} {a b : F.good} {n : ℤ}

lemma Over.base_eq (ha : F.Over s U a) : line s a.1.2 = a.1 :=
  Prod.ext ha.eq.symm rfl

lemma Over.mono (ha : F.Over s U a) (h : U ⊆ V) : F.Over s V a :=
  ⟨ha.eq,h ha.mem⟩

lemma Over.subset (ha : F.Over s U a) : F.Y a ⊆ F.Z s U :=
  fun _ (e : F.f _ = a.1) => ⟨(congrArg Prod.fst e).trans ha.eq,e.symm ▸ ha.mem⟩

/-- Extends over U. -/
def Extends (ha : F.Over s U a) (x : F.E ℚ n a) : Prop :=
  x ∈ range (subForget ℚ ha.subset n)

lemma Extends.shrink (h : U ⊆ V) {ha : F.Over s V a} {x : F.E ℚ n a}
    (e : Extends ha x) (hu : F.Over s U a) : Extends hu x := by
  obtain ⟨y,rfl⟩ := e
  exact ⟨_, subForget_subForget ℚ hu.subset (F.Z_mono s h) y⟩

/-- Hypotheses for a PL packet. -/
structure SharpPencil (F : VanPacket X (B × ℂ))
    (s : B) (d : ℕ) (N : Set (F.PB s)) : Prop extends
    IsPencil d F.f F.good s N where
  total (n : ℤ) : Bijective (pullH ℚ (F.fst s) n)
  joined : PathConnectedSpace F.good

namespace SharpPencil

variable {d : ℕ} {N : Set (F.PB s)} (p : F.SharpPencil s d N)
include p

lemma vanishes {ha : F.Over s univ a} {x : F.E ℚ n a}
    (e : Extends ha x) : x = 0 := by
  have : Subsingleton (relCohom ℚ (F.fst s) n) :=
    Cx.fiber.acyclic_iff.mpr (show (pull ℚ (F.fst s)).Qiso from p.total) n
  have : Subsingleton (subH ℚ (F.Z s univ) n) :=
    (subEquiv ℚ _ _ (F.fst_embedding s) (F.fst_range_univ s) n).injective.subsingleton
  obtain ⟨y,rfl⟩ := e
  rw [Subsingleton.elim y 0,map_zero]

lemma exists_over (r : Region U) (u : U.Nonempty) : ∃ a, F.Over s U a := by
  by_contra h
  obtain ⟨z,zu⟩ := u
  exact infinite_of_mem_nhds z (r.isOpen.mem_nhds zu)
    (p.cofinite.subset fun w hw good => h ⟨⟨_,good⟩,rfl,hw⟩)

lemma path (r : Region U) (ha : F.Over s U a) (hb : F.Over s U b) :
    ∃ q : Path a b, ∀ i, F.Over s U (q i) := by
  obtain ⟨q,hq⟩ := r.joined p.cofinite
    ⟨ha.mem,fun h => h (mem_preimage.mpr (ha.base_eq.symm ▸ a.2))⟩
    ⟨hb.mem,fun h => h (mem_preimage.mpr (hb.base_eq.symm ▸ b.2))⟩
  exact ⟨{
    toFun i := ⟨line s (q i), not_not.mp (hq i).2⟩
    source' := Subtype.ext (by dsimp; rw [q.source,ha.base_eq])
    target' := Subtype.ext (by dsimp; rw [q.target,hb.base_eq])
  }, fun i => ⟨rfl,(hq i).1⟩⟩

lemma clean_abs (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (r : Support.ExhaustiblyCollapses (⟨_,ha.mem⟩ : U)) (j : ℤ) :
    Bijective (pullH ℚ (Support.inc ha.subset) j) := by
  let lift : C(F.Y a,F.pr s ⁻¹' U) :=
    ⟨fun x => ⟨⟨(x.1,a.1.2),
      (show F.f x.1 = a.1 from x.2).trans ha.base_eq.symm⟩,ha.mem⟩, by fun_prop⟩
  let h := subRep _ _ (F.fst_range_Z (U := U) s)
  have eh : IsHomeomorph h :=
    isHomeomorph_subRep ((F.fst s).comp (subVal _)) _ ((F.fst_embedding s).comp .subtypeVal) _
  rw [show Support.inc ha.subset = h.comp lift from rfl,pullH_comp,LinearMap.coe_comp]
  have := F.sep
  refine Bijective.comp (CanMove.bijective_pull_fiber ℚ
    (slice (F.pr s) U) (proper_slice _ (F.pr_proper s) U)
    r ?_ lift ?_ ?_ j) (pullH_bijective ℚ h eh j)
  · exact fun z => CanMove.slice (p.move _ (fun hz =>
      disjoint_left.mp dis z.2 ⟨_,hz,rfl⟩))
  · exact IsEmbedding.of_comp lift.continuous h.continuous (.inclusion ha.subset)
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro (hz : slice _ _ z = _)
      have e : F.pr s z.1 = a.1.2 := congrArg Subtype.val hz
      exact ⟨⟨_, (F.fst_square s z.1).trans ((congrArg _ e).trans ha.base_eq)⟩,
        Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩

lemma clean (r : Region U) (dis : Disjoint U (F.pr s '' N))
    (ha : F.Over s U a) (n : ℤ) :
    Bijective (subForget ℚ ha.subset n) := by
  apply subForget_bijective_of_inc
  exact p.clean_abs dis ha (.convex r.convex _)

lemma join (r : Region U) (v : Region V)
    (dis : Disjoint (U ∩ V) (F.pr s '' N))
    {ha : F.Over s U a} {ha' : F.Over s V a}
    {x : F.E ℚ n a} (ex : Extends ha x) (ex' : Extends ha' x) :
    Extends (ha.mono (subset_union_left (t := V))) x := by
  obtain ⟨y,hy⟩ := ex
  obtain ⟨z,hz⟩ := ex'
  obtain ⟨w,hw⟩ := Support.exists_lift ℚ
    (F.Z_mono s subset_union_left) (F.Z_mono s subset_union_right)
    (fun t => by
      rw [(F.Z_open s r.isOpen).interior_eq,(F.Z_open s v.isOpen).interior_eq]
      exact t.2.2.imp (fun h => ⟨t.2.1,h⟩) (fun h => ⟨t.2.1,h⟩))
    (F.Z_mono s inter_subset_left) (F.Z_mono s inter_subset_right)
    (fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩) y z
    ((p.clean (r.inter v) dis ⟨ha.eq,ha.mem,ha'.mem⟩ n).1 (by
      rw [subForget_subForget,subForget_subForget,hy,hz]))
  exact ⟨w, by rw [← subForget_subForget ℚ ha.subset
    (F.Z_mono s subset_union_left),hw,hy]⟩

/-- Globalization: if a class extends after arbitrary transport near
each of the critical values, it is zero. -/
lemma globalize (x : F.E ℚ n a)
    (near : ∀ z ∈ N, ∃ D ∈ 𝓝 (F.pr s z),
      ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
        ∃ b, ∃ hb : F.Over s U b, ∀ q : πpath a b,
          Extends hb (F.tr ℚ n q x)) : x = 0 := by
  let win U := ∀ c, ∀ hc : F.Over s U c, ∀ q : πpath a c, Extends hc (F.tr ℚ n q x)
  have single {U} (r : Region U) {b} (hb : F.Over s U b)
      (h : ∀ q : πpath a b, Extends hb (F.tr ℚ n q x)) : win U := by
    intro c hc q
    obtain ⟨l,hl⟩ := p.path r hc hb
    obtain ⟨y,hy⟩ := h (q.trans (.mk l))
    exact ⟨y, (F.tr ℚ n (.mk l)).injective (by
      rw [F.tr_lift ℚ n l _ (fun i => (hl i).subset) _ hb.subset, hy,tr_trans_apply])⟩
  suffices w : win univ by
    obtain ⟨b,hb⟩ := p.exists_over .univ univ_nonempty
    let q : πpath a b := .mk ((p.joined.joined a b).some)
    exact (F.tr ℚ n q).injective (by rw [p.vanishes (w b hb q), map_zero])
  refine Plane.cut win (F.pr s '' N)
    (p.cofinite.subset (by rintro _ ⟨z,hz,rfl⟩; exact p.bad z hz))
    (fun _ r dis _ hb _ => (p.clean r dis hb n).2 _)
    ?_ ?_ .univ
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨D,d,h⟩ := near z hz
    refine ⟨D,d,fun U sub r zu => ?_⟩
    obtain ⟨b,hb,l⟩ := h U sub (r.isOpen.mem_nhds zu)
    exact single r hb l
  · intro U V u v r dis hu hv
    rcases U.eq_empty_or_nonempty with rfl|nu
    · rwa [empty_union]
    rcases V.eq_empty_or_nonempty with rfl|nv
    · rwa [union_empty]
    obtain ⟨b,hb⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
    have bi := hb.mono inter_subset_left
    exact single r (bi.mono subset_union_left) fun q =>
      p.join u v dis (hu b bi q) (hv b (hb.mono inter_subset_right) q)

/-! ## Node analysis -/

variable {z : F.PB s}

lemma ball (hz : z ∈ N) :
    ∃ r > 0, ∃ j : C(Ball d r,F.PB s), IsOpenEmbedding j ∧ z ∈ range j ∧
      ∀ x, F.pr s (j x) = F.pr s z + quad x.1 := by
  obtain ⟨e,ez,hz,h⟩ := p.morse z hz
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (hz ▸ e.map_source ez))
  have emb : IsOpenEmbedding ((Ball d r).domRestrict e.symm) :=
    e.symm.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion sub (Metric.isOpen_ball.preimage continuous_subtype_val))
  refine ⟨r,hr,⟨_,emb.continuous⟩,emb,
    ⟨⟨e z,by rw [hz]; exact Metric.mem_ball_self hr⟩,e.left_inv ez⟩,
    fun x => (h _ (e.map_target (sub x.2))).trans ?_⟩
  rw [e.right_inv (sub x.2)]
  rfl

lemma circle (hz : z ∈ N) (u : U ∈ 𝓝 (F.pr s z)) {r : ℝ} (hr : 0 < r) :
    ∃ ε, Real.sqrt ε < r ∧ ∃ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ i, F.Over s U (m.circle i) := by
  obtain ⟨q,a,ha,h⟩ := p.links z z hz hz
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨ε,hε,le⟩ := exists_between (show 0 < min (r^2) (min a d) by positivity)
  obtain ⟨l,l'⟩ := lt_min_iff.mp le
  obtain ⟨a',d'⟩ := lt_min_iff.mp l'
  exact ⟨ε,(Real.sqrt_lt hε.le hr.le).mpr l,
    ⟨hε,fun w ne le => q.source ▸ h 0 w ne (le.trans_lt a')⟩,
    fun i => ⟨rfl,sub (by
      change F.pr s z + spin ε i ∈ _
      simpa [dist_eq_norm,norm_spin hε] using d')⟩⟩

/-- Sufficient condition for local invariant cycles. -/
def Live (_ : F.SharpPencil s d N) : Prop :=
  Odd d ∨ ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
    ∃ x, F.tr ℚ d m.loop x ≠ x

/-- Near a node there is a meridian. Outside the middle degree
everything extends. In the middle degree the fixed vectors
include the kernel of one functional; when `Live`, all extend. -/
lemma node (hz : z ∈ N) (n : ℤ) :
    ∃ D ∈ 𝓝 (F.pr s z), ∀ U ⊆ D, U ∈ 𝓝 (F.pr s z) →
      ∃ ε, ∃ m : Meridian F.good (line s (F.pr s z)) ε, ∃ hu : F.Over s U m.base,
        (∀ x, (n = d → p.Live) → (n = d → F.tr ℚ n m.loop x = x) → Extends hu x) ∧
        ∃ k : F.E ℚ n m.base →ₗ[ℚ] ℚ,
          ∀ x, k x = 0 → Extends hu x ∧ F.tr ℚ n m.loop x = x := by
  -- Detect the obstruction by restriction to a ball.
  obtain ⟨r,hr,j,hj,zj,eq⟩ := p.ball hz
  have := F.sep
  obtain ⟨D,hD,detect⟩ := Plane.detection (F.pr s) (F.pr_proper s) (F.pr s z) j hj
    (fun y hy yj => p.move _ (fun hn => yj ((p.inj hz hn hy.symm) ▸ zj)))
  refine ⟨D,hD,fun U sub u => ?_⟩
  obtain ⟨ε,l,m,hm⟩ := p.circle hz u hr
  have hu : F.Over s U m.base := m.circle.source ▸ hm 0
  let W := F.pr s ⁻¹' {m.base.1.2}
  have fst : F.fst s ⁻¹' F.Y m.base = W := by
    ext y
    change F.f (F.fst s y) = _ ↔ F.pr s y = _
    rw [F.fst_square]
    exact ⟨fun e => congrArg Prod.snd e,
      fun e => (congrArg _ e).trans hu.base_eq⟩
  have mf : MapsTo (F.fst s) W (F.Y m.base) :=
    fst ▸ mapsTo_preimage _ _
  have lev : j ⁻¹' W = level d r ε := by
    ext y
    change F.pr s (j y) = F.pr s z + (ε : ℂ) ↔ _
    rw [eq,add_right_inj]
    rfl
  have mj : MapsTo j (level d r ε) W := lev ▸ mapsTo_preimage _ _
  let i := (F.fst s).comp j
  have mi : MapsTo i (level d r ε) (F.Y m.base) := mf.comp mj
  let defect := subPull ℚ i mi n
  have lift x (hx : defect x = 0) : Extends hu x := by
    have e := detect _ (sub hu.mem) ℚ n (subPull ℚ (F.fst s) mf n x)
      _ mj lev (by rw [subPull_comp_apply]; exact hx)
    rw [Support.res, subPull_comp_apply] at e
    apply (exact_subForget_subPull ℚ hu.subset n x).mp
    refine Support.zero_of_range ℚ _ _ _ _ ?_ ?_ e ?_
    · exact (F.fst_embedding s).comp .subtypeVal
    · rw [ContinuousMap.coe_comp, preimage_comp, fst]
    · rw [F.fst_range_Z]
      rintro _ ⟨x,rfl⟩
      exact F.Z_mono s sub x.2
  have fixed x (hx : defect x = 0) : F.tr ℚ n m.loop x = x := by
    obtain ⟨y,rfl⟩ := lift x hx
    exact F.tr_lift ℚ n m.circle _ (fun t => (hm t).subset) _ _ y
  have o := level_orientation ℚ d m.pos l
  refine ⟨ε,m,hu,?_⟩
  rcases ne_or_eq n (d : ℤ) with hn|rfl
  · exact ⟨fun x _ _ => lift x ((o.concentrated n hn).elim ..),
      0, fun x _ => let h := (o.concentrated n hn).elim (defect x) 0; ⟨lift x h,fixed x h⟩⟩
  obtain ⟨k⟩ := o.free
  refine ⟨fun x live hx => lift x ?_,
    k.toLinearMap ∘ₗ defect, fun x hx =>
      let h : defect x = 0 := (map_eq_zero_iff k k.injective).mp hx
      ⟨lift x h,fixed x h⟩⟩
  specialize hx rfl
  rcases live rfl with odd | ne
  swap
  · obtain ⟨y,hy⟩ := ne z hz ε m
    apply k.map_eq_zero_iff.mp
    by_contra nz
    have h := fixed (y - (k (defect y) / k (defect x)) • x)
      (k.map_eq_zero_iff.mp (by
        simp only [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]))
    rw [map_sub,map_smul,hx,sub_left_inj] at h
    exact hy h
  -- Fixed classes: rotate the ball along the meridian.
  have e := F.test ℚ d m.circle i (i.comp (antipode d r)) mi (mi.comp maps_antipode)
    (i.comp (rotate d r)) (by simp) (by simp)
    (fun t y hy => by
      change F.f (F.fst s (j (rotate d r (t,y)))) = _
      rw [F.fst_square,eq,quad_rotate hy]
      rfl) x
  rw [Meridian.loop] at hx
  rw [hx, ← subPull_comp_apply ℚ _ maps_antipode _ mi, o.sign, odd.neg_one_pow,
    neg_one_smul] at e
  exact k.map_eq_zero_iff.mp (neg_eq_self.mp (by rw [← map_neg]; exact congrArg k e.symm))

/-- Detection by meridian variations in the middle degree. -/
lemma detect (live : n = d → p.Live) (x : F.E ℚ n a)
    (fixed : n = d → ∀ z ∈ N, ∀ ε, ∀ m : Meridian F.good (line s (F.pr s z)) ε,
      ∀ q : πpath a m.base, F.tr ℚ n m.loop (F.tr ℚ n q x) = F.tr ℚ n q x) : x = 0 := by
  apply p.globalize
  intro z hz
  obtain ⟨D,d,h⟩ := p.node hz n
  exact ⟨D,d,fun U sub u => by
    obtain ⟨ε,m,hu,ext,_⟩ := h U sub u
    exact ⟨_,hu,fun q => ext _ live (fun hn => fixed hn z hz ε m q)⟩⟩

theorem concentrated (hn : n ≠ d) (a : F.good) :
    Subsingleton (F.E ℚ n a) :=
  ⟨fun x y => sub_eq_zero.mp (p.detect (fun e => (hn e).elim) (x-y) fun e => (hn e).elim)⟩

theorem sharp (live : p.Live) (a : F.good) :
    SharpVariation (F.tr ℚ d (a := a) (b := a)) := by
  by_cases ne : N.Nonempty
  swap
  · exact ⟨.refl a, ⟨0, fun x _ => by simp⟩, fun x _ =>
      p.detect (fun _ => live) x fun _ z hz => (ne ⟨_,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨D,hD,h⟩ := p.node hz d
  obtain ⟨ε,m,_,_,k,hk⟩ := h D subset_rfl hD
  suffices near : SharpVariation (F.tr ℚ d (a := m.base) (b := m.base)) by
    let q : πpath a m.base := .mk (p.joined.joined a m.base).some
    exact near.transport _ (F.tr ℚ d q)
      fun g => ⟨(q.trans g).trans q.symm, fun x => by simp⟩
  refine ⟨m.loop, ⟨k,fun x h => (hk x h).2⟩, fun x hx => p.detect (fun _ => live) x ?_⟩
  intro _ y hy δ n q
  obtain ⟨l,r,hr,ok⟩ := p.links y z hy hz
  obtain ⟨g,hg⟩ := n.conjugate m l r hr ok
  apply (F.tr ℚ d g).injective
  rw [← tr_trans_apply, ← hg, tr_trans_apply, ← tr_trans_apply F ℚ _ q g]
  exact hx _

end SharpPencil
end VanPacket

end OAI.NumberTheory.Transcendence.MumfordTate.M
