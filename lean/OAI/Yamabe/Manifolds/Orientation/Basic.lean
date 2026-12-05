module

public import OAI.Yamabe.Fredholm.LinearSign
public import OAI.Yamabe.Manifolds.BundleTangent
import OAI.Yamabe.Manifolds.ProductDifferential
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import Mathlib.Topology.Connected.TotallyDisconnected

namespace OAI

/-!
# Regular orientations and orientation-preserving maps
-/

public section

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

namespace Orientation

variable {X Y Z E F G : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [Space Z] [Model Z G] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {o o' : Orientation X} {p p' : Orientation Y} {q : Orientation Z}
  {s s' : Set X} {x : X} {t : Set Y} {f f' : X → Y} {g : Y → Z}

theorem RegularWithin.mono (ho : o.RegularWithin s x) (h : s' ⊆ s) : o.RegularWithin s' x :=
  Eventually.filter_mono (nhdsWithin_mono x h) ho

theorem RegularOn.mono (ho : o.RegularOn s) (h : s' ⊆ s) : o.RegularOn s' :=
  fun _ hx => (ho _ (h hx)).mono h

theorem Regular.regularOn (ho : o.Regular) : o.RegularOn s :=
  RegularOn.mono ho (subset_univ _)

theorem Regular.regularWithin (ho : o.Regular) : o.RegularWithin s x :=
  (ho x (mem_univ _)).mono (subset_univ _)

theorem RegularOn.congr (ho : o.RegularOn s) (h : EqOn o' o s) : o'.RegularOn s := by
  intro x hx
  filter_upwards [ho x hx, self_mem_nhdsWithin] with y hy hys
  rwa [h hx, h hys]

theorem RegularWithin.congr (ho : o.RegularWithin s x)
    (h : o' =ᶠ[𝓝[s] x] o) (hx : o' x = o x) : o'.RegularWithin s x := by
  filter_upwards [ho, h] with y hy he
  rwa [he, hx]

theorem RegularWithin.mono_of_mem_nhdsWithin (ho : o.RegularWithin s x)
    (h : s ∈ 𝓝[s'] x) : o.RegularWithin s' x :=
  Eventually.filter_mono (nhdsWithin_le_of_mem h) ho

theorem RegularOn.union (h : o.RegularOn s) (h' : o.RegularOn s')
    (hs : IsClosed s) (hs' : IsClosed s') : o.RegularOn (s ∪ s') := by
  intro x _
  rw [RegularWithin, nhdsWithin_union, eventually_sup]
  constructor
  · by_cases hx : x ∈ s
    · exact h x hx
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hs.closure_eq])]
      exact eventually_bot
  · by_cases hx : x ∈ s'
    · exact h' x hx
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hs'.closure_eq])]
      exact eventually_bot

theorem RegularWithin.smul (ho : o.RegularWithin s x) (a : ℤˣ) : (a • o).RegularWithin s x := by
  filter_upwards [ho] with y hy
  rw [Pi.smul_apply, Pi.smul_apply, SignEquiv.map_smul, hy]

theorem RegularOn.smul (ho : o.RegularOn s) (a : ℤˣ) : (a • o).RegularOn s :=
  fun x hx => (ho x hx).smul a

theorem RegularWithin.eventually_sdiv_eq (ho : o.RegularWithin s x) (ho' : o'.RegularWithin s x) :
    ∀ᶠ y in 𝓝[s] x, o y /ₛ o' y = o x /ₛ o' x := by
  filter_upwards [ho, ho'] with y hy hy'
  rw [← hy, ← hy', SignEquiv.sdiv_apply]

theorem RegularWithin.eventuallyEq (ho : o.RegularWithin s x) (ho' : o'.RegularWithin s x)
    (hx : o x = o' x) :
    o =ᶠ[𝓝[s] x] o' := by
  filter_upwards [ho.eventually_sdiv_eq ho'] with y hy
  exact sdiv_eq_one_iff_eq.mp (hy.trans (sdiv_eq_one_iff_eq.mpr hx))

private theorem stable_constant {T A : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsPreconnected s) (f : T → A) (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, f y = f x)
    {x y : T} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  exact hs.constant (fun x h => tendsto_const_nhds.congr' (EventuallyEq.symm (hf x h))) hx hy

theorem RegularOn.eqOn (ho : o.RegularOn s) (ho' : o'.RegularOn s)
    (hs : IsPreconnected s) (hx : x ∈ s) (he : o x = o' x) : EqOn o o' s := by
  intro y hy
  have h := stable_constant hs (fun z => o z /ₛ o' z)
    (fun z hz => (ho z hz).eventually_sdiv_eq (ho' z hz)) hy hx
  exact sdiv_eq_one_iff_eq.mp (h.trans (sdiv_eq_one_iff_eq.mpr he))

theorem Regular.eq [PreconnectedSpace X] (ho : o.Regular) (ho' : o'.Regular)
    (he : o x = o' x) : o = o' :=
  (eqOn_univ _ _).mp (RegularOn.eqOn ho ho' isPreconnected_univ (mem_univ x) he)

theorem RegularOn.eqOn_smul (ho : o.RegularOn s) (ho' : o'.RegularOn s)
    (hs : IsPreconnected s) : ∃ a : ℤˣ, EqOn o (a • o') s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, eqOn_empty ..⟩
  refine ⟨o x /ₛ o' x, ho.eqOn (ho'.smul _) hs hx ?_⟩
  simp

theorem Regular.eq_smul [PreconnectedSpace X] (ho : o.Regular) (ho' : o'.Regular) :
    ∃ a : ℤˣ, o = a • o' := by
  obtain ⟨a, ha⟩ := RegularOn.eqOn_smul ho ho' isPreconnected_univ
  exact ⟨a, (eqOn_univ _ _).mp ha⟩

/-! ### Positive maps -/

theorem preservesOrientationOn_pullWithin (p : Orientation Y)
    (hb : ∀ x ∈ s, Bijective (diffWithin f s x)) :
    (p.pullWithin f s).PreservesOrientationOn p f s :=
  fun x hx => LinearOrientation.pos_cmap_symm _ (hb x hx)

theorem preservesOrientation_pull (p : Orientation Y) (hb : ∀ x, Bijective (diff f x)) :
    (p.pull f).PreservesOrientation p f :=
  preservesOrientationOn_pullWithin p (fun x _ => hb x)

theorem PreservesOrientationOn.eqOn_pullWithin (h : o.PreservesOrientationOn p f s) : EqOn o
    (p.pullWithin f s) s := by
  intro x hx
  rw [pullWithin, ← (h x hx).2, SignEquiv.symm_apply_apply]

theorem PreservesOrientation.eq_pull (h : o.PreservesOrientation p f) : o = p.pull f :=
  (eqOn_univ _ _).mp (PreservesOrientationOn.eqOn_pullWithin h)

theorem PreservesOrientationOn.smul (h : o.PreservesOrientationOn p f s) (a : ℤˣ) :
    (a • o).PreservesOrientationOn (a • p) f s :=
  fun x hx => (h x hx).smul a

theorem PreservesOrientation.apply (h : o.PreservesOrientation p f) (x : X) :
    LinearOrientation.Pos (o x) (p (f x)) (diff f x) :=
  h x (mem_univ x)

variable [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1]

omit [RegularModel Y 1] in
theorem PreservesOrientationOn.congr (h : o.PreservesOrientationOn p f s)
    (ho : EqOn o' o s) (hp : EqOn p' p (f '' s)) (hf : EqOn f' f s) :
    o'.PreservesOrientationOn p' f' s := by
  intro x hx
  rw [ho hx, hf hx, hp (mem_image_of_mem f hx), diffWithin_congr_on hx hf]
  exact h x hx

omit [RegularModel Y 1] in
theorem PreservesOrientationOn.congr_f (h : o.PreservesOrientationOn p f s)
    (hf : EqOn f' f s) : o.PreservesOrientationOn p f' s :=
  h.congr (fun _ _ => rfl) (fun _ _ => rfl) hf

theorem PreservesOrientationOn.mono (h : o.PreservesOrientationOn p f s)
    (hf : SmoothOn 1 f s) (_hs : UniqueDiffOnLeaves s)
    (hs' : UniqueDiffOnLeaves s') (hsub : s' ⊆ s) : o.PreservesOrientationOn p f s' := by
  intro x hx
  rw [diffWithin_mono hx hs' (hf.smoothWithin (hsub hx)) hsub]
  exact h x (hsub hx)

theorem PreservesOrientation.preservesOrientationOn (h : o.PreservesOrientation p f)
    (hf : Smooth 1 f) (hs : UniqueDiffOnLeaves s) : o.PreservesOrientationOn p f s :=
  PreservesOrientationOn.mono h hf.smoothOn uniqueDiffOnLeaves_univ hs (subset_univ _)

theorem preservesOrientationOn_id (o : Orientation X) (hs : UniqueDiffOnLeaves s) :
    o.PreservesOrientationOn o id s := by
  intro x hx
  rw [diffWithin_id hx hs]
  exact LinearOrientation.pos_id _

theorem preservesOrientation_id (o : Orientation X) : o.PreservesOrientation o id :=
  preservesOrientationOn_id o uniqueDiffOnLeaves_univ

theorem PreservesOrientationOn.comp (h₂ : p.PreservesOrientationOn q g t)
    (h₁ : o.PreservesOrientationOn p f s)
    (hg : SmoothOn 1 g t) (hf : SmoothOn 1 f s) (hs : UniqueDiffOnLeaves s) (_ht : UniqueDiffOnLeaves t) (hm : MapsTo f s t) :
    o.PreservesOrientationOn q (g ∘ f) s := by
  intro x hx
  rw [diffWithin_comp hx hs (hg.smoothWithin (hm hx)) (hf.smoothWithin hx) hm]
  exact (h₂ _ (hm hx)).comp (h₁ x hx)

theorem PreservesOrientation.comp (h₂ : p.PreservesOrientation q g)
    (h₁ : o.PreservesOrientation p f) (hg : Smooth 1 g) (hf : Smooth 1 f) :
    o.PreservesOrientation q (g ∘ f) :=
  PreservesOrientationOn.comp h₂ h₁ hg.smoothOn hf.smoothOn uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (mapsTo_univ ..)

theorem PreservesOrientationOn.of_comp_left (h : o.PreservesOrientationOn q (g ∘ f) s)
    (h₂ : p.PreservesOrientationOn q g t)
    (hg : SmoothOn 1 g t) (hf : SmoothOn 1 f s) (hs : UniqueDiffOnLeaves s) (_ht : UniqueDiffOnLeaves t) (hm : MapsTo f s t) :
    o.PreservesOrientationOn p f s := by
  intro x hx
  have hx' := h x hx
  rw [diffWithin_comp hx hs (hg.smoothWithin (hm hx)) (hf.smoothWithin hx) hm] at hx'
  exact hx'.of_comp_left (h₂ _ (hm hx))

theorem PreservesOrientationOn.inverse {g : Y → X} (h : o.PreservesOrientationOn p f s)
    (hf : SmoothOn 1 f s) (hg : SmoothOn 1 g t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hm : MapsTo g t s) (hi : LeftInvOn f g t) : p.PreservesOrientationOn o g t :=
  PreservesOrientationOn.of_comp_left
    ((preservesOrientationOn_id p ht).congr_f (f' := f ∘ g) hi) h hf hg ht hs hm

/-! ### Constructing orientations -/

theorem regular_const (o : LinearOrientation E) : (const o).Regular := by
  intro x _
  apply Eventually.of_forall
  intro y
  change LinearOrientation.cmap (diff id y) o = o
  rw [diff_id, LinearOrientation.cmap_id]; rfl

theorem regular_real : real.Regular :=
  regular_const _

theorem regularWithin_iff_frame [FiniteDimensional ℝ E] :
    o.RegularWithin s x ↔ ∀ᶠ y in 𝓝[s] x, LinearOrientation.cmap ((tangentBundle X).frame x y).toContinuousLinearMap (o x) = o y := by
  have hc : chartSource x ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (chartSource_mem x)
  constructor
  · intro h
    filter_upwards [hc, h] with y hy hy'
    have pos : LinearOrientation.Pos (o y) (o x) (coordDiff x hy) := ⟨(coordDiff x hy).bijective, hy'⟩
    rw [tangentBundle_frame hy]
    exact pos.symm.2
  · intro h
    filter_upwards [hc, h] with y hy hy'
    rw [tangentBundle_frame hy] at hy'
    have pos : LinearOrientation.Pos (o x) (o y) ((coordDiff x hy).symm) :=
      ⟨(coordDiff x hy).symm.bijective, hy'⟩
    exact pos.symm.2

omit [RegularModel X 1] in
theorem pos_ofCLM (r : LinearOrientation F) {θ : X → E →L[ℝ] F} (hb : Bijective (θ x)) :
    LinearOrientation.Pos (ofCLM r θ x) r (θ x) :=
  LinearOrientation.pos_cmap_symm r hb

-- Pull back a continuously varying orientation of Q along a bundle isomorphism.
-- In frames, this is stability of positivity in the topology of linear maps.
private theorem regularWithin_transport [FiniteDimensional ℝ E]
    (Q : VectorBundle X F) (hq : Q.frame x x = 1) (r : X → LinearOrientation F)
    (hr : ∀ᶠ y in 𝓝[s] x, LinearOrientation.cmap (Q.frame x y) (r x) = r y)
    {θ : X → E →L[ℝ] F} (hθ : ((tangentBundle X).hom Q).SmoothSectionWithin 0 θ s x) (hb : Bijective (θ x)) :
    RegularWithin (fun y => (LinearOrientation.cmap (θ y)).symm (r y)) s x := by
  let o y := (LinearOrientation.cmap (θ y)).symm (r y)
  let T y := ((Q.frame x y).symm : F →L[ℝ] F) ∘L (θ y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap)
  have hx : LinearOrientation.Pos (o x) (r x) (T x) := by
    dsimp only [T]
    rw [tangentBundle_frame_self, hq]
    exact LinearOrientation.pos_cmap_symm _ hb
  have hc : ContinuousWithinAt T s x := SmoothWithin.continuousWithinAt hθ
  apply regularWithin_iff_frame.mpr
  filter_upwards [hc.eventually hx.eventually, hr] with y hy hy'
  have hq' : LinearOrientation.Pos (r x) (r y) (Q.frame x y) := ⟨(Q.frame x y).bijective, hy'⟩
  have h : LinearOrientation.Pos (o x) (r y) (θ y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap) :=
    hy.of_comp_left hq'.symm
  have h' := h.of_comp_right (LinearOrientation.pos_cmap (o x) ((tangentBundle X).frame x y).bijective)
  change LinearOrientation.cmap ((tangentBundle X).frame x y) (o x) = (LinearOrientation.cmap (θ y)).symm (r y)
  rw [← h'.2, SignEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem regularWithin_ofCLM (r : LinearOrientation F) {θ : X → E →L[ℝ] F}
    (hθ : ((tangentBundle X).hom 1).SmoothSectionWithin 0 θ s x) (hb : Bijective (θ x)) :
    (ofCLM r θ).RegularWithin s x :=
  regularWithin_transport 1 rfl (fun _ => r) (Eventually.of_forall (fun _y => (LinearOrientation.pos_id r).2)) hθ hb

omit [FiniteDimensional ℝ F] in
theorem regularOn_ofCLM (r : LinearOrientation F) {θ : X → E →L[ℝ] F}
    (hθ : ((tangentBundle X).hom 1).SmoothSectionOn 0 θ s) (hb : ∀ x ∈ s, Bijective (θ x)) :
    (ofCLM r θ).RegularOn s :=
  fun x hx => regularWithin_ofCLM r (hθ x hx) (hb x hx)

theorem RegularOn.pullWithin (hp : p.RegularOn t)
    (hf : SmoothOn 1 f s) (hm : MapsTo f s t) (hs : UniqueDiffOnLeaves s)
    (hb : ∀ x ∈ s, Bijective (diffWithin f s x)) :
    (p.pullWithin f s).RegularOn s := by
  intro x hx
  apply regularWithin_transport ((tangentBundle Y).pull f) (tangentBundle_frame_self _) (p ∘ f) _ _ (hb x hx)
  · exact ((hf.continuousOn x hx).tendsto_nhdsWithin hm).eventually
      (regularWithin_iff_frame.mp (hp _ (hm hx)))
  · exact (hf.smoothWithin hx).smoothSectionWithin_diffWithin (by simp) hx hs

theorem Regular.pull (hp : p.Regular) (hf : Smooth 1 f) (hb : ∀ x, Bijective (diff f x)) :
    (p.pull f).Regular :=
  RegularOn.pullWithin hp hf.smoothOn (mapsTo_univ ..) uniqueDiffOnLeaves_univ (fun x _ => hb x)

theorem PreservesOrientationOn.regularOn (h : o.PreservesOrientationOn p f s) (hp : p.RegularOn t)
    (hf : SmoothOn 1 f s) (hm : MapsTo f s t) (hs : UniqueDiffOnLeaves s) :
    o.RegularOn s :=
  (hp.pullWithin hf hm hs (fun x hx => (h x hx).1)).congr h.eqOn_pullWithin

theorem PreservesOrientation.regular (h : o.PreservesOrientation p f) (hp : p.Regular)
    (hf : Smooth 1 f) : o.Regular :=
  PreservesOrientationOn.regularOn h hp hf.smoothOn (mapsTo_univ ..) uniqueDiffOnLeaves_univ

theorem RegularOn.preservesOrientationOn_of_isPreconnected (ho : o.RegularOn s)
    (hp : p.RegularOn t)
    (hf : SmoothOn 1 f s) (hm : MapsTo f s t) (hs : UniqueDiffOnLeaves s)
    (hb : ∀ x ∈ s, Bijective (diffWithin f s x)) (hc : IsPreconnected s)
    (hx : x ∈ s) (h : LinearOrientation.Pos (o x) (p (f x)) (diffWithin f s x)) :
    o.PreservesOrientationOn p f s := by
  have he : o x = p.pullWithin f s x := by rw [Orientation.pullWithin, ← h.2, SignEquiv.symm_apply_apply]
  have he' := ho.eqOn (hp.pullWithin hf hm hs hb) hc hx he
  intro y hy
  rw [he' hy]
  exact preservesOrientationOn_pullWithin p hb y hy

theorem Regular.pos_of_preconnected [PreconnectedSpace X] (ho : o.Regular) (hp : p.Regular)
    (hf : Smooth 1 f) (hb : ∀ x, Bijective (diff f x))
    (h : LinearOrientation.Pos (o x) (p (f x)) (diff f x)) : o.PreservesOrientation p f :=
  RegularOn.preservesOrientationOn_of_isPreconnected ho hp hf.smoothOn (mapsTo_univ ..) uniqueDiffOnLeaves_univ
    (fun x _ => hb x) isPreconnected_univ (mem_univ x) h

theorem regularOn_chartSource (x : X) (r : LinearOrientation E) :
    ((const r).pull (coord x)).RegularOn (chartSource x) := by
  refine PreservesOrientationOn.regularOn (p := const r) (f := coord x) ?_ (regular_const _)
    (fun _ hy => (smoothAt_coord hy).smoothWithin) (mapsTo_univ ..) (uniqueDiffOnLeaves_chartSource x)
  intro y hy
  rw [diffWithin_of_mem _ ((isOpen_chartSource x).mem_nhds hy)]
  exact LinearOrientation.pos_cmap_symm _ ((coordDiff x hy).bijective)

omit [FiniteDimensional ℝ E] in
/-- A positive chart near each point. -/
theorem Regular.exists_pos_coord (ho : o.Regular) (x : X) :
    ∃ s ∈ 𝓝 x, IsOpen s ∧ s ⊆ chartSource x ∧ o.PreservesOrientationOn (const (o x)) (coord x) s := by
  have hev := ho x (mem_univ x)
  rw [RegularWithin, nhdsWithin_univ] at hev
  obtain ⟨s, hs, hso, hx⟩ := mem_nhds_iff.mp (inter_mem (chartSource_mem x) hev)
  refine ⟨s, hso.mem_nhds hx, hso, fun y hy => (hs hy).1, ?_⟩
  intro y hy
  rw [diffWithin_of_mem _ (hso.mem_nhds hy)]
  exact ⟨(coordDiff x (hs hy).1).bijective, (hs hy).2⟩

/-! ### Products -/

theorem RegularOn.prod (ho : o.RegularOn s) (hp : p.RegularOn t) :
    (o.prod p).RegularOn (s ×ˢ t) := by
  intro z hz
  have ho' : ∀ᶠ x in 𝓝[s] z.1, x ∈ chartSource z.1 ∧ LinearOrientation.cmap (diff (coord z.1) x) (o x) = o z.1 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (chartSource_mem _)) (ho _ hz.1)
  have hp' : ∀ᶠ y in 𝓝[t] z.2, y ∈ chartSource z.2 ∧ LinearOrientation.cmap (diff (coord z.2) y) (p y) = p z.2 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (chartSource_mem _)) (hp _ hz.2)
  rw [RegularWithin, nhdsWithin_prod_eq]
  filter_upwards [tendsto_fst.eventually ho', tendsto_snd.eventually hp'] with w h k
  have ox : LinearOrientation.Pos (o w.1) (o z.1) (diff (coord z.1) w.1) :=
    ⟨(coordDiff _ h.1).bijective, h.2⟩
  have py : LinearOrientation.Pos (p w.2) (p z.2) (diff (coord z.2) w.2) :=
    ⟨(coordDiff _ k.1).bijective, k.2⟩
  have hd : diff (coord z) w =
      (diff (coord z.1) w.1).prodMap (diff (coord z.2) w.2) := by
    rw [coord_prod]; exact diff_prodMap (smoothAt_coord h.1) (smoothAt_coord k.1)
  rw [hd]
  exact (ox.prodMap py).2

theorem Regular.prod (ho : o.Regular) (hp : p.Regular) : (o.prod p).Regular := by
  simpa only [univ_prod_univ] using RegularOn.prod ho hp

variable {Z' G' : Type*} [TopologicalSpace Z'] [Space Z'] [Model Z' G']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [RegularModel Z' 1]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ G'] {q' : Orientation Z'}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G'] in
theorem PreservesOrientationOn.prodMap (h : o.PreservesOrientationOn p f s)
    {k : Z → Z'} {u : Set Z} (h' : q.PreservesOrientationOn q' k u)
    (hf : SmoothOn 1 f s) (hk : SmoothOn 1 k u) (hs : UniqueDiffOnLeaves s) (hu : UniqueDiffOnLeaves u) :
    (o.prod q).PreservesOrientationOn (p.prod q') (Prod.map f k) (s ×ˢ u) := by
  intro z hz
  have hd : diffWithin (Prod.map f k) (s ×ˢ u) z =
      (diffWithin f s z.1).prodMap (diffWithin k u z.2) := by
    exact diffWithin_prodMap hz hs hu (hf.smoothWithin hz.1) (hk.smoothWithin hz.2)
  rw [hd]
  exact (h _ hz.1).prodMap (h' _ hz.2)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G'] in
theorem PreservesOrientation.prodMap (h : o.PreservesOrientation p f) {k : Z → Z'}
    (h' : q.PreservesOrientation q' k)
    (hf : Smooth 1 f) (hk : Smooth 1 k) :
    (o.prod q).PreservesOrientation (p.prod q') (Prod.map f k) := by
  simpa only [univ_prod_univ] using PreservesOrientationOn.prodMap h h' hf.smoothOn hk.smoothOn uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ

/-! ### Parameter and subtype -/

variable {P : Type*} [TopologicalSpace P]

omit [RegularModel X 1] [FiniteDimensional ℝ E] in
theorem RegularOn.paramProd (ho : o.RegularOn s) (u : Set (Param P)) :
    RegularOn (fun z => o z.2) (u ×ˢ s) := by
  intro z hz
  rw [RegularWithin, nhdsWithin_prod_eq]
  filter_upwards [tendsto_snd.eventually (ho _ hz.2)] with w hw
  rw [diff_param]; exact hw

omit [RegularModel X 1] [FiniteDimensional ℝ E] in
theorem Regular.paramProd (ho : o.Regular) : Regular (fun z : Param P × X => o z.2) := by
  simpa only [univ_prod_univ] using RegularOn.paramProd ho (univ : Set (Param P))

omit [FiniteDimensional ℝ E] in
theorem Regular.param_const {O : Orientation (Param P × X)} (ho : O.Regular)
    [PreconnectedSpace P] (p p' : Param P) (x : X) : O (p, x) = O (p', x) := by
  let : PreconnectedSpace (Param P) := inferInstanceAs (PreconnectedSpace P)
  refine stable_constant isPreconnected_univ (fun p => O (p, x)) ?_ (mem_univ p) (mem_univ p')
  intro q _
  have ht : Tendsto (fun q' => (q', x)) (𝓝[univ] q) (𝓝[univ] (q, x)) := by
    rw [nhdsWithin_univ, nhdsWithin_univ]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (ho (q, x) (mem_univ _))] with q' h
  have hd : diff (coord (q, x)) (q', x) = ContinuousLinearMap.id ℝ E := by
    rw [diff_param]
    exact diff_coord_self x
  rw [hd, LinearOrientation.cmap_id] at h
  exact h

omit [RegularModel X 1] [FiniteDimensional ℝ E] in
theorem preservesOrientation_subtype (o : Orientation X) (s : Set X) [RegularModel s 1] :
    PreservesOrientation (fun x : s => o x) o Subtype.val := by
  intro x _
  have hd : diff Subtype.val x = ContinuousLinearMap.id ℝ E := diff_id x
  change LinearOrientation.Pos _ _ (diff Subtype.val x)
  rw [hd]
  exact LinearOrientation.pos_id _

theorem RegularOn.subtype (ho : o.RegularOn s) [RegularModel s 1] :
    Regular (fun x : s => o x) :=
  PreservesOrientationOn.regularOn (preservesOrientation_subtype _ _) ho smooth_subtype_val.smoothOn
    (fun x _ => x.property) uniqueDiffOnLeaves_univ

end Orientation

end Yamabe.Manifolds

end

end OAI
