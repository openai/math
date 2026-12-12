module

public import OAI.Yamabe.Fredholm.ColumnStabilization
public import OAI.Yamabe.Fredholm.ContractibleBase
public import OAI.Analysis.Fredholm.CompactOperators

/-!
# Determinant orientation along Fredholm paths

Orientation transport along a segment respects concatenation under the stated Fredholm hypotheses.
It is continuous and natural under maps of operators and column augmentation.
-/

namespace OAI

public section
namespace Yamabe.Fredholm
open ContinuousLinearMap Function Filter Topology unitInterval

variable {X : Type*} {l : Filter X} {E F E' F' V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {L M N : E →L[ℝ] F} {L' M' : E' →L[ℝ] F'}

/-! ## Helpers: convergence and segments -/

/-- Tube principle, in filter form. -/
theorem eventually_uniform {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {P : X → T → Prop}
    (h : ∀ t : T, ∀ᶠ z in l ×ˢ 𝓝 t, P z.1 z.2) :
    ∀ᶠ x in l, ∀ t, P x t := by
  have he : ∀ᶠ z : X × T in l ×ˢ 𝓝ˢ Set.univ, P z.1 z.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall (fun t _ => h t)
  rw [nhdsSet_univ] at he
  exact he.curry.mono fun _ hx => eventually_top.mp hx

section
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

theorem segmentAt_self (a : B) (t : I) : segmentAt a a t = a := by
  simp [segmentAt, ← add_smul]

theorem segmentAt_symm (a b : B) (t : I) : segmentAt a b (σ t) = segmentAt b a t := by
  simp [segmentAt, add_comm]

theorem segmentAt_straight (a b : B) (t : I) :
    segmentAt a b t = segmentAt (segmentAt a b 0) (segmentAt a b 1) t := by
  rw [mixI_zero, mixI_one]

theorem segmentAt_seg (a b : B) (t : I) : segmentAt a b t ∈ segment ℝ a b :=
  ⟨1 - t, t, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩

theorem segmentAt_sub_left (a b : B) (t : I) :
    segmentAt a b t - a = (t : ℝ) • (b - a) := by
  rw [segmentAt, sub_smul, one_smul, smul_sub]
  abel

variable [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul ℝ B]

theorem tendsto_segmentAt {f g : X → B} {a b : B} {s : X → I} {t : I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (ht : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => segmentAt (f i) (g i) (s i)) l (𝓝 (segmentAt a b t)) :=
  ((tendsto_const_nhds.sub (tendsto_subtype_rng.mp ht)).smul hf).add
    ((tendsto_subtype_rng.mp ht).smul hg)

end

section
variable (L M) (C D : V →L[ℝ] F) (t : I)

theorem segmentAt_apply (x : E) :
    segmentAt L M t x = segmentAt (L x) (M x) t := rfl

theorem segmentAt_coprod :
    segmentAt (L.coprod C) (M.coprod D) t = (segmentAt L M t).coprod (segmentAt C D t) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [segmentAt_apply, coprod_apply]
  simp only [segmentAt, smul_add]
  exact add_add_add_comm _ _ _ _

theorem segmentAt_prodMap (L' M' : E' →L[ℝ] F') :
    segmentAt (L.prodMap L') (M.prodMap M') t = (segmentAt L M t).prodMap (segmentAt L' M' t) :=
  ContinuousLinearMap.ext fun _ => rfl

end

private theorem compact_sub_symm (h : IsCompactOperator (L - M)) :
    IsCompactOperator (M - L) := by
  rw [← neg_sub]
  exact h.neg

private theorem compact_sub_trans (h : IsCompactOperator (L - M))
    (k : IsCompactOperator (M - N)) :
    IsCompactOperator (L - N) := by
  rw [← sub_add_sub_cancel L M N]
  exact h.add k

private theorem compact_segmentAt_sub (h : IsCompactOperator (M - L)) (t : I) :
    IsCompactOperator (segmentAt L M t - L) := by
  rw [segmentAt_sub_left]
  exact h.smul _

variable [CompleteSpace E] [CompleteSpace F]

theorem _root_.OAI.Analysis.Fredholm.IsFredholm.segmentAt_compact (hL : L.IsFredholm)
    (h : IsCompactOperator (M - L)) (t : I) : (segmentAt L M t).IsFredholm :=
  hL.of_compact_sub (compact_segmentAt_sub h t)

theorem eventually_path_isFredholm {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : X → T → E →L[ℝ] F} {g : T → E →L[ℝ] F}
    (h : ∀ t, Tendsto (Function.uncurry f) (l ×ˢ 𝓝 t) (𝓝 (g t)))
    (hs : ∀ t, (g t).IsFredholm) :
    ∀ᶠ i in l, ∀ t, (f i t).IsFredholm :=
  eventually_uniform fun t => eventually_fredholm (hs t) (h t)

theorem eventually_segmentAt_isFredholm {f g : X → E →L[ℝ] F}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 M))
    (hs : ∀ t, (segmentAt L M t).IsFredholm) :
    ∀ᶠ i in l, ∀ t, (segmentAt (f i) (g i) t).IsFredholm :=
  eventually_path_isFredholm
    (fun _ => tendsto_segmentAt (hf.comp tendsto_fst) (hg.comp tendsto_fst) tendsto_snd)
    hs

namespace DetOrientation

/-! ## Basic cocycle and continuity properties -/

theorem segmentTransport_self (hL : L.IsFredholm) (o : DetOrientation L) :
    segmentTransport L L o = o :=
  doriCoherent.segmentTransport_self hL o

theorem segmentTransport_symm (hs : ∀ t, (segmentAt L M t).IsFredholm) :
    segmentTransport M L = (segmentTransport L M).symm :=
  doriCoherent.segmentTransport_symm hs

theorem segmentTransport_trans (h : ∀ t u, (segmentAt L (segmentAt M N t) u).IsFredholm)
    (o : DetOrientation L) :
    segmentTransport M N (segmentTransport L M o) = segmentTransport L N o :=
  doriCoherent.segmentTransport_triangle _ _ _ h o

/-- Canonical identifications of determinant orientations under compact perturbation. -/
theorem segmentTransport_compact (hL : L.IsFredholm) (h : IsCompactOperator (L - M))
    (k : IsCompactOperator (M - N)) (o : DetOrientation L) :
    segmentTransport M N (segmentTransport L M o) = segmentTransport L N o :=
  segmentTransport_trans
    (fun t => hL.segmentAt_compact
      (compact_sub_trans (compact_segmentAt_sub (compact_sub_symm k) t) (compact_sub_symm h))) o

end DetOrientation

namespace DeterminantLimit

/-- Transport along path families preserves convergence. -/
theorem pathTransport {f : X → I → E →L[ℝ] F} {g : I → E →L[ℝ] F}
    {s : ∀ i, DetOrientation (f i 0)} {o : DetOrientation (g 0)}
    (h : DeterminantLimit l (f · 0) s (g 0) o)
    (hg : Continuous g) (hf : ∀ᶠ i in l, Continuous (f i))
    (ht : ∀ t, Tendsto (Function.uncurry f) (l ×ˢ 𝓝 t) (𝓝 (g t)))
    (hs : ∀ t, (g t).IsFredholm) :
    DeterminantLimit l (f · 1) (fun i => DetOrientation.pathTransport (f i) (s i)) (g 1) (DetOrientation.pathTransport g o) :=
  doriCoherent.lim_pathTransport hg hs (hf.and (eventually_path_isFredholm ht hs)) ht h

variable {f g : X → E →L[ℝ] F} {s : ∀ i, DetOrientation (f i)} {o : DetOrientation L}

/-- Segment transport is continuous at Fredholm segments. -/
theorem segmentTransport (h : DeterminantLimit l f s L o) (hg : Tendsto g l (𝓝 M))
    (hs : ∀ t, (segmentAt L M t).IsFredholm) :
    DeterminantLimit l g (fun i => DetOrientation.segmentTransport (f i) (g i) (s i)) M (DetOrientation.segmentTransport L M o) :=
  doriCoherent.lim_segmentTransport h hg hs (eventually_segmentAt_isFredholm h.tends hg hs)

theorem segmentTransport_iff (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 M))
    (hs : ∀ t, (segmentAt L M t).IsFredholm) :
    DeterminantLimit l g (fun i => DetOrientation.segmentTransport (f i) (g i) (s i)) M (DetOrientation.segmentTransport L M o) ↔ DeterminantLimit l f s L o :=
  action_iff (by simpa using hs 0) hf _ fun _ h => h.segmentTransport hg hs

theorem radial (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (o : DetOrientation L) :
    DeterminantLimit l f (fun i => DetOrientation.segmentTransport L (f i) o) L o := by
  simpa only [DetOrientation.segmentTransport_self hL] using
    (const hL l o).segmentTransport hf (fun t => by rw [segmentAt_self]; exact hL)

/-- Convergence means the orientations eventually agree with segment transport. -/
theorem radial_iff (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) :
    DeterminantLimit l f s L o ↔ ∀ᶠ i in l, DetOrientation.segmentTransport L (f i) o = s i :=
  (radial hL hf o).converges_iff

theorem eventually_radial (h : DeterminantLimit l f s L o) :
    ∀ᶠ i in l, DetOrientation.segmentTransport L (f i) o = s i :=
  (radial_iff h.fred h.tends).mp h

end DeterminantLimit

namespace SignBundle.Converges

export DeterminantLimit (pathTransport segmentTransport eventually_radial)

end SignBundle.Converges

namespace DetOrientation

/-! ## Paths and naturality -/

variable {f : I → E →L[ℝ] F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem pathTransport_eq_segmentTransport (h : ∀ t, f t = segmentAt (f 0) (f 1) t) :
    pathTransport f = segmentTransport (f 0) (f 1) := by
  have aux (g : I → E →L[ℝ] F) (e : ∀ t, f t = g t) :
      pathTransport f = (cast (e 0)).trans ((pathTransport g).trans (cast (e 1).symm)) := by
    have := funext e
    subst g
    ext
    rfl
  exact aux _ h

theorem pathTransport_plus (hc : Continuous f) (h : ∀ t, Bijective (f t)) :
    pathTransport f (plus (f 0)) = plus (f 1) :=
  SignBundle.ContinuousSection.along (s := fun t => plus (f t))
    (fun t => DeterminantLimit.plus (h t) (hc.tendsto t)) doriCoherent

theorem segmentTransport_plus (h : ∀ t, Bijective (segmentAt L M t : E →L[ℝ] F)) :
    segmentTransport L M (plus L) = plus M := by
  have e := pathTransport_plus (mixI_continuous ..) h
  rwa [pathTransport_eq_segmentTransport (segmentAt_straight L M), mixI_zero, mixI_one] at e

/-- If the cone to the path is Fredholm, path transport is compatible
with the radial segment transports. -/
theorem pathTransport_radial (hc : Continuous f)
    (h : ∀ t u, (segmentAt L (f t) u).IsFredholm) (o : DetOrientation L) :
    pathTransport f (segmentTransport L (f 0) o) = segmentTransport L (f 1) o := by
  have hL : L.IsFredholm := by simpa using h 0 0
  exact SignBundle.ContinuousSection.along (s := fun t => segmentTransport L (f t) o)
    (fun t => (DeterminantLimit.const hL _ o).segmentTransport (hc.tendsto _) (h t)) doriCoherent

theorem pathTransport_cone (hc : Continuous f)
    (h : ∀ t u, (segmentAt (f 0) (f t) u).IsFredholm) :
    pathTransport f = segmentTransport (f 0) (f 1) := by
  have hL : (f 0).IsFredholm := by simpa using h 0 0
  ext o
  simpa only [segmentTransport_self hL] using pathTransport_radial hc h o

theorem pathTransport_compact (hc : Continuous f) (h0 : (f 0).IsFredholm)
    (h : ∀ t, IsCompactOperator (f t - f 0)) :
    pathTransport f = segmentTransport (f 0) (f 1) :=
  pathTransport_cone hc fun t => h0.segmentAt_compact (h t)

section
variable [CompleteSpace E'] [CompleteSpace F']
variable {g : I → E' →L[ℝ] F'}
  {p : I → E →L[ℝ] E'} {q : I → F →L[ℝ] F'}

/-- Naturality of transport. -/
theorem map_pathTransport (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ t, (f t).IsFredholm)
    (hp : Continuous p) (hq : Continuous q)
    (h : ∀ t, (f t).IsQuasiIso (g t) (p t) (q t)) (o : DetOrientation (f 0)) :
    map _ _ (p 1) (q 1) (pathTransport f o) = pathTransport g (map _ _ (p 0) (q 0) o) :=
  (doriCoherent.pathTransport_map doriCoherent hf hs
    (fun t => map (f t) (g t) (p t) (q t))
    (fun _ ho t => (ho t).map (hg.tendsto _) (hp.tendsto _) (hq.tendsto _)
      (h t) (.of_forall h)) o).symm

theorem map_segmentTransport_path (hs : ∀ t, (segmentAt L M t).IsFredholm)
    (hp : Continuous p) (hq : Continuous q)
    (h : ∀ t, (segmentAt L M t).IsQuasiIso (segmentAt L' M' t) (p t) (q t)) (o : DetOrientation L) :
    map _ _ (p 1) (q 1) (segmentTransport L M o) = segmentTransport L' M' (map _ _ (p 0) (q 0) o) := by
  -- Leave the orientation universally quantified to conveniently
  -- rewrite the endpoints (no casts needed).
  have e := map_pathTransport (mixI_continuous ..) (mixI_continuous ..) hs hp hq h
  rw [pathTransport_eq_segmentTransport (segmentAt_straight L M), pathTransport_eq_segmentTransport (segmentAt_straight L' M'),
    mixI_zero, mixI_one, mixI_zero, mixI_one] at e
  exact e o

variable {P : E →L[ℝ] E'} {Q : F →L[ℝ] F'}

theorem map_segmentTransport (hs : ∀ t, (segmentAt L M t).IsFredholm)
    (h : ∀ t, (segmentAt L M t).IsQuasiIso (segmentAt L' M' t) P Q) (o : DetOrientation L) :
    map _ _ P Q (segmentTransport L M o) = segmentTransport L' M' (map _ _ P Q o) :=
  map_segmentTransport_path hs continuous_const continuous_const h o

theorem map_segmentTransport_of_bijective (hs : ∀ t, (segmentAt L M t).IsFredholm)
    (hp : Bijective P) (hq : Bijective Q)
    (hL : ∀ x, L' (P x) = Q (L x)) (hM : ∀ x, M' (P x) = Q (M x)) (o : DetOrientation L) :
    map _ _ P Q (segmentTransport L M o) = segmentTransport L' M' (map _ _ P Q o) := by
  apply map_segmentTransport hs
  intro t
  apply IsQuasiIso.of_bijective hp hq
  intro x
  rw [segmentAt_apply, segmentAt_apply, hL, hM]
  rw [segmentAt, segmentAt, map_add, map_smul, map_smul]

end

variable [FiniteDimensional ℝ V]

theorem augment_pathTransport (hf : Continuous f) (hs : ∀ t, (f t).IsFredholm)
    {c : I → V →L[ℝ] F} (hc : Continuous c)
    (o : DetOrientation (f 0)) (v : LinearOrientation V) :
    augment _ (c 1) (pathTransport f o) v =
      pathTransport (fun t => (f t).coprod (c t)) (augment _ (c 0) o v) :=
  (doriCoherent.pathTransport_map doriCoherent hf hs (fun t p => augment _ (c t) p v)
    (fun _ h t => (h t).aug (hc.tendsto _) v) o).symm

theorem augment_segmentTransport (hs : ∀ t, (segmentAt L M t).IsFredholm)
    (C D : V →L[ℝ] F) (o : DetOrientation L) (v : LinearOrientation V) :
    augment M D (segmentTransport L M o) v =
      segmentTransport (L.coprod C) (M.coprod D) (augment L C o v) := by
  have hg (t : I) :
      (segmentAt L M t).coprod (segmentAt C D t) =
        segmentAt ((segmentAt L M 0).coprod (segmentAt C D 0)) ((segmentAt L M 1).coprod (segmentAt C D 1)) t := by
    simp only [mixI_zero, mixI_one, segmentAt_coprod]
  have e := augment_pathTransport (mixI_continuous ..) hs (mixI_continuous C D)
  rw [pathTransport_eq_segmentTransport (segmentAt_straight L M), pathTransport_eq_segmentTransport hg,
    mixI_zero, mixI_one, mixI_zero, mixI_one] at e
  exact e o v

end DetOrientation

end Yamabe.Fredholm

end

end OAI
