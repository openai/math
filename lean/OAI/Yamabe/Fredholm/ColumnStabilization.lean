module
public import OAI.Yamabe.Fredholm.OrientationLimits
public import OAI.Yamabe.Fredholm.IteratedAugmentation
public import OAI.Yamabe.Fredholm.SubspaceLimits

namespace OAI

/-!
# Column stabilization

First on the surjective locus, where determinant convergence should correspond
to convergence of oriented kernels, prove invariance under quasi-isomorphism and
column addition. Then for general Fredholm operators, surjectify by column addition.
The key step is independence of stabilization, proved using double stabilization.
-/

noncomputable section
public section
namespace Yamabe.Fredholm
open ContinuousLinearMap Function Filter Topology

variable {X : Type*} {l : Filter X} {E F E' F' V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {f : X → E →L[ℝ] F} {L : E →L[ℝ] F}

namespace DetOrientation

/-- Convergence of orientations via kernel convergence on the surjective locus. -/
@[expose] def KernelOrientationLimit (l : Filter X) (f : X → E →L[ℝ] F)
    (s : ∀ i, DetOrientation (f i)) (L : E →L[ℝ] F) (o : DetOrientation L) : Prop :=
  SubspaceLimit l (fun i => (f i).ker) (fun i => kernelOrientation _ (s i)) L.ker (kernelOrientation L o)

variable {s t : ∀ i, DetOrientation (f i)} {o : DetOrientation L}

theorem KernelOrientationLimit.congr (h : KernelOrientationLimit l f s L o)
    (e : ∀ᶠ i in l, s i = t i) : KernelOrientationLimit l f t L o :=
  SubspaceLimit.congr h (e.mono fun i => congrArg (kernelOrientation (f i)))

theorem KernelOrientationLimit.ev_eq (h : KernelOrientationLimit l f s L o)
    (ht : KernelOrientationLimit l f t L o) :
    ∀ᶠ i in l, s i = t i := by
  obtain ⟨c,h⟩ := h
  filter_upwards [h, SubspaceLimit.eventually_eq ht c] with i hi ht
  exact (kernelOrientation (f i)).injective (hi.symm.trans ht)

theorem kernelOrientationLimit_congr {p : DetOrientation L} (hp : o = p) (e : ∀ᶠ i in l, s i = t i) :
    KernelOrientationLimit l f s L o ↔ KernelOrientationLimit l f t L p := by
  subst p
  exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

theorem KernelOrientationLimit.smul (h : KernelOrientationLimit l f s L o) (a : ℤˣ) :
    KernelOrientationLimit l f (fun i => a • s i) L (a • o) := by
  simp only [KernelOrientationLimit, SignEquiv.map_smul]
  exact SubspaceLimit.smul a h

section Slim
variable [CompleteSpace E] [CompleteSpace F]

theorem exists_kernelOrientationLimit (hL : L.IsFredholm) (hs : Surjective L) (hf : Tendsto f l (𝓝 L))
    (o : DetOrientation L) : ∃ s, KernelOrientationLimit l f s L o := by
  obtain ⟨c⟩ := has_chart hL hs hf
  refine ⟨fun i => (kernelOrientation _).symm (LinearOrientation.fmap (c.map i) (kernelOrientation L o)), c, ?_⟩
  exact Eventually.of_forall fun i => (SignEquiv.apply_symm_apply ..).symm

theorem kernelOrientationLimit_iff_row [CompleteSpace W] {r : E →L[ℝ] W} {g : X → E →L[ℝ] W}
    (hL : L.IsFredholm) (hb : Bijective (L.prod r))
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 r)) :
    KernelOrientationLimit l f s L o ↔
      ∀ᶠ i in l, LinearOrientation.fmap (row (f i) (g i)) (kernelOrientation _ (s i)) =
        LinearOrientation.fmap (row L r) (kernelOrientation L o) := by
  obtain ⟨c, e⟩ := row_chart hL hb hf hg
  refine Iff.trans (b := ∀ᶠ i in l, LinearOrientation.fmap (c.map i) (kernelOrientation L o) = kernelOrientation _ (s i))
    ⟨fun h => SubspaceLimit.eventually_eq h c, fun h => ⟨c,h⟩⟩ ?_
  apply eventually_congr
  filter_upwards [e, c.bijective, (hf.clmProdBlock hg).eventually (bijective_eventually hb)]
    with i he hc hi
  rw [← he, LinearOrientation.fmap_comp_apply (bijective_row hi) hc, SignEquiv.apply_injective]
  exact eq_comm

variable {f' : X → E' →L[ℝ] F'} {L' : E' →L[ℝ] F'}
  {p : X → E →L[ℝ] E'} {P : E →L[ℝ] E'}
  {q : X → F →L[ℝ] F'} {Q : F →L[ℝ] F'}

/-- Kernel convergence is invariant under quasi-isomorphisms converging on
kernel vectors. -/
theorem kernelOrientationLimit_map_iff (hL : L.IsFredholm) (hs : Surjective L)
    (hf : Tendsto f l (𝓝 L))
    (hp : JointConvergence l p P)
    (hq : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i)) :
    KernelOrientationLimit l f' (fun i => map _ _ (p i) (q i) (s i)) L' (map L L' P Q o) ↔ KernelOrientationLimit l f s L o := by
  have push (t) (h : KernelOrientationLimit l f t L o) :
      KernelOrientationLimit l f' (fun i => map _ _ (p i) (q i) (t i)) L' (map L L' P Q o) := by
    rw [KernelOrientationLimit, kernelOrientation_map hs]
    refine (SubspaceLimit.fmap (Ts := fun i => ((f i).kerMap (f' i) (p i)).toLinearMap)
      h (he.mono fun i hi => hi.ker_bijective) ?_ ?_).congr ?_
    · exact hq.ker_bijective
    · intro x y hxy
      change Tendsto _ _ (𝓝 (L.kerMap L' P y).val)
      rw [kerMap_apply hq.comm]
      exact (hp hxy).congr' <| he.mono fun i hi => (kerMap_apply hi.comm (x i)).symm
    · exact (hf.eventually (hL.eventually_surjective hs)).mono fun _ hi => (kernelOrientation_map hi _).symm
  refine ⟨fun h => ?_, push s⟩
  obtain ⟨t, ht⟩ := exists_kernelOrientationLimit hL hs hf o
  exact ht.congr (((push t ht).ev_eq h).mono fun i hi => (map _ _ _ _).injective hi)

end Slim

theorem augment_border {r : E →L[ℝ] W} (hb : Bijective (L.prod r)) (C : V →L[ℝ] F) :
    Bijective ((L.coprod C).prod (r.prodMap (.id ℝ V))) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x, v⟩ h
    change (L x + C v, r x, v) = (0, 0, 0) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hx, hr, rfl⟩
    rw [map_zero, add_zero] at hx
    refine Prod.ext (hb.injective ?_) rfl
    change L.prod r x = L.prod r 0
    rw [map_zero]
    exact Prod.ext hx hr
  · rintro ⟨y, w, v⟩
    obtain ⟨x, hx⟩ := hb.surjective (y - C v, w)
    exact ⟨(x, v), Prod.ext (eq_sub_iff_add_eq.mp (congrArg Prod.fst hx))
      (Prod.ext (congrArg Prod.snd hx) rfl)⟩

/-- In the surjective case, reading with rows `(r, id)` after adding
columns corresponds to first reading with `r`, then taking product with
the parameter orientation. -/
theorem frameOrientation_kernelOrientation [FiniteDimensional ℝ V] (hL : L.IsFredholm)
    {r : E →L[ℝ] W} (hb : Bijective (L.prod r)) (C : V →L[ℝ] F)
    (o : DetOrientation L) (v : LinearOrientation V) :
    LinearOrientation.fmap (row (L.coprod C) (r.prodMap (.id ℝ V))) (kernelOrientation _ (augment L C o v)) =
      LinearOrientation.prod (LinearOrientation.fmap (row L r) (kernelOrientation L o)) v := by
  have := hL.ker_finiteDimensional
  have hb₀ := bijective_row hb
  have hb₁ := bijective_row (augment_border hb C)
  let e := LinearEquiv.ofBijective _ hb₀
  let e' := LinearEquiv.ofBijective _ hb₁
  let k := (e.prodCongr (LinearEquiv.refl ℝ V)).trans e'.symm
  have eq (x) : e' (k x) = (e x.1, x.2) := e'.apply_symm_apply _
  have hl (x : L.ker) : (k (x,0)).val = (x.val, 0) := by
    let y : (L.coprod C).ker :=
      ⟨(x,0), show L x + C 0 = 0 by rw [map_zero, add_zero]; exact x.property⟩
    have : k (x,0) = y := e'.injective (eq _)
    exact congrArg Subtype.val this
  have hr (x) : (k x).val.2 = x.2 := congrArg Prod.snd (eq x)
  rw [kernelOrientation_aug' hL ((bijective_prod_iff _).mp hb).1 k hl hr,
    LinearOrientation.fmap_of_bijective hb₀, LinearOrientation.fmap_of_bijective hb₁]
  change LinearOrientation.map e' _ = LinearOrientation.prod (LinearOrientation.map e _) _
  unfold k
  rw [LinearOrientation.map_trans_apply, LinearOrientation.map_map_symm, LinearOrientation.map_prodCongr, LinearOrientation.map_refl]
  rfl

/-- Convergence of determinant orientations by adding columns. -/
@[expose]
def ColumnTest (l : Filter X) (f : X → E →L[ℝ] F)
    (s : ∀ i, DetOrientation (f i)) (L : E →L[ℝ] F) (o : DetOrientation L)
    (c : X → V →L[ℝ] F) (C : V →L[ℝ] F) (v : LinearOrientation V) : Prop :=
  KernelOrientationLimit l (fun i => (f i).coprod (c i)) (fun i => augment _ _ (s i) v)
    (L.coprod C) (augment L C o v)

variable {c : X → V →L[ℝ] F} {C : V →L[ℝ] F}

theorem test_orientation (v v' : LinearOrientation V) :
    ColumnTest l f s L o c C v ↔ ColumnTest l f s L o c C v' := by
  unfold ColumnTest
  constructor <;> intro h
  · rw [← sdiv_smul v' v]
    simp only [SignEquiv.map_smul]
    exact h.smul _
  · rw [← sdiv_smul v v']
    simp only [SignEquiv.map_smul]
    exact h.smul _

theorem surjective_coprod (hs : Surjective L) (C : V →L[ℝ] F) :
    Surjective (L.coprod C) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨(x, 0), show L x + C 0 = _ by rw [map_zero, add_zero]⟩

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V]

theorem test_row [CompleteSpace W]
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hc : Tendsto c l (𝓝 C))
    {r : E × V →L[ℝ] W} {g : X → E × V →L[ℝ] W}
    (hb : Bijective ((L.coprod C).prod r)) (hg : Tendsto g l (𝓝 r)) (v : LinearOrientation V) :
    ColumnTest l f s L o c C v ↔
      ∀ᶠ i in l, frameOrientation (f i) (c i) (g i) v (s i) = frameOrientation L C r v o := by
  unfold ColumnTest
  rw [kernelOrientationLimit_iff_row (hL.coprod C) hb (hf.clmCoprodBlock hc) hg]
  rfl

/-- After surjectivity has been achieved, further stabilization does not affect the
convergence test. -/
theorem test_kernelOrientation (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hs : Surjective L) (hc : Tendsto c l (𝓝 C)) (v : LinearOrientation V) :
    ColumnTest l f s L o c C v ↔ KernelOrientationLimit l f s L o := by
  have hb := prod_defaultRow hL hs
  rw [kernelOrientationLimit_iff_row hL hb hf tendsto_const_nhds]
  unfold ColumnTest
  rw [kernelOrientationLimit_iff_row (hL.coprod C) (augment_border hb C) (hf.clmCoprodBlock hc) tendsto_const_nhds]
  apply eventually_congr
  filter_upwards [eventually_fredholm hL hf,
    (hf.clmProdBlock tendsto_const_nhds).eventually (bijective_eventually hb)]
    with i h hi
  rw [frameOrientation_kernelOrientation h hi, frameOrientation_kernelOrientation hL hb]
  exact (LinearOrientation.prod.flip v).apply_injective

section
variable {f' : X → E' →L[ℝ] F'} {L' : E' →L[ℝ] F'}
  {p : X → E →L[ℝ] E'} {P : E →L[ℝ] E'}
  {q : X → F →L[ℝ] F'} {Q : F →L[ℝ] F'}

/-- Invariance of the kernel convergence test under quasi-isomorphisms and a
fixed linear change of parameters. -/
theorem test_map
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hs : Surjective (L.coprod C))
    (hc : Tendsto c l (𝓝 C)) (hp : JointConvergence l p P)
    (hq : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i))
    {c' : X → W →L[ℝ] F'} {C' : W →L[ℝ] F'}
    (r : V →L[ℝ] W) (hr : Bijective r)
    (hC : ∀ x, C' (r x) = Q (C x))
    (hec : ∀ᶠ i in l, ∀ x, c' i (r x) = q i (c i x)) (v : LinearOrientation V) (w : LinearOrientation W) :
    ColumnTest l f' (fun i => map _ _ (p i) (q i) (s i)) L' (map _ _ P Q o) c' C' w ↔
      ColumnTest l f s L o c C v := by
  have he' := (he.and hec).mono fun _ ⟨h,e⟩ => h.coprod hr e
  rw [test_orientation w (LinearOrientation.fmap r.toLinearMap v)]
  unfold ColumnTest
  refine Iff.trans ?_ (kernelOrientationLimit_map_iff (hL.coprod C) hs (hf.clmCoprodBlock hc)
    (hp.prodMap JointConvergence.const) (hq.coprod hr hC) he')
  symm
  refine kernelOrientationLimit_congr (map_augment hL hq hr hC o v) ?_
  filter_upwards [eventually_fredholm hL hf, he, hec] with i h hi hc
  exact map_augment h hi hr hc (s i) v

end

variable {d : X → W →L[ℝ] F} {D : W →L[ℝ] F}

theorem test_change
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hs : Surjective (L.coprod C))
    (hc : Tendsto c l (𝓝 C))
    (r : V →L[ℝ] W) (hr : Bijective r)
    (hC : ∀ x, D (r x) = C x)
    (hec : ∀ᶠ i in l, ∀ x, d i (r x) = c i x) (v : LinearOrientation V) (w : LinearOrientation W) :
    ColumnTest l f s L o c C v ↔ ColumnTest l f s L o d D w := by
  have h := test_map (s := s) (o := o) hL hf hs hc JointConvergence.const (IsQuasiIso.refl L)
    (Eventually.of_forall fun i => IsQuasiIso.refl (f i)) r hr hC hec v w
  simpa only [map_refl] using h.symm

variable [FiniteDimensional ℝ W]

theorem test_double
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hs : Surjective ((L.coprod C).coprod D))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D))
    (v : LinearOrientation V) (w : LinearOrientation W) :
    ColumnTest l (fun i => (f i).coprod (c i)) (fun i => augment _ _ (s i) v)
      (L.coprod C) (augment L C o v) d D w ↔
    ColumnTest l f s L o (fun i => (c i).coprod (d i)) (C.coprod D) (LinearOrientation.prod v w) := by
  unfold ColumnTest
  refine (kernelOrientationLimit_map_iff ((hL.coprod C).coprod D) hs
    ((hf.clmCoprodBlock hc).clmCoprodBlock hd) JointConvergence.const (quasi_assoc L C D)
    (Eventually.of_forall fun i => quasi_assoc (f i) (c i) (d i))).symm.trans ?_
  refine kernelOrientationLimit_congr (augment_assoc hL C D o v w) ?_
  exact (eventually_fredholm hL hf).mono fun i hi => augment_assoc hi (c i) (d i) (s i) v w

theorem test_extend
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hC : Surjective (L.coprod C))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D))
    (v : LinearOrientation V) (w : LinearOrientation W) :
    ColumnTest l f s L o c C v ↔
    ColumnTest l f s L o (fun i => (c i).coprod (d i)) (C.coprod D) (LinearOrientation.prod v w) := by
  rw [← test_double hL hf (surjective_coprod hC D) hc hd,
    test_kernelOrientation (hL.coprod C) (hf.clmCoprodBlock hc) hC hd]
  rfl

/-- Independence of stabilization. -/
theorem test_indep
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hC : Surjective (L.coprod C)) (hD : Surjective (L.coprod D))
    (hc : Tendsto c l (𝓝 C)) (hd : Tendsto d l (𝓝 D))
    (v : LinearOrientation V) (w : LinearOrientation W) :
    ColumnTest l f s L o c C v ↔ ColumnTest l f s L o d D w := by
  have hs := (quasi_assoc L C D).surjective_iff.mp (surjective_coprod hC D)
  let r := ContinuousLinearEquiv.prodComm ℝ V W
  rw [test_extend hL hf hC hc hd v w, test_extend hL hf hD hd hc w v]
  refine test_change hL hf hs (hc.clmCoprodBlock hd) r r.bijective ?_ ?_ _ _
  · exact fun x => add_comm (D x.2) (C x.1)
  · exact Eventually.of_forall fun i x => add_comm (d i x.2) (c i x.1)

end DetOrientation

open DetOrientation

variable {s t : ∀ i, DetOrientation (f i)} {o : DetOrientation L}
variable {c : X → V →L[ℝ] F} {C : V →L[ℝ] F}
variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V]

namespace DeterminantLimit

/-- Characterization of determinant orientation convergence by **any**
stabilization. -/
theorem iff_test (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hs : Surjective (L.coprod C)) (hc : Tendsto c l (𝓝 C)) (v : LinearOrientation V) :
    DeterminantLimit l f s L o ↔ ColumnTest l f s L o c C v := by
  have h := defaultColumn_spec hL
  have hb := prod_defaultRow (hL.coprod _) h
  have hi := test_indep (s := s) (o := o) hL hf hs h hc tendsto_const_nhds v (LinearOrientation.pos _)
  have hr := test_row (s := s) (o := o) hL hf tendsto_const_nhds hb tendsto_const_nhds (LinearOrientation.pos _)
  have e : DeterminantLimit l f s L o ↔ ∀ᶠ i in l, frameIdentification L (f i) (s i) = o :=
    ⟨ev_rel, rel hL hf⟩
  refine e.trans (Iff.trans ?_ (hi.trans hr).symm)
  simp only [frameIdentification, SignEquiv.trans_apply, SignEquiv.symm_apply_eq]

theorem iff_chart [CompleteSpace W] (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hc : Tendsto c l (𝓝 C))
    {r : E × V →L[ℝ] W} {g : X → E × V →L[ℝ] W}
    (hb : Bijective ((L.coprod C).prod r)) (hg : Tendsto g l (𝓝 r)) (v : LinearOrientation V) :
    DeterminantLimit l f s L o ↔ ∀ᶠ i in l, frameOrientation (f i) (c i) (g i) v (s i) = frameOrientation L C r v o :=
  (iff_test hL hf ((bijective_prod_iff _).mp hb).1 hc v).trans (test_row hL hf hc hb hg v)

/-- On the surjective locus, convergence is equivalent to convergence of
kernel orientations under any continuous trivialization of the kernels. -/
theorem surjective_iff (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hs : Surjective L) :
    DeterminantLimit l f s L o ↔
      SubspaceLimit l (fun i => (f i).ker) (fun i => kernelOrientation _ (s i)) L.ker (kernelOrientation L o) := by
  obtain ⟨_,D,hD⟩ := hL.exists_column
  have hi := iff_test (s := s) (o := o) hL hf hD tendsto_const_nhds (LinearOrientation.pos _)
  have he := hi.trans (test_kernelOrientation hL hf hs tendsto_const_nhds _)
  exact he

theorem kernel (h : DeterminantLimit l f s L o) (hs : Surjective L) :
    SubspaceLimit l (fun i => (f i).ker) (fun i => kernelOrientation _ (s i)) L.ker (kernelOrientation L o) :=
  (surjective_iff h.fred h.tends hs).mp h

theorem row_iff [CompleteSpace W] (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    {r : E →L[ℝ] W} {g : X → E →L[ℝ] W}
    (hb : Bijective (L.prod r)) (hg : Tendsto g l (𝓝 r)) :
    DeterminantLimit l f s L o ↔
      ∀ᶠ i in l, LinearOrientation.fmap (row (f i) (g i)) (kernelOrientation _ (s i)) =
        LinearOrientation.fmap (row L r) (kernelOrientation L o) := by
  rw [surjective_iff hL hf ((bijective_prod_iff _).mp hb).1]
  exact kernelOrientationLimit_iff_row hL hb hf hg

/-- Canonical orientations near an invertible operator. -/
theorem plus (hb : Bijective L) (hf : Tendsto f l (𝓝 L)) :
    DeterminantLimit l f (fun i => DetOrientation.plus (f i)) L (DetOrientation.plus L) := by
  have := subsingleton_ker hb.injective
  have hL := isFredholm_of_bijective hb
  obtain ⟨k⟩ := has_chart hL hb.surjective hf
  refine (surjective_iff hL hf hb.surjective).mpr ⟨k, Eventually.of_forall fun i => ?_⟩
  simp only [kernelOrientation_plus, LinearOrientation.fmap_pos_of_subsingleton]

theorem ev_plus_iff (h : DeterminantLimit l f s L o) (hb : Bijective L) :
    ∀ᶠ i in l, s i = DetOrientation.plus (f i) ↔ o = DetOrientation.plus L :=
  h.eventually_eq_iff (plus hb h.tends)

theorem aug_iff (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hc : Tendsto c l (𝓝 C)) (v : LinearOrientation V) :
    DeterminantLimit l (fun i => (f i).coprod (c i)) (fun i => DetOrientation.augment _ _ (s i) v)
      (L.coprod C) (DetOrientation.augment L C o v) ↔ DeterminantLimit l f s L o := by
  obtain ⟨_,D,hD⟩ := (hL.coprod C).exists_column
  refine (iff_test (hL.coprod C) (hf.clmCoprodBlock hc) hD tendsto_const_nhds
      (LinearOrientation.pos _)).trans ((test_double hL hf hD hc tendsto_const_nhds _ _).trans ?_)
  exact (iff_test hL hf ((quasi_assoc L C D).surjective_iff.mp hD)
    (hc.clmCoprodBlock tendsto_const_nhds) _).symm

/-- Stabilization is continuous (and reflects convergence). The augmented
operators need not be surjective. -/
theorem aug (h : DeterminantLimit l f s L o) (hc : Tendsto c l (𝓝 C)) (v : LinearOrientation V) :
    DeterminantLimit l (fun i => (f i).coprod (c i)) (fun i => DetOrientation.augment _ _ (s i) v)
      (L.coprod C) (DetOrientation.augment L C o v) :=
  (aug_iff h.fred h.tends hc v).mpr h

theorem ev_chart [CompleteSpace W] (h : DeterminantLimit l f s L o)
    (hc : Tendsto c l (𝓝 C)) {r : E × V →L[ℝ] W} {g : X → E × V →L[ℝ] W}
    (hb : Bijective ((L.coprod C).prod r)) (hg : Tendsto g l (𝓝 r)) (v : LinearOrientation V) :
    ∀ᶠ i in l, frameOrientation (f i) (c i) (g i) v (s i) = frameOrientation L C r v o :=
  (iff_chart h.fred h.tends hc hb hg v).mp h

end DeterminantLimit

namespace SignBundle.Converges

export DeterminantLimit (kernel ev_plus_iff aug ev_chart)

end SignBundle.Converges

namespace DetOrientation

theorem germ [CompleteSpace W] (hL : L.IsFredholm)
    {r : E × V →L[ℝ] W} (hb : Bijective ((L.coprod C).prod r)) (v : LinearOrientation V) :
    ∀ᶠ M in 𝓝 L, ∀ p, frameOrientation L C r v (frameIdentification L M p) = frameOrientation M C r v p := by
  let o := plus L
  filter_upwards [(DeterminantLimit.of_rel hL tendsto_id o).ev_chart tendsto_const_nhds hb
    tendsto_const_nhds v] with M h
  have e : (frameIdentification L M).trans (frameOrientation L C r v) = frameOrientation M C r v := by
    apply SignEquiv.ext_at ((frameIdentification L M).symm o)
    rw [SignEquiv.trans_apply, SignEquiv.apply_symm_apply]
    exact h.symm
  exact fun p => DFunLike.congr_fun e p

theorem germ_near [CompleteSpace W] (hL : L.IsFredholm)
    {r : E × V →L[ℝ] W} (hb : Bijective ((L.coprod C).prod r)) (v : LinearOrientation V) :
    ∀ᶠ M in 𝓝 L, ∀ᶠ N in 𝓝 M, ∀ p,
      frameOrientation M C r v (frameIdentification M N p) = frameOrientation N C r v p := by
  filter_upwards [hL.eventually,
    ((tendsto_id.clmCoprodBlock tendsto_const_nhds).clmProdBlock tendsto_const_nhds).eventually
      (bijective_eventually hb)] with M h hb
  exact germ h.1 hb v

theorem rel_triangle (hL : L.IsFredholm) :
    ∀ᶠ M in 𝓝 L, ∀ᶠ N in 𝓝 M, ∀ p, frameIdentification L M (frameIdentification M N p) = frameIdentification L N p := by
  let C := (defaultColumn L).2
  let r := defaultRow (L.coprod C)
  have hb := prod_defaultRow (hL.coprod C) (defaultColumn_spec hL)
  filter_upwards [germ_near hL hb (LinearOrientation.pos _)] with M h
  filter_upwards [h] with N h p
  have e := congrArg (frameOrientation L C r (LinearOrientation.pos _)).symm (h p)
  exact e

end DetOrientation

/-- The determinant orientations form a sign local system over the Fredholm locus. -/
theorem doriCoherent : (determinantBundle (E := E) (F := F)).Coherent where
  identify_smul x y s o := (frameIdentification x y).map_smul s o
  refl _ o := frameIdentification_self _ o
  local_trans h := (rel_triangle h).mono fun _ h _ => h.mono fun _ e _ => e

namespace DeterminantLimit

variable [CompleteSpace E'] [CompleteSpace F']
variable {f' : X → E' →L[ℝ] F'} {L' : E' →L[ℝ] F'}
  {p : X → E →L[ℝ] E'} {P : E →L[ℝ] E'}
  {q : X → F →L[ℝ] F'} {Q : F →L[ℝ] F'}

/-- Convergence is preserved and reflected by a family of quasi-isomorphisms.
It suffices that horizontal maps converge on convergent vectors for the domains,
and pointwise for the codomains. -/
theorem map_joint_iff (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hf' : Tendsto f' l (𝓝 L')) (hp : JointConvergence l p P)
    (hq : ∀ y, Tendsto (fun i => q i y) l (𝓝 (Q y)))
    (h : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i)) :
    DeterminantLimit l f' (fun i => DetOrientation.map _ _ (p i) (q i) (s i)) L' (DetOrientation.map _ _ P Q o) ↔
    DeterminantLimit l f s L o := by
  obtain ⟨n,D,hD⟩ := hL.exists_column
  let r := ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hr : Bijective r := bijective_id
  have hc : ∀ x, (Q.comp D) (r x) = Q (D x) := fun _ => rfl
  have hs := (h.coprod hr hc).surjective_iff.mp hD
  have ht : Tendsto (fun i => (q i).comp D) l (𝓝 (Q.comp D)) :=
    tendsto_clm_finiteDimensional fun x => hq (D x)
  rw [iff_test (h.isFredholm_iff.mp hL) hf' hs ht (LinearOrientation.pos _),
    iff_test hL hf hD tendsto_const_nhds (LinearOrientation.pos _)]
  exact test_map hL hf hD tendsto_const_nhds hp h he r hr hc
    (Eventually.of_forall fun _ _ => rfl) _ _

theorem map_joint (ho : DeterminantLimit l f s L o) (hf' : Tendsto f' l (𝓝 L'))
    (hp : JointConvergence l p P) (hq : JointConvergence l q Q)
    (h : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i)) :
    DeterminantLimit l f' (fun i => DetOrientation.map _ _ (p i) (q i) (s i)) L' (DetOrientation.map _ _ P Q o) :=
  (map_joint_iff ho.fred ho.tends hf' hp (fun _ => hq tendsto_const_nhds) h he).mpr ho

theorem map_iff (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hf' : Tendsto f' l (𝓝 L'))
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q))
    (h : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i)) :
    DeterminantLimit l f' (fun i => DetOrientation.map _ _ (p i) (q i) (s i)) L' (DetOrientation.map _ _ P Q o) ↔
    DeterminantLimit l f s L o :=
  map_joint_iff hL hf hf' (jointCL hp) (fun _ => tendsto_applyL hq tendsto_const_nhds) h he

/-- Transport by converging quasi-isomorphisms. -/
theorem map (ho : DeterminantLimit l f s L o) (hf' : Tendsto f' l (𝓝 L'))
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q))
    (h : L.IsQuasiIso L' P Q) (he : ∀ᶠ i in l, (f i).IsQuasiIso (f' i) (p i) (q i)) :
    DeterminantLimit l f' (fun i => DetOrientation.map _ _ (p i) (q i) (s i)) L' (DetOrientation.map _ _ P Q o) :=
  ho.map_joint hf' (jointCL hp) (jointCL hq) h he

end DeterminantLimit

namespace SignBundle.Converges

export DeterminantLimit (map_joint map)

end SignBundle.Converges

end Yamabe.Fredholm

end

end

end OAI
