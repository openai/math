import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import OAI.Topology.AlexanderSpanier.Complex
import OAI.Topology.AlexanderSpanier.TupleCochain

/-!
Quotienting tuple cochains by local vanishing gives Alexander–Spanier cohomology. Restriction
identifies relative cohomology with compactly supported cohomology of the complement.
-/

/-! ## Alexander–Spanier cohomology -/

namespace OAI.Topology.AlexanderSpanier

open Function Filter _root_.Topology Set
noncomputable section

variable {R X Y : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Set X} {D : Set Y}

/-- Locally zero (in all the arguments at once). -/
def TupleCochain.NullAt {n} (p : TupleCochain R X n) (x : X) := ∃ U ∈ 𝓝 x, TupleCochain.ZeroOn p U

namespace TupleCochain.NullAt
variable {n} {p q : TupleCochain R X n} {x : X}

lemma add (h : p.NullAt x) (e : q.NullAt x) : NullAt (p+q) x := by
  obtain ⟨U, hU, h⟩ := h; obtain ⟨V, hV, e⟩ := e
  exact ⟨U∩V, inter_mem hU hV, (h.mono inter_subset_left).add (e.mono inter_subset_right)⟩

lemma smul (a : R) (e : p.NullAt x) : NullAt (a • p) x := by
  obtain ⟨U, hU, h⟩ := e; exact ⟨_, hU, h.smul a⟩

lemma diff (e : p.NullAt x) : NullAt (TupleCochain.diff n p) x := by
  obtain ⟨U, hU, h⟩ := e; exact ⟨_, hU, h.diff⟩

lemma pull (f : X → Y) {p : TupleCochain R Y n} (h : NullAt p (f x)) (e : ContinuousAt f x) :
    NullAt (TupleCochain.pull f n p) x := by
  obtain ⟨U, hU, h⟩ := h; exact ⟨f ⁻¹' U, e.preimage_mem_nhds hU, h.pull f (fun _ hh => hh)⟩

lemma prism {p : TupleCochain R Y (n+1)} (f g : X → Y) (h : NullAt p (f x))
    (e : f x = g x) (u : ContinuousAt f x) (v : ContinuousAt g x) :
      NullAt (TupleCochain.prism f g n p) x := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨f ⁻¹' U ∩ g ⁻¹' U, inter_mem (u.preimage_mem_nhds hU) (v.preimage_mem_nhds (e ▸ hU)),
    h.prism (fun _ hh => hh.1) (fun _ hh => hh.2)⟩

lemma isOpen_nullAt (p : TupleCochain R X n) : IsOpen {x | p.NullAt x} := isOpen_iff_mem_nhds.mpr (by
  rintro x ⟨V, hv, h⟩; exact mem_of_superset (interior_mem_nhds.mpr hv) fun y hy =>
    (show ∃ U ∈ 𝓝 y, _ from ⟨V, mem_interior_iff_mem_nhds.mp hy, h⟩))

end TupleCochain.NullAt
variable (R A)

def locallyZero (n) : Submodule R (TupleCochain R X (n+1)) where
  carrier := {p | ∀ x ∈ A, p.NullAt x}
  zero_mem' _ _ := ⟨univ, univ_mem, fun _ _ => rfl⟩
  add_mem' h e x hx := (h x hx).add (e x hx)
  smul_mem' a _ h x hx := (h x hx).smul a

abbrev Germ (n) := TupleCochain R X (n+1) ⧸ locallyZero R A n

/-- Unreduced complex of Alexander–Spanier cochains, optionally just germed at A. -/
def germComplex : Complex R where
  M n := ModuleCat.of R (Germ R A n)
  d n := (locallyZero R A n).mapQ (locallyZero R A (n+1)) (TupleCochain.d _) (fun _ h x hx => (h x hx).diff)
  d_comp_d n x := by
    obtain ⟨x, rfl⟩ := (locallyZero R A n).mkQ_surjective x
    change (locallyZero R A _).mkQ (TupleCochain.diff (n+1+1) (TupleCochain.diff (n+1) x)) =
      (0 : Germ R A _)
    rw [TupleCochain.diff_diff, map_zero]

abbrev absolute (X : Type) [TopologicalSpace X] := germComplex R (Set.univ : Set X)

variable {R}

def germ (n) : TupleCochain R X (n+1) →ₗ[R] (germComplex R A).M n := (locallyZero R A n).mkQ

lemma germ_surjective (R : Type) [Ring R] (n) : Surjective (germ (R := R) A n) :=
  (locallyZero R A n).mkQ_surjective

lemma germ_zero {n} {p : TupleCochain R X (n+1)} : germ A n p = 0 ↔ ∀ x ∈ A, p.NullAt x :=
  Submodule.Quotient.mk_eq_zero _

lemma germ_eq {n} {p q : TupleCochain R X (n+1)} :
    germ A n p = germ A n q ↔ ∀ x ∈ A, TupleCochain.NullAt (p-q) x := by
  rw [← sub_eq_zero, ← map_sub, germ_zero]

lemma germ_d (n p) : (germComplex R A).d n (germ A n p) = germ A _ (TupleCochain.diff _ p) := rfl

lemma germ_Z {n p} :
    germ A n p ∈ (germComplex R A).Z n ↔ ∀ x ∈ A, TupleCochain.NullAt (TupleCochain.diff _ p) x :=
  germ_zero _

variable (R) {A}

def germPullback (f : X → Y) (h : MapsTo f A D) (e : ∀ x ∈ A, ContinuousAt f x) :
    (germComplex R D).Map (germComplex R A) where
  component n := (locallyZero R D n).mapQ (locallyZero R A n) (TupleCochain.pull f _) (fun _ u x hx => (u _ (h hx)).pull f (e x hx))
  commutes n x := by
    obtain ⟨x, rfl⟩ := germ_surjective D R n x
    exact congrArg (germ A (n+1)) (TupleCochain.pull_diff (n+1) f x).symm

lemma germPullback_germ (n p) (f : X → Y) (h : MapsTo f A D) (e) :
    (germPullback R f h e).component n (germ D n p) = germ A _ (TupleCochain.pull f _ p) := rfl

/-- The prism calculation also when the maps are only known close enough for a particular
cocycle on the target. Use in both homotopy and strong excision proof. -/
lemma prism (f g : X → Y) (hf : MapsTo f A D) (hg : MapsTo g A D) (ef eg) (n)
    (v : (germComplex R D).Z n) (p : TupleCochain R Y (n+1)) (hv : v.val = germ D n p)
    (e : germ A n (TupleCochain.prism f g (n+1) (TupleCochain.diff _ p)) = 0) :
    (germPullback R g hg eg).component n v.val - (germPullback R f hf ef).component n v.val ∈
      (germComplex R A).B n := by
  rw [hv, germPullback_germ, germPullback_germ, ← map_sub, TupleCochain.prism_identity, map_add, e,
      zero_add]
  cases n with
  | zero => exact (map_zero _)
  | succ n => exact ⟨_,germ_d A n _⟩

lemma germPullback_congr (f g : X → Y) (hf : MapsTo f A D) (hg : MapsTo g A D) (ef eg)
    (h : EqOn f g A) (n) :
    (germPullback R g hg eg).onH n = (germPullback R f hf ef).onH n := Complex.Map.onH_congr
      (fun v => by
  obtain ⟨p, hp⟩ := germ_surjective D R _ v.val; apply prism _ f g hf hg ef eg n v p hp.symm
  have he := (germ_Z D).1 (hp.symm ▸ v.prop)
  exact (germ_zero _).2 fun x hx => (he (f x) (hf hx)).prism f g (h hx) (ef x hx) (eg x hx))

variable {W : Type} [TopologicalSpace W] {E : Set W}

lemma germPullback_comp (f : X → Y) (g : Y → W) (hf : MapsTo f A D) (hg : MapsTo g D E) (ef eg) (e)
    (n) :
    (germPullback R (g ∘ f) (hg.comp hf) e).onH n = ((germPullback R g hg eg).comp
        (germPullback R f hf ef)).onH n :=
  Complex.Map.onH_congr (fun x => by
    obtain ⟨x, hx⟩ := x; obtain ⟨x, rfl⟩ := germ_surjective E R n x
    simp only [Complex.Map.comp_apply, germPullback_germ]
    change ?p - ( ?p : (germComplex R A).M n ) ∈ (germComplex R A).B n
    simp)

lemma germPullback_id (n) :
    (germPullback R id (mapsTo_id A) (fun _ _ => continuousAt_id)).onH n =
      (Complex.Map.id _).onH n :=
  Complex.Map.onH_congr (fun x => by
    obtain ⟨x, hx⟩ := x; obtain ⟨x, rfl⟩ := germ_surjective A R n x
    change germ A n _ - germ A n x ∈ _; rw [show TupleCochain.pull id _ x = x from rfl]; simp)

end

end OAI.Topology.AlexanderSpanier

/-!
## Very tight continuity at a closed subset

Taking ambient germs only at A gives the cohomology of A.
-/

namespace OAI.Topology.AlexanderSpanier

open Function Filter _root_.Topology Set TopologicalSpace Metric
noncomputable section

variable (R : Type) {X Y : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace Y]

variable (A : Set X)

def restrictToSet : (germComplex R A).Map (absolute R A) :=
  germPullback R (Subtype.val : A → X) (fun x _ => x.prop)
    (fun _ _ => continuous_subtype_val.continuousAt)

lemma subsingleton_germ_empty {n : ℕ} (he : A = ∅) : Subsingleton ((germComplex R A).M n) := by
  subst A; refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := germ_surjective _ R _ x; obtain ⟨y, rfl⟩ := germ_surjective _ R _ y; apply (germ_eq _).2; simp

include A in
private theorem exists_pointwise_retraction [MetrizableSpace X] (h : IsCompact A) (e : A.Nonempty) :
    ∃ f : X → A, (∀ x ∈ A, ContinuousAt f x) ∧ (∀ x : A, f x.val = x) := by
  let := metrizableSpaceMetric X
  choose p hp he using h.exists_infDist_eq_dist e
  have hs (x : X) (hx : x ∈ A) : p x = x := by rw [eq_comm, ← dist_eq_zero, ← he]; exact infDist_zero_of_mem hx
  refine ⟨fun x => ⟨p x, hp x⟩, fun x hx => ?_, fun x => Subtype.ext (hs _ x.prop)⟩
  rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε/2, half_pos hε, fun _ hg => ?_⟩
  rename_i y
  change dist (p y) (p x) < _
  rw [hs x hx]; have hq := dist_triangle_left (p y) x y
  have hi : dist y (p y) ≤ dist y x := he _ ▸ infDist_le_dist_of_mem hx
  linarith

def restrictionEquiv [MetrizableSpace X] (h : IsCompact A) (n) :
    (germComplex R A).H n ≃ₗ[R] (absolute R A).H n :=
  LinearEquiv.ofBijective ((restrictToSet R A).onH n) (by
  rcases A.eq_empty_or_nonempty with he|he
  · apply Complex.Map.bijective_onH; intro i
    have := subsingleton_germ_empty R A (n := i) he
    have : Subsingleton ((absolute R A).M i) := subsingleton_germ_empty R _ (univ_eq_empty_iff.mpr (by rw [Set.isEmpty_coe_sort]; exact he))
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨f, hf, e⟩ := exists_pointwise_retraction A h he
  let p : (absolute R A).Map (germComplex R A) := germPullback R f (mapsTo_univ ..) hf
  constructor
  · apply LeftInverse.injective (g := p.onH n); intro x
    rw [← Complex.Map.onH_comp]
    change ((germPullback R (Subtype.val : A → X) _ _).comp (germPullback R f _ _)).onH _ _ = _
    have hc (x : X) (hx : x ∈ A) := continuous_subtype_val.continuousAt.comp (hf x hx)
    erw [← germPullback_comp R f _ _ _ _ _ hc, germPullback_congr R id _ (mapsTo_id A) _
        (fun _ _ => continuousAt_id) hc
      (fun x hx => (congrArg Subtype.val (e ⟨x, hx⟩)).symm), germPullback_id, Complex.Map.onH_id]
  apply RightInverse.surjective (g := p.onH n); intro x
  rw [← Complex.Map.onH_comp]
  change ((germPullback R f _ _).comp (germPullback R (Subtype.val : A → X) _ _)).onH _ _ = _
  have hv : f ∘ (Subtype.val : A → X) = id := funext e
  erw [← germPullback_comp R _ f _ _ _ _ (by rw [hv]; exact fun _ _ => continuousAt_id),
    germPullback_congr R id (f ∘ Subtype.val) (mapsTo_id _) _ (fun _ _ => continuousAt_id) _ (fun x _ => (e x).symm), germPullback_id, Complex.Map.onH_id])

/-- Convenient model for the cochain projection in closed-pair additivity. -/
def projection : (absolute R X).Map (germComplex R A) :=
  germPullback R id (mapsTo_univ ..) (fun _ _ => continuousAt_id)

lemma projection_eq (n p) : (projection R A).component n (germ univ n p) = germ A n p := rfl

lemma projection_surjective (n) : Surjective ((projection R A).component n) := fun v =>
  let ⟨p, e⟩ := Classical.indefiniteDescription _ (germ_surjective A R n v); ⟨_, (projection_eq R A n p).trans e⟩

abbrev relative := Complex.SurjectiveMap.kernelComplex (projection R A)

end

end OAI.Topology.AlexanderSpanier

/-! ## Closed excision with Alexander–Spanier cohomology -/

namespace OAI.Topology.AlexanderSpanier

open Function Filter _root_.Topology Set TopologicalSpace
noncomputable section

variable (R : Type) {X Y W : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W]

variable (X)

def compactlySupported (n) : Submodule R ((absolute R X).M n) where
  carrier := {v | ∃ p K, IsCompact K ∧ (∀ x ∉ K, TupleCochain.NullAt p x) ∧ v=germ Set.univ n p}
  zero_mem' := ⟨0,∅, isCompact_empty, fun _ _ => ⟨univ, univ_mem, fun _ _ => rfl⟩, (map_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨p, L, hL, hp, rfl⟩ ⟨q, M, hM, hq, rfl⟩
    exact ⟨p+q, L∪M, hL.union hM, fun x hx => (hp x fun he => hx (Or.inl he)).add
        (hq x fun he => hx (Or.inr he)), (map_add _ p q).symm⟩
  smul_mem' := by
    rintro a _ ⟨p, L, hL, hp, rfl⟩; exact ⟨a • p, L, hL, fun x hx => (hp x hx).smul a, (map_smul _ _ _).symm⟩

def compactSupport : Complex R where
  M n := ModuleCat.of R ↥(compactlySupported R X n)
  d n := (((absolute R X).d n).comp (compactlySupported R X n).subtype).codRestrict (compactlySupported R X _) (by
    rintro ⟨-, p, K, hK, hp, rfl⟩; exact ⟨_, K, hK, fun x hx => (hp x hx).diff, germ_d ..⟩)
  d_comp_d n x := Subtype.ext ((absolute R X).d_comp_d n x.val)

variable {X}

lemma nullAt_of_pullback (f : X → Y) (hf : IsOpenMap f) (n) (p : TupleCochain R Y n) (x : X) :
    TupleCochain.NullAt (TupleCochain.pull f n p) x → p.NullAt (f x) := by
  rintro ⟨U, hU, h⟩; refine ⟨_, hf.image_mem_nhds hU, ?_⟩
  intro v hv; choose w hw he using hv
  change ∀ i, f (w i) = v i at he
  rw [← show f ∘ w = v from funext he]
  exact h w hw

variable [CompactSpace X] [T2Space X] {A : Set X} {f : W → X} (hf : IsOpenEmbedding f)
  (he : range f = Aᶜ)
include he
omit [T2Space X] in
lemma relative_pullback_mem_compactSupport (n) (v : (relative R A).M n) :
    (germPullback R f (mapsTo_univ f Set.univ) (fun _ _ => hf.continuous.continuousAt)).component n
      v.val ∈ compactlySupported R W n := by
  rcases v with ⟨v, h⟩
  obtain ⟨p, rfl⟩ := germ_surjective Set.univ R n v
  change (projection R A).component n _ = 0 at h; rw [projection_eq, germ_zero] at h
  let K : Set X := {x | p.NullAt x}ᶜ
  have hK : IsCompact K := (TupleCochain.NullAt.isOpen_nullAt p).isClosed_compl.isCompact
  have e := (show K ⊆ range f from he.symm ▸ (fun x hx => (show x ∉ A from fun u => hx (h x u))))
  rw [germPullback_germ]
  exact ⟨_, f ⁻¹' K, hf.isEmbedding.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset e]; exact hK), fun x (hx : ¬¬_) =>
    (not_not.mp hx : p.NullAt (f x)).pull _ hf.continuous.continuousAt, rfl⟩

def restrictComplement : (relative R A).Map (compactSupport R W) where
  component n := (((germPullback R f (mapsTo_univ f Set.univ) (fun _ _ => hf.continuous.continuousAt)).component n).comp
    (LinearMap.ker ((projection R A).component n)).subtype).codRestrict _ (relative_pullback_mem_compactSupport R hf he n)
  commutes n x := Subtype.ext ((germPullback R f (mapsTo_univ f Set.univ) (fun _ _ => hf.continuous.continuousAt)).commutes n x.val)

omit [T2Space X] in
lemma restrictComplement_injective (n) : Injective ((restrictComplement R hf he).component n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, hv⟩ hg
  obtain ⟨p, rfl⟩ := germ_surjective _ R n v
  apply Subtype.ext
  apply (germ_zero _).mpr
  intro x _; by_cases h : x ∈ A
  · exact (germ_zero A).mp hv _ h
  obtain ⟨x, rfl⟩ := he.symm ▸ (show x ∈ Aᶜ from h)
  apply nullAt_of_pullback R _ hf.isOpenMap _ p
  exact (germ_zero _).mp (congrArg Subtype.val hg) x (mem_univ _)

include hf in
private lemma exists_extension (n : ℕ) (p : TupleCochain R W (n+1)) (K : Set W) (hK : IsCompact K)
    (hp : ∀ x ∉ K, p.NullAt x) :
    ∃ q : TupleCochain R X (n+1), germ Set.univ n (TupleCochain.pull f _ q) = germ Set.univ n p ∧
      germ A n q = 0 := by
  classical
  rcases isEmpty_or_nonempty W with h|_
  · refine ⟨0, ?_, map_zero _⟩; congr 1; exact Subsingleton.elim ..
  have := hf.locallyCompactSpace
  obtain ⟨L, hL, r⟩ := exists_compact_superset hK
  let q : TupleCochain R X (n+1) := fun v => if v 0 ∈ f '' L then p (Function.invFun f ∘ v) else 0
  have Q (v : Fin (n+1) → W) : TupleCochain.pull f _ q v = if v 0 ∈ L then p v else 0 := by
    change q _ = _; dsimp only [q, comp_apply]
    rw [show Function.invFun f ∘ (f ∘ v) = v from funext (fun i => leftInverse_invFun hf.injective _)]; change (if f (v 0) ∈ f '' L then _ else _) = _; simp [hf.injective.mem_set_image]
  refine ⟨q, (germ_eq _).2 (fun x _ => ?_), (germ_zero _).2 fun x hx => ?_⟩
  · by_cases h : x ∈ K
    · refine ⟨L, mem_interior_iff_mem_nhds.mp (r h), fun v hv => ?_⟩
      exact sub_eq_zero.mpr ((Q v).trans (ite_eq_left (hv 0)))
    obtain ⟨U, hU, e⟩ := hp x h; exact ⟨_, hU, fun v hv => sub_eq_zero.mpr (by simp [Q, e v hv])⟩
  have h : x ∈ (f '' L)ᶜ := fun hg => (show x ∈ Aᶜ from he ▸ (image_subset_range _ _ hg)) hx
  exact ⟨(f '' L)ᶜ, (hL.image hf.continuous).isClosed.isOpen_compl.mem_nhds h,
      fun v hv => ite_eq_right (hv 0)⟩

lemma restrictComplement_surjective (n) :
    Surjective ((restrictComplement R hf he).component n) := by
  rintro ⟨v, p, L, hL, hp, rfl⟩
  obtain ⟨q, e, w⟩ := exists_extension R hf he n p L hL hp
  exact ⟨(show LinearMap.ker ((projection R A).component n) from ⟨germ Set.univ n q, w⟩),
      Subtype.ext e⟩

def excision (n) : (relative R A).H n ≃ₗ[R] (compactSupport R W).H n := LinearEquiv.ofBijective _
  ((restrictComplement R hf he).bijective_onH (fun i => ⟨restrictComplement_injective R hf he i,
          restrictComplement_surjective R hf he i⟩) n)

end

end OAI.Topology.AlexanderSpanier

/-! ## Euler characteristics by Alexander–Spanier cohomology -/

namespace OAI.Topology.AlexanderSpanier

open Function Filter _root_.Topology Set TopologicalSpace
noncomputable section

variable (X : Type) [TopologicalSpace X]

abbrev FiniteCohomology := (absolute ℚ X).FiniteCohomology

def χ := (absolute ℚ X).euler

/-- Euler characteristic n with bounds allowing it to be used in gluing. -/
abbrev HasEuler (n : ℤ) := FiniteCohomology X ∧ χ X = n

abbrev FiniteCohomologyWithCompactSupport := (compactSupport ℚ X).FiniteCohomology

def χc := (compactSupport ℚ X).euler

abbrev HasEulerWithCompactSupport (n : ℤ) := FiniteCohomologyWithCompactSupport X ∧ χc X = n

variable {R : Type} [Ring R] {X} {Y U : Type} [TopologicalSpace Y] [TopologicalSpace U]
  {A B : Set X} {n m k : ℤ}

def pullback (f : X → Y) (hf : Continuous f) : (absolute R Y).Map (absolute R X) :=
  germPullback _ f (mapsTo_univ ..) fun _ _ => hf.continuousAt

lemma pullback_comp (f : X → Y) (g : Y → U) (hf hg) (i v) :
    (pullback (R := R) f hf).onH i ((pullback g hg).onH i v) =
      (pullback (g ∘ f) (hg.comp hf)).onH i v := by
  rw [← Complex.Map.onH_comp]
  exact congrArg (fun l : _ →ₗ[R] _ => l v) (germPullback_comp R f g _ _ _ _ _ _).symm

lemma pullback_id (i) (v : (absolute R X).H i) : (pullback _ (@continuous_id X _)).onH i v = v :=
  (DFunLike.congr_fun (germPullback_id ..) v).trans (Complex.Map.onH_id ..)

lemma injective_of_retraction (f : X → Y) (r : Y → X) (hf : Continuous f) (hr : Continuous r)
    (e : LeftInverse r f) (i) :
    Injective ((pullback (R := R) r hr).onH i) := by
  apply LeftInverse.injective (g := (pullback (R := R) f hf).onH i); intro v
  rw [pullback_comp]
  have id_aux (w : X → X) (hw) (h : w=id) : (pullback (R:=R) w hw).onH i v = v := by subst w; exact pullback_id ..
  exact id_aux _ _ (funext e)

lemma finiteCohomology_retract (f : X → Y) (r : Y → X) (hf : Continuous f) (hr : Continuous r)
    (e : LeftInverse r f) (h : FiniteCohomology Y) :
    FiniteCohomology X :=
  h.of_injective _ (injective_of_retraction f r hf hr e)

def homeomorphEquiv (h : X ≃ₜ Y) (i) : (absolute R X).H i ≃ₗ[R] (absolute R Y).H i :=
  LinearEquiv.ofBijective ((pullback _ h.symm.continuous).onH i) (by
    refine ⟨injective_of_retraction h h.symm h.continuous h.symm.continuous h.left_inv i,
        fun v => ?_⟩
    refine ⟨(pullback _ h.continuous).onH _ v, ?_⟩; rw [pullback_comp]
    have id_aux (w : Y → Y) (hw) (e : w=id) : (pullback (R:=R) w hw).onH i v = v := by subst w; exact pullback_id ..
    exact id_aux _ _ (funext h.right_inv))

lemma hasEuler_homeomorph (e : X ≃ₜ Y) (h : HasEuler X n) : HasEuler Y n :=
  ⟨Complex.FiniteCohomology.of_equiv (fun i => (homeomorphEquiv e i).symm) h.1,
      (Complex.euler_equiv (homeomorphEquiv (R := ℚ) e)).symm.trans h.2⟩

lemma hasEuler_range {f : X → Y} (e : IsEmbedding f) (h : HasEuler X n) : HasEuler (range f) n :=
  hasEuler_homeomorph e.toHomeomorph h

lemma hasEuler_image {f : X → Y} (e : IsEmbedding f) (h : HasEuler A n) : HasEuler (f '' A) n :=
  hasEuler_homeomorph (e.homeomorphImage A) h

section Pair
variable [CompactSpace X] [MetrizableSpace X] {f : U → X} (e : IsOpenEmbedding f) (r : range f = Aᶜ)
    (ha : IsCompact A)

include e r ha
lemma hasEulerComplement (h : HasEuler A n) (j : HasEuler X m) :
    HasEulerWithCompactSupport U (m-n) := by
  have E := excision ℚ e r; have G := restrictionEquiv ℚ A ha
  have g := Complex.FiniteCohomology.of_equiv G h.1
  have t :=
    Complex.SurjectiveMap.finiteCohomology_kernel (projection ℚ A) (projection_surjective ℚ A) j.1 g
  have he := Complex.SurjectiveMap.euler_additive _ (projection_surjective ℚ A) t j.1 g
  rw [Complex.euler_equiv E, Complex.euler_equiv G] at he
  exact ⟨Complex.FiniteCohomology.of_equiv (fun i => (E i).symm) t, by rw [← h.2, ← j.2]; unfold χ; rw [he]; simp [χc]⟩

lemma hasEuler_of_complement (h : HasEuler A n) (j : HasEulerWithCompactSupport U m) :
    HasEuler X (m+n) := by
  let E := excision ℚ e r; let G := restrictionEquiv ℚ A ha
  have g := Complex.FiniteCohomology.of_equiv G h.1; have t := Complex.FiniteCohomology.of_equiv E j.1
  have s :=
    Complex.SurjectiveMap.finiteCohomology_domain (projection ℚ A) (projection_surjective ℚ A) t g
  refine ⟨s, (Complex.SurjectiveMap.euler_additive _ (projection_surjective ℚ A) t s g).trans ?_⟩
  exact congrArg₂ (·+·) ((Complex.euler_equiv E).trans j.2) ((Complex.euler_equiv G).trans h.2)

end Pair

section
-- Sets version. Provide embeddings *of the open difference into the union* (which may not be open
-- into ambient).
variable [T2Space X] (h : A ⊆ B)

def inclusionHomeomorph : A ≃ₜ ((↑) ⁻¹' A : Set B) :=
  (IsEmbedding.inclusion h).toHomeomorph.trans
    (Homeomorph.setCongr (by ext x; exact ⟨fun ⟨y, e⟩ => e ▸ y.prop, fun a => ⟨⟨x.val, a⟩, Subtype.ext rfl⟩⟩))

include h
omit [T2Space X] in
private lemma isCompact_preimage_subtype (hc : IsCompact A) : IsCompact ((↑) ⁻¹' A : Set B) :=
  IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset (by simpa)]; exact hc)

omit [T2Space X] in
omit [TopologicalSpace X] in
lemma inclusion_range  : range (inclusion h) = ((↑) ⁻¹' A : Set B) :=
  Set.ext fun x => ⟨fun ⟨y, e⟩ => e ▸ y.prop, fun a => ⟨⟨x.val, a⟩, Subtype.ext rfl⟩⟩

omit [T2Space X] h in
lemma open_diff (_h : A ⊆ B) (ha : IsClosed A) :
    IsOpenEmbedding (inclusion (sdiff_subset (s := B) (t := A))) ∧
    range (inclusion (sdiff_subset (s := B) (t := A))) = (((↑) ⁻¹' A : Set B)ᶜ) := by
  have e : _ = _ := (inclusion_range (sdiff_subset (s := B) (t := A))).trans (by ext x; exact and_iff_right x.prop)
  exact ⟨⟨IsEmbedding.inclusion _, e.symm ▸ (ha.preimage continuous_subtype_val).isOpen_compl⟩, e⟩

variable [MetrizableSpace B]

lemma hasEuler_sdiff (ha : IsCompact A) (hb : IsCompact B) (a : HasEuler A n) (b : HasEuler B m) :
    HasEulerWithCompactSupport (B \ A : Set X) (m-n) := by
  have := isCompact_iff_compactSpace.mp hb
  exact hasEulerComplement (open_diff h ha.isClosed).1 (open_diff h ha.isClosed).2
    (isCompact_preimage_subtype h ha) (hasEuler_homeomorph (inclusionHomeomorph h) a) b

lemma hasEuler_of_sdiff (ha : IsCompact A) (hb : IsCompact B) (a : HasEuler A n)
    (b : HasEulerWithCompactSupport (B \ A : Set X) m) :
    HasEuler B (m+n) := by
  have := isCompact_iff_compactSpace.mp hb
  exact hasEuler_of_complement (open_diff h ha.isClosed).1 (open_diff h ha.isClosed).2
    (isCompact_preimage_subtype h ha) (hasEuler_homeomorph (inclusionHomeomorph h) a) b

end

lemma hasEuler_union [MetrizableSpace X] (ha : IsCompact A) (hb : IsCompact B)
    (a : HasEuler A n) (b : HasEuler B m) (h : HasEuler (A∩B : Set X) k) : HasEuler (A∪B : Set X)
      (n+m-k) := by
  have t := hasEuler_sdiff inter_subset_right (hb.inter_left ha.isClosed) hb h b
  replace t : HasEulerWithCompactSupport ((A∪B) \ A : Set X) (m-k) :=
    (show B \ (A∩B) = (A∪B) \ A by grind) ▸ t
  convert hasEuler_of_sdiff (A := A) (B := A∪B) subset_union_left ha (ha.union hb) a t using 1; omega

end

end OAI.Topology.AlexanderSpanier

/-!
## Euler characteristics used on elementary pieces

Cells and chart rectangles, including at boundaries.
-/

namespace OAI.Topology.AlexanderSpanier

noncomputable section
open Set _root_.Topology Filter Function TopologicalSpace
open scoped unitInterval

variable {X Y R : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Set X} {n m : ℤ}

-- Homotopy lemma only for compact domains. Not asserting noncompact homotopy invariance here.
private def inducedMap (f : C(X, Y)) (n) : (absolute R Y).H n →ₗ[R] (absolute R X).H n :=
  (pullback _ f.continuous).onH n

lemma pullback_eq_of_homotopy [CompactSpace X] {f g : C(X, Y)} (h : f.Homotopy g) (n : ℕ) :
    (pullback (R := R) _ f.continuous).onH n = (pullback _ g.continuous).onH n := by
  apply LinearMap.ext; intro v
  obtain ⟨v, rfl⟩ := (absolute R Y).cls_surjective n v
  let Q (i : I) := (inducedMap (h.curry i) n) ((absolute R Y).cls n v)
  suffices hs : IsLocallyConstant Q by
    have e := hs.apply_eq_of_preconnectedSpace 0 1
    dsimp only [Q] at e; simpa [inducedMap, ContinuousMap.Homotopy.curry_zero, ContinuousMap.Homotopy.curry_one] using e
  obtain ⟨p, hp⟩ := germ_surjective univ R n v.val
  have z := (germ_Z univ).mp (hp.symm ▸ v.prop)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  have L (x : X) : ∃ U ∈ 𝓝 x, ∃ V : Set Y, TupleCochain.ZeroOn (TupleCochain.diff _ p) V ∧
      ∀ᶠ t in 𝓝 s, MapsTo (h.curry t) U V := by
    obtain ⟨V, hV, e⟩ := z (h (s, x)) (mem_univ _)
    obtain ⟨T, hT, U, hU, he⟩ :=
      mem_nhds_prod_iff.mp (h.continuous.continuousAt.preimage_mem_nhds hV)
    refine ⟨U, hU, V, e, ?_⟩
    filter_upwards [hT] with u hu using fun _ hx => he (mk_mem_prod hu hx)
  choose U hU V E H using L
  obtain ⟨W, -, hw⟩ :=
    isCompact_univ.elim_nhds_subcover (fun x => interior (U x)) (fun x _ => interior_mem_nhds.mpr
        (hU x))
  filter_upwards [W.eventually_all.mpr (fun x _ => H x)] with t ht
  dsimp only [Q, inducedMap]; rw [Complex.Map.onH_cls, Complex.Map.onH_cls]
  apply (absolute R X).cls_eq.mpr
  apply prism _ (h.curry s) (h.curry t) (mapsTo_univ _ univ) (mapsTo_univ _ univ)
    (fun _ _ => (h.curry s).continuous.continuousAt)
    (fun _ _ => (h.curry t).continuous.continuousAt) _ v p hp.symm
  apply (germ_zero _).mpr
  intro x _
  obtain ⟨i, h, hx⟩ := mem_iUnion₂.mp (hw (mem_univ x))
  exact ⟨_, mem_interior_iff_mem_nhds.mp hx, (E i).prism ((H i).self_of_nhds) (ht _ h)⟩

private lemma germ_unit_eq_zero (R : Type) [Ring R] (n : ℕ) (p : TupleCochain R Unit (n+1)) :
    germ univ n p = 0 ↔ p = 0 := by
  rw [germ_zero]; refine ⟨fun he => ?_, fun he x _ => he ▸ ⟨univ, univ_mem, fun v _ => rfl⟩⟩
  obtain ⟨U, hU, h⟩ := he () (mem_univ _); exact funext fun v => h v (fun i => mem_of_mem_nhds hU)

private theorem hasEuler_unit : HasEuler Unit 1 := by
  let A := absolute ℚ Unit
  have h (n : ℕ) : Subsingleton (A.H (n+1)) := by
    have e (v : A.H (n+1)) : v = 0 := by
      obtain ⟨x, rfl⟩ := A.cls_surjective _ v
      obtain ⟨p, hp⟩ := germ_surjective univ ℚ _ x.val
      apply A.cls_eq_zero.mpr
      have hz := hp.symm ▸ x.prop
      change (germComplex ℚ _).d _ (germ univ _ p) = 0 at hz
      rw [germ_d, germ_unit_eq_zero] at hz
      have H := TupleCochain.diff_cons _ () p
      rw [hz, TupleCochain.first_zero, eq_comm, sub_eq_zero] at H
      rw [← hp]; exact ⟨_, (germ_d _ n _).trans (congrArg (germ univ _ ) H.symm)⟩
    exact ⟨fun u v => (e u).trans (e v).symm⟩
  let f (u : ℚ) : TupleCochain ℚ Unit 1 := fun _ => u
  have close (v : ℚ) : germ univ 0 (f v) ∈ A.Z 0 := by
    apply (germ_Z _).2; exact fun _ _ => ⟨univ, univ_mem, fun z _ => sub_self v⟩
  let e : ℚ →ₗ[ℚ] A.Z 0 := {
    toFun u := ⟨_, close u⟩
    map_add' u v := Subtype.ext (map_add (germ univ 0) (f u) (f v))
    map_smul' r u := Subtype.ext (map_smul (germ univ 0) r (f u)) }
  let l : ℚ →ₗ[ℚ] A.H 0 := (A.cls 0).comp e
  have w (v : ℚ) : l v = _ := (show l v = A.cls 0 (e v) from rfl)
  have e' : Bijective l := by
    constructor
    · intro u v hu; rw [w, w, A.cls_eq, A.mem_B_zero] at hu; change germ univ 0 (f u)-germ univ 0 (f v) = 0 at hu
      rw [← map_sub, germ_unit_eq_zero, sub_eq_zero] at hu; exact congrFun hu default
    rintro v; obtain ⟨x, rfl⟩ := A.cls_surjective _ v; obtain ⟨p, hp⟩ := germ_surjective univ ℚ _ x.val
    refine ⟨p default, ?_⟩; rw [w]; apply congrArg _; apply Subtype.ext
    rw [← hp]; exact congrArg _ (funext (fun _ => congrArg p (Subsingleton.elim ..)) : f (p default) = p)
  have g (i) (hi : i≥1) : Subsingleton (A.H i) := by cases i; omega; exact h _
  refine ⟨⟨fun i => ?_, 1, g⟩, (A.euler_eq 1 g).trans ?_⟩
  · cases i with
    | zero => exact Module.Finite.of_surjective l e'.2
    | succ n => have := h n; infer_instance
  have he := (LinearEquiv.ofBijective l e').finrank_eq
  simp only [Module.finrank_self] at he
  simp [Complex.partialSum, ← he]

lemma hasEuler_contractible [CompactSpace X] [ContractibleSpace X] : HasEuler X 1 := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let f (_ : Unit) := x
  let r (_ : X) : Unit := ()
  have hc (n) : Bijective ((pullback (R := ℚ) r continuous_const).onH n) := by
    refine ⟨injective_of_retraction f _ continuous_const _ (fun u => rfl) _, fun v => ?_⟩
    refine ⟨(pullback (R := ℚ) f continuous_const).onH n v, ?_⟩; rw [pullback_comp]
    exact (DFunLike.congr_fun (pullback_eq_of_homotopy (R := ℚ) h n) v).symm.trans (pullback_id ..)
  let E := fun n => (LinearEquiv.ofBijective _ (hc n)).symm
  exact ⟨Complex.FiniteCohomology.of_equiv E hasEuler_unit.1,
      (Complex.euler_equiv E).trans hasEuler_unit.2⟩

lemma hasEuler_empty [IsEmpty X] : HasEuler X 0 := by
  have h (i : ℕ) : Subsingleton ((absolute ℚ X).H i) := by
    have := subsingleton_germ_empty ℚ (Set.univ : Set X) (n := i) (by simp; infer_instance)
    exact ((absolute ℚ X).cls_surjective i).subsingleton
  exact ⟨⟨fun i => inferInstance, 0, fun i _ => h i⟩,
      ((absolute ℚ X).euler_eq 0 (fun i _ => h i)).trans (by simp [Complex.partialSum])⟩

lemma hasEuler_singleton (x : X) : HasEuler ({x} : Set X) 1 := hasEuler_contractible

lemma hasEuler_disjoint_union [MetrizableSpace X] (ha : IsCompact A) (hb : IsCompact B)
    (a : HasEuler A n) (b : HasEuler B m) (h : Disjoint A B) : HasEuler (A∪B : Set X) (n+m) := by
  have he : HasEuler (A∩B : Set X) 0 := by rw [Set.disjoint_iff_inter_eq_empty.mp h]; exact hasEuler_empty
  simpa using hasEuler_union ha hb a b he

lemma hasEuler_convex {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : Set E} (h : IsCompact K) (hc : Convex ℝ K) (e : K.Nonempty) : HasEuler K 1 := by
  have := hc.contractibleSpace e; have := isCompact_iff_compactSpace.mp h; exact hasEuler_contractible

end

end OAI.Topology.AlexanderSpanier

namespace OAI.Topology.AlexanderSpanier

noncomputable section
open Function Set _root_.Topology TopologicalSpace Filter

variable {X W E F : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace F]
  (k : Type) [Ring k]

abbrev Cohomology (X : Type) [TopologicalSpace X] := (absolute k X).H

def map (f : C(W, X)) (i : ℕ) : Cohomology k X i →ₗ[k] Cohomology k W i :=
  (pullback _ f.continuous).onH i

lemma map_comp (f : C(W, X)) (g : C(X, E)) (i v) : map k (g.comp f) i v = map k f i (map k g i v) :=
  (pullback_comp f g f.continuous g.continuous i v).symm

@[simp] lemma map_id (i : ℕ) : map k (ContinuousMap.id X) i = LinearMap.id :=
  LinearMap.ext (pullback_id i)

end

end OAI.Topology.AlexanderSpanier

/-! ## Zero degree constants and homotopies for the lift calculation -/

namespace OAI.Topology.AlexanderSpanier

noncomputable section
open Set _root_.Topology TopologicalSpace Filter Function

variable (k : Type) [Ring k] {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U]

section

lemma map_eq_of_homotopic [CompactSpace X] (f g : C(X, Y)) (e : f.Homotopic g) (i) :
    map k f i = map k g i := by
  obtain ⟨e⟩ := e; exact pullback_eq_of_homotopy e _

variable [CompactSpace X] [CompactSpace Y]

omit [CompactSpace Y] in
lemma surjective_of_homotopyLeftInverse (f : C(X, Y)) (g : C(Y, X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (i) :
    Surjective (map k f i) := by
  intro x; refine ⟨map k g i x, ?_⟩; rw [← map_comp, map_eq_of_homotopic k _ _ h, map_id, LinearMap.id_apply]

lemma bijective_of_homotopyInverse (f : C(X, Y)) (g : C(Y, X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X))
    (e : (f.comp g).Homotopic (ContinuousMap.id Y)) (i) : Bijective (map k f i) := by
  refine ⟨LeftInverse.injective (g := map k g i) ?_, surjective_of_homotopyLeftInverse k f g h i⟩; intro x; rw [← map_comp, map_eq_of_homotopic k _ _ e, map_id, LinearMap.id_apply]

end

-- Coordinates for projecting a product with contractible factor.
open ContinuousMap
variable (X) [CompactSpace X] [CompactSpace Y] [ContractibleSpace Y]

omit [CompactSpace Y] in
private lemma const_homotopic_id (y : Y) :
    (ContinuousMap.const Y y).Homotopic (ContinuousMap.id Y) := by
  obtain ⟨z, ⟨h⟩⟩ := id_nullhomotopic Y
  let p := PathConnectedSpace.somePath y z
  let f : (ContinuousMap.const Y y).Homotopy (ContinuousMap.const Y z) := {
    toFun t := p t.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left _ := p.source
    map_one_left _ := p.target }
  exact ⟨f.trans h.symm⟩

theorem bijective_section (y : Y) (i) :
    Bijective (map k (f := ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))) i) :=
  bijective_of_homotopyInverse k _ ContinuousMap.fst (by exact ⟨Homotopy.refl _⟩) (by
    exact Homotopic.prodMap (.refl (ContinuousMap.id X)) (const_homotopic_id y)) i

lemma bijective_fst (i) : Bijective (map k (ContinuousMap.fst : C(X×Y, X)) i) := by
  inhabit Y; exact bijective_of_homotopyInverse k ContinuousMap.fst ((ContinuousMap.id X).prodMk (ContinuousMap.const X (default : Y)))
    (Homotopic.prodMap (.refl (ContinuousMap.id X)) (const_homotopic_id (default : Y))) ⟨Homotopy.refl _⟩ i

lemma bijective_snd (i) : Bijective (map k (ContinuousMap.snd : C(Y×X, X)) i) := by
  inhabit Y; exact bijective_of_homotopyInverse k ContinuousMap.snd ((ContinuousMap.const X (default : Y)).prodMk (ContinuousMap.id X))
    (Homotopic.prodMap (const_homotopic_id (default : Y)) (.refl (ContinuousMap.id X))) ⟨Homotopy.refl _⟩ i
-- Product with noncontractible but connected gives common retractions on pieces.

end

end OAI.Topology.AlexanderSpanier
