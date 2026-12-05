module

public import Mathlib.Topology.GDelta.MetrizableSpace
public import OAI.Yamabe.Continuation.MayerVietoris
public import OAI.Yamabe.Continuation.PolynomialClasses
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-!
# Sphere product formula

By Mayer–Vietoris and recursive two-open covers we decompose
`H (Sⁿ × F) = H F ⊕ s H F`, `s` of degree n.
The induction works best with:
- thick spheres B, so that the overlap itself qualifies at lower n;
- spaces presented as products X ≃ B × F with a specified projection p.
-/

namespace Yamabe.Continuation.RationalCohomology.LoopCohomology

open Set

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {n : ℕ}

/-- Thickening of a sphere by taking the product with a contractible space. This is closed under
taking intersections in a suitable two-set open cover. -/
public def SphereThickening (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : ContractibleSpace D),
    Nonempty (X ≃ₜ sphereEucl n × D)

/-- Restrict a product decomposition on the first factor. -/
@[expose] public def sliceLeft (e : X ≃ₜ B × F) (u : Set B) :
    ((Prod.fst ∘ e) ⁻¹' u) ≃ₜ u × F where
  toFun x := (⟨(e x).1, x.2⟩, (e x).2)
  invFun p := ⟨e.symm (p.1, p.2), by simp⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private abbrev Rn (k : ℕ) := EuclideanSpace ℝ (Fin k)

private theorem sphere_nonempty : Nonempty (sphereEucl n) :=
  ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩⟩

public theorem SphereThickening.of_homeo (e : Nonempty (X ≃ₜ sphereEucl n)) : SphereThickening n X :=
  ⟨Unit, inferInstance, inferInstance, ⟨e.some.trans (Homeomorph.prodUnique _ _).symm⟩⟩

public theorem SphereThickening.nonempty (h : SphereThickening n X) : Nonempty X := by
  obtain ⟨D, _, _, ⟨e⟩⟩ := h
  exact ⟨e.symm (sphere_nonempty.some, Classical.ofNonempty)⟩

private theorem chart (a : sphereEucl n) :
    Nonempty (({a}ᶜ : Set (sphereEucl n)) ≃ₜ Rn n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩
  have h := (stereographic' n a).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at h
  exact ⟨h.trans (Homeomorph.Set.univ _)⟩

private abbrev puncturedSpace (n : ℕ) := ({0}ᶜ : Set (Rn n))

private def cut {u : Set X} (e : u ≃ₜ B) (b : B) :
    ↥(u ∩ {(e.symm b).val}ᶜ) ≃ₜ ({b}ᶜ : Set B) where
  toFun x := ⟨e ⟨x, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val (e.eq_symm_apply.mpr h))⟩
  invFun y := ⟨(e.symm y).val, (e.symm y).2, fun h => y.2 (e.symm.injective (Subtype.ext h))⟩
  left_inv _ := Subtype.ext (congrArg (Subtype.val : u → X) (e.symm_apply_apply _))
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem cover_sphereThickening (h : SphereThickening n X) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ u ∪ v = univ ∧
      ContractibleSpace u ∧ ContractibleSpace v ∧
      ∃ (D : Type) (_ : TopologicalSpace D) (_ : ContractibleSpace D),
        Nonempty (↥(u ∩ v) ≃ₜ (puncturedSpace n) × D) := by
  obtain ⟨D, _, _, ⟨e⟩⟩ := h
  let a : sphereEucl n := sphere_nonempty.some
  obtain ⟨ea⟩ := chart a
  let b := (ea.symm 0).val
  let p := Prod.fst ∘ e
  have hp : Continuous p := by unfold p; fun_prop
  have hc (x : sphereEucl n) : ContractibleSpace (p ⁻¹' {x}ᶜ) := by
    have := (chart x).some.contractibleSpace_iff.mpr inferInstance
    exact (sliceLeft e _).contractibleSpace_iff.mpr inferInstance
  refine ⟨p ⁻¹' {a}ᶜ, p ⁻¹' {b}ᶜ, isClosed_singleton.isOpen_compl.preimage hp,
    isClosed_singleton.isOpen_compl.preimage hp, ?_, hc a, hc b, D, inferInstance,
    inferInstance, ⟨(sliceLeft e ({a}ᶜ ∩ {b}ᶜ)).trans
      ((cut ea 0).prodCongr (.refl D))⟩⟩
  have hba : b ≠ a := (ea.symm 0).2
  exact eq_univ_of_forall fun x => or_iff_not_imp_right.mpr fun h =>
    ((not_not.mp h : p x = b).symm ▸ hba : p x ≠ a)

public theorem SphereThickening.cover_zero (h : SphereThickening 0 X) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ u ∪ v = univ ∧
      ContractibleSpace u ∧ ContractibleSpace v ∧ IsEmpty ↥(u ∩ v) := by
  obtain ⟨u, v, hu, hv, huv, cu, cv, D, _, _, ⟨e⟩⟩ := cover_sphereThickening h
  exact ⟨u, v, hu, hv, huv, cu, cv, ⟨fun x => (e x).1.2 (Subsingleton.elim _ _)⟩⟩

public theorem SphereThickening.cover_succ (h : SphereThickening (n+1) X) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ u ∪ v = univ ∧
      ContractibleSpace u ∧ ContractibleSpace v ∧ SphereThickening n ↥(u ∩ v) := by
  obtain ⟨u, v, hu, hv, huv, cu, cv, D, _, _, ⟨e⟩⟩ := cover_sphereThickening h
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi _).contractibleSpace ⟨1, mem_Ioi.mpr zero_lt_one⟩
  exact ⟨u, v, hu, hv, huv, cu, cv, (Ioi (0 : ℝ)) × D, inferInstance, inferInstance,
    ⟨(e.trans ((homeomorphUnitSphereProd _).prodCongr (.refl D))).trans (.prodAssoc ..)⟩⟩

/-- Product projection with contractible factor. -/
@[expose] public def Cylinder (p : C(X, F)) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ContractibleSpace B) (e : X ≃ₜ B × F),
    ∀ x, (e x).2 = p x

/-- Cover as arising from a bundle over the (thick) 3-sphere with fiber `F`. -/
@[expose] public def Clutched (X F : Type) [TopologicalSpace X] [TopologicalSpace F] : Prop :=
  ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ u ∪ v = univ ∧
    ∃ (p : C(u, F)) (q : C(v, F)), Cylinder p ∧ Cylinder q ∧
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : SphereThickening 2 W)
      (e : ↥(u ∩ v) ≃ₜ W × F),
      (∀ x, (e x).2 = p ⟨x, x.2.1⟩) ∧
      ∃ b : W, ∀ x, (e x).1 = b → (e x).2 = q ⟨x, x.2.2⟩

open TopologicalSpace Yamabe.Cohomology.AlexanderSpanier

/-- The product formula as a freeness statement over H(F). -/
public structure SphereBasis (n : ℕ) (p : C(X, F)) (s : H X) : Prop where
  deg : (cochainComplex X).ClassHasDegree n s
  span (x : H X) : ∃ a b, H.pull p a + s * H.pull p b = x
  ker {a b} : H.pull p a + s * H.pull p b = 0 → a = 0 ∧ b = 0

variable {p : C(X, F)} {u v : Set X} {s : H X}

private theorem SphereBasis.inj (h : SphereBasis n p s) : Function.Injective (H.pull p) := by
  intro a b hab
  exact sub_eq_zero.mp (h.ker (a := a-b) (b := 0) (by simp [hab])).1

public theorem SphereBasis.span_on (h : SphereBasis n p s) {k : ℤ} {x : H X}
    (hx : (cochainComplex X).ClassHasDegree k x) :
    ∃ a b, (cochainComplex F).ClassHasDegree k a ∧ (cochainComplex F).ClassHasDegree (k-n) b ∧ H.pull p a + s * H.pull p b = x := by
  obtain ⟨a, b, rfl⟩ := h.span x
  have m := H.π_π_mul n (k-n) s (H.pull p b)
  rw [add_sub_cancel, h.deg.eq] at m
  refine ⟨_, _, (cochainComplex F).classHasDegree_π k a, (cochainComplex F).classHasDegree_π (k-n) b, Eq.trans ?_ hx.eq⟩
  rw [map_add, m, H.π_pull, H.π_pull]

private theorem trivial_empty [IsEmpty X] : Subsingleton (H X) := by
  constructor
  intro x y
  rw [← (cochainComplex X).clr x, ← (cochainComplex X).clr y]
  exact congrArg _ (GermEq.ext fun z => isEmptyElim z)

private theorem frame_zero [NormalSpace X] (c : Cover u v)
    (hu : Function.Bijective (H.pull (p.comp (incl u))))
    (hv : Function.Bijective (H.pull (p.comp (incl v))))
    (hw : IsEmpty ↥(u ∩ v)) :
    ∃ s, SphereBasis 0 p s := by
  have : Subsingleton (H ↥(u ∩ v)) := trivial_empty
  obtain ⟨t, htu, htv⟩ := c.lift (l := 0) (r := 1) (Subsingleton.elim ..)
  let s := (cochainComplex X).π 0 t
  have hsu : H.pull (incl u) s = 0 := by rw [← H.π_pull, htu, map_zero]
  have hsv : H.pull (incl v) s = 1 := by rw [← H.π_pull, htv, H.on_one.eq]
  refine ⟨s, (cochainComplex X).classHasDegree_π 0 t, fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hu.2 (H.pull (incl u) x)
    obtain ⟨b, hb⟩ := hv.2 (H.pull (incl v) x)
    rw [H.pull_comp] at ha hb
    refine ⟨a, b - a, sub_eq_zero.mp ?_⟩
    suffices h : ∃ z, c.δ z = H.pull p a + s * H.pull p (b - a) - x by
      obtain ⟨z, hz⟩ := h
      rw [← hz, Subsingleton.elim z 0, map_zero]
    rw [← c.atX]
    constructor
    · rw [map_sub, map_add, map_mul, hsu, zero_mul, add_zero, ha, sub_self]
    · rw [map_sub, map_add, map_mul, hsv, one_mul, map_sub, map_sub, add_sub_cancel, hb, sub_self]
  · intro a b h
    have eu := congrArg (H.pull (incl u)) h
    rw [map_add, map_mul, hsu, zero_mul, add_zero, ← H.pull_comp, map_zero] at eu
    have : a = 0 := hu.1 (eu.trans (map_zero _).symm)
    subst a
    rw [map_zero, zero_add] at h
    have ev := congrArg (H.pull (incl v)) h
    rw [map_mul, hsv, one_mul, ← H.pull_comp, map_zero] at ev
    exact ⟨rfl, hv.1 (ev.trans (map_zero _).symm)⟩

private theorem frame_succ [NormalSpace X] (c : Cover u v)
    (hu : Function.Bijective (H.pull (p.comp (incl u))))
    (hv : Function.Bijective (H.pull (p.comp (incl v))))
    {t : H ↥(u ∩ v)} (hw : SphereBasis n (p.comp (incl (u ∩ v))) t) :
    SphereBasis (n+1) p (c.δ t) := by
  let W := H.pull (p.comp (incl (u ∩ v)))
  have wl (x) : H.pull (L u v) (H.pull (p.comp (incl u)) x) = W x := (H.pull_comp ..).symm
  have wr (x) : H.pull (R u v) (H.pull (p.comp (incl v)) x) = W x := (H.pull_comp ..).symm
  have d0 (x) : c.δ (W x) = 0 :=
    (c.atInter _).mpr ⟨H.pull (p.comp (incl u)) x, 0, by rw [map_zero, sub_zero, wl]⟩
  have dt (x) : c.δ (t * W x) = c.δ t * H.pull p x := by
    unfold W
    rw [H.pull_comp, c.projection]
  refine ⟨by simpa using c.on_δ hw.deg, fun x => ?_, ?_⟩
  · -- Restrictions agree; subtract common constant then lift.
    obtain ⟨a, ha⟩ := hu.2 (H.pull (incl u) x)
    obtain ⟨b, hb⟩ := hv.2 (H.pull (incl v) x)
    have : a = b := hw.inj (show W a = W b by rw [← wl, ← wr b, ha, hb, pull_L, pull_R])
    subst b
    obtain ⟨z, hz⟩ := (c.atX (x - H.pull p a)).mp
      ⟨by rw [map_sub, ← H.pull_comp, ha, sub_self], by rw [map_sub, ← H.pull_comp, hb, sub_self]⟩
    obtain ⟨d, y, rfl⟩ := hw.span z
    change c.δ (W d + t * W y) = _ at hz
    rw [map_add, d0, zero_add, dt] at hz
    exact ⟨a, y, by rw [hz, add_sub_cancel]⟩
  · intro a b h
    have eu := congrArg (H.pull (incl u)) h
    rw [map_add, map_mul, (c.restrict_δ t).1, zero_mul, add_zero, ← H.pull_comp, map_zero] at eu
    have : a = 0 := hu.1 (eu.trans (map_zero _).symm)
    subst a
    rw [map_zero, zero_add, ← dt] at h
    obtain ⟨l, r, hlr⟩ := (c.atInter _).mp h
    obtain ⟨m, rfl⟩ := hu.2 l
    obtain ⟨k, rfl⟩ := hv.2 r
    rw [wl, wr] at hlr
    have ek : W (k-m) + t * W b = 0 := by rw [← hlr, ← map_sub, ← map_add]; simp
    exact ⟨rfl, (hw.ker ek).2⟩

/-- Homotopy invariance input. -/
@[expose] public def HomotopyInvariant : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)},
    f.Homotopic g → ∀ a, H.pull f a = H.pull g a

public theorem Cylinder.iso (hi : HomotopyInvariant) (hp : Cylinder p) :
    Function.Bijective (H.pull p) := by
  obtain ⟨B, _, _, e, he⟩ := hp
  obtain ⟨b, ⟨k⟩⟩ := id_nullhomotopic B
  let i : C(F, X) := ⟨fun y => e.symm (b, y), by fun_prop⟩
  have hpi : p.comp i = .id F := ContinuousMap.ext fun y => by simp [i, ← he]
  have hip : (ContinuousMap.id X).Homotopic (i.comp p) := by
    refine ⟨⟨⟨fun z => e.symm (k (z.1, (e z.2).1), (e z.2).2), by fun_prop⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · simp
    · simp [i, ← he]
  have hleft : Function.LeftInverse (H.pull i) (H.pull p) := fun x => by
    rw [← H.pull_comp, hpi, H.pull_id]
  refine ⟨hleft.injective, fun a => ⟨H.pull i a, ?_⟩⟩
  rw [← H.pull_comp, ← hi hip, H.pull_id]

private def base (e : X ≃ₜ B × F) := Prod.fst ∘ e

private theorem baseCover (e : X ≃ₜ B × F) {r t : Set B}
    (hr : IsOpen r) (ht : IsOpen t) (hrt : r ∪ t = univ) :
    Cover (base e ⁻¹' r) (base e ⁻¹' t) := by
  have h : Continuous (base e) := e.continuous.fst
  exact ⟨hr.preimage h, ht.preimage h, by rw [← preimage_union, hrt, preimage_univ]⟩

private theorem isoSlice (hi : HomotopyInvariant) (e : X ≃ₜ B × F) (he : ∀ x, (e x).2 = p x)
    (r : Set B) [ContractibleSpace r] :
    Function.Bijective (H.pull (p.comp (incl (base e ⁻¹' r)))) :=
  Cylinder.iso hi ⟨_, _, inferInstance, sliceLeft e r, fun x => he x⟩

private theorem factors (i : C(F, X)) (hs : H.pull (incl u) s = 0)
    (hi : ∀ x, i x ∈ u) : H.pull i s = 0 := by
  let j : C(F, u) := ⟨fun x => ⟨i x, hi x⟩, i.continuous.subtype_mk _⟩
  change H.pull ((incl u).comp j) s = 0
  rw [H.pull_comp, hs, map_zero]

public theorem thickFrame (hi : HomotopyInvariant) [MetrizableSpace X] (hb : SphereThickening n B)
    (e : X ≃ₜ B × F) (he : ∀ x, (e x).2 = p x) :
    ∃ s, SphereBasis n p s ∧ (0 < n → s*s = 0 ∧
      ∀ (b : B) (i : C(F, X)), (∀ x, (e (i x)).1 = b) → H.pull i s = 0) := by
  induction n generalizing B X with
  | zero =>
    obtain ⟨u, v, hu, hv, huv, cu, cv, hem⟩ := hb.cover_zero
    have he' : IsEmpty ↥(base e ⁻¹' u ∩ base e ⁻¹' v) :=
      ⟨fun x => hem.false ⟨base e x, x.2⟩⟩
    obtain ⟨s, hs⟩ := frame_zero (baseCover e hu hv huv)
      (isoSlice hi e he u) (isoSlice hi e he v) he'
    exact ⟨s, hs, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, huv, cu, cv, hw⟩ := hb.cover_succ
    let U := base e ⁻¹' u
    let V := base e ⁻¹' v
    have c : Cover U V := baseCover e hu hv huv
    obtain ⟨t, ht, -⟩ := ih (p := p.comp (incl (U ∩ V))) hw (sliceLeft e (u ∩ v))
      (fun x => he x)
    refine ⟨c.δ t, frame_succ c (isoSlice hi e he u) (isoSlice hi e he v) ht, fun _ => ?_⟩
    obtain ⟨h₁, h₂⟩ := c.restrict_δ t
    constructor
    · rw [← c.projection, ← pull_L, h₁, map_zero, mul_zero, map_zero]
    · intro b i hi'
      rcases show b ∈ u ∨ b ∈ v from huv.ge (mem_univ _) with h | h
      · exact factors i h₁ fun x => show (e (i x)).1 ∈ u by rwa [hi']
      · exact factors i h₂ fun x => show (e (i x)).1 ∈ v by rwa [hi']

public theorem contractibleZ (hi : HomotopyInvariant) [ContractibleSpace X] {k : ℤ} (hk : k ≠ 0) :
    (cochainComplex X).Vanishes k := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  intro a ha
  have h₀ : (cochainComplex X).ClassHasDegree 0 a := by
    rw [← H.pull_id a, hi hx, H.pull_const]
    exact H.on_one.smul _
  calc
    a = (cochainComplex X).π k ((cochainComplex X).π 0 a) := by rw [h₀.eq, ha.eq]
    _ = 0 := by rw [(cochainComplex X).ππ, ite_eq_right hk]

public theorem sphere (hi : HomotopyInvariant) (hn : 0 < n) (h : Nonempty (X ≃ₜ sphereEucl n)) :
    ∃ x : H X, (cochainComplex X).ClassHasDegree n x ∧ x ≠ 0 ∧
      (∀ y : H X, (cochainComplex X).ClassHasDegree n y → ∃ c : ℚ, c • x = y) ∧
      (∀ k : ℤ, k ≠ n → k ≠ 0 → ∀ y : H X, (cochainComplex X).ClassHasDegree k y → y = 0) := by
  have := h.some.isEmbedding.metrizableSpace
  let p : C(X, Unit) := .const _ ()
  obtain ⟨s, hs, -⟩ := thickFrame (p := p) hi (.of_homeo h)
    (Homeomorph.prodUnique X Unit).symm fun _ => Subsingleton.elim ..
  refine ⟨s, hs.deg, ?_, fun y hy => ?_, fun k hkn hk y hy => ?_⟩
  · intro he
    have h1 : (1 : H Unit) = 0 := (hs.ker (a := 0) (b := 1) (by simp [he])).2
    exact one_ne_zero (H.smul_one_injective (X := Unit) (by simpa))
  · obtain ⟨a, b, ha, _, rfl⟩ := hs.span_on hy
    refine ⟨H.point b (), ?_⟩
    conv_rhs =>
      rw [contractibleZ hi (by omega) a ha, H.eq_smul_point_of_subsingleton () b]
    simp
  · obtain ⟨a, b, ha, hb, rfl⟩ := hs.span_on hy
    rw [contractibleZ hi hk a ha, contractibleZ hi (sub_ne_zero.mpr hkn) b hb]
    simp

end Yamabe.Continuation.RationalCohomology.LoopCohomology

end OAI
