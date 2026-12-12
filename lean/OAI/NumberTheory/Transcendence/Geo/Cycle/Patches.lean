module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Probe
import OAI.NumberTheory.Transcendence.Geo.PD.LocalProbe
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Constructing test patches

* Smooth reduced support is preserved under open restriction.
* Around any maximal point of support we can find a test patch (smooth
  ambient, char zero).
* Any test patch can be refined at its generic point to one with a
  probe map.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {X U : SchFT k} {a : ℕ} {Z : Closeds X.X}

open Scheme.IdealSheafData

lemma range_redImm (X : SchFT k) (Z : Closeds X.X) :
    Set.range (X.redImm Z).hom = Z := by
  rw [redImm, closedImm_hom, range_subschemeι, coe_support_vanishingIdeal]

lemma truePair_redImm (X : SchFT k) (Z : Closeds X.X) :
    TruePair (X.redImm Z) (X.complImm Z) := truePair_closedImm ..

lemma Hom.red_sq (f : U ⟶ X) [IsOpenImmersion f.hom]
    {W} (he : f.preclosed Z = W) :
    ∃ g, IsPullback (U.redImm W) g f (X.redImm Z) := by
  have h := isPullback_of_hom (f.isPullback_closedSub (vanishingIdeal Z)).flip
  change ∃ g, IsPullback (U.closedImm (vanishingIdeal W)) g f (X.redImm Z)
  rw [← he, preclosed, ← comap_vanishingIdeal_of_open]
  exact ⟨_,h⟩

lemma RedThom.preclosed (h : X.RedThom Z a) (f : U ⟶ X) [IsOpenImmersion f.hom] :
    U.RedThom (f.preclosed Z) a := by
  obtain ⟨g,hg⟩ := f.red_sq (Z := Z) rfl
  exact h.pull_of_smooth (truePair_redImm ..) hg

lemma redThom_iff [Smooth X.π] [Smooth (X.redSub Z).π] {x : X.X}
    (hx : IsGenericPoint x Z) :
    X.RedThom Z a ↔ Order.coheight x = a := by
  let i := X.redImm Z
  obtain ⟨y,rfl⟩ := show x ∈ Set.range i.hom by rw [range_redImm]; exact hx.mem
  have hle (z) : z ≤ y := by
    rw [← i.hom.le_iff_of_isPreimmersion]
    exact hx.specializes (by rw [← range_redImm]; exact ⟨z, rfl⟩)
  have d := (X.redSub Z).π.rdim_eq y
  rw [Order.coheight_eq_zero.mpr (show IsMax y from fun z _ => hle z), add_zero] at d
  have d' := X.π.rdim_eq (i.hom y)
  rw [i.hom.height_of_isClosedImmersion, ← d] at d'
  constructor
  · intro h
    rw [h.codim y, Nat.cast_add] at d'
    exact (WithTop.add_left_inj (ENat.natCast_ne_top _)).mp d'.symm
  · intro h
    rw [h, ← Nat.cast_add] at d'
    refine ⟨truePair_redImm .., inferInstance, inferInstance, fun z => ?_⟩
    have hle' : i.hom z ≤ i.hom y := i.hom.le_iff_of_isPreimmersion.mpr (hle z)
    rw [← (X.π.smoothAt _).rdim_of_le hle',
      ← ((X.redSub Z).π.smoothAt _).rdim_of_le (hle z)]
    exact_mod_cast d'

lemma CodimGE.preclosed (hz : X.CodimGE a Z) (f : U ⟶ X) [IsOpenImmersion f.hom] :
    U.CodimGE a (f.preclosed Z) := by
  intro x hx
  rw [← coheight_eq_of_isOpenImmersion f.hom]
  exact hz _ hx

lemma Hom.generic_preclosed (f : U ⟶ X) [IsOpenImmersion f.hom] {x : U.X}
    (h : IsGenericPoint (f.hom x) Z) : IsGenericPoint x (f.preclosed Z) := by
  refine Set.Subset.antisymm (closure_minimal ?_ (f.preclosed Z).isClosed) ?_
  · exact Set.singleton_subset_iff.mpr h.mem
  intro y hy
  have : y ≤ x := f.hom.le_iff_of_isPreimmersion.mp (h.specializes hy)
  exact specializes_iff_mem_closure.mp this

namespace CycleTest

variable (t : X.CycleTest a Z)

attribute [local instance] CycleTest.isOpen

lemma mem : t.x ∈ Z := t.generic.mem

lemma coheight_gen : Order.coheight t.gen = a :=
  haveI := t.thom.smooth
  haveI := t.thom.smooth_closed
  (redThom_iff t.generic).mp t.thom

lemma coheight : Order.coheight t.x = a :=
  (coheight_eq_of_isOpenImmersion t.u.hom).trans t.coheight_gen

lemma codimGE : t.U.CodimGE a t.W :=
  fun _ hy => t.coheight_gen.ge.trans (Order.coheight_anti (t.generic.specializes hy))

lemma preclosed_of_le {W} (h : W ≤ Z) (hx : t.x ∈ W) :
    t.u.preclosed W = t.W := by
  apply le_antisymm (t.u.preclosed_mono h)
  intro y hy
  exact (t.generic.specializes hy).mem_closed (t.u.preclosed W).isClosed hx

def changeSupport {W} (he : t.u.preclosed W = t.W) : X.CycleTest a W :=
  ⟨_, t.u, t.isOpen, he.symm ▸ t.thom, t.gen, he.symm ▸ t.generic⟩

def restr (v : U ⟶ t.U) [IsOpenImmersion v.hom] (y : U.X) (hy : v.hom y = t.gen) :
    X.CycleTest a Z where
  U := U
  u := v ≫ t.u
  isOpen := by rw [comp_hom]; infer_instance
  thom := RedThom.preclosed t.thom v
  gen := y
  generic := v.generic_preclosed (hy.symm ▸ t.generic)

end CycleTest

lemma exists_cycleTest [PerfectField k] [Smooth X.π] {x : X.X}
    (hx : Maximal (· ∈ Z) x) (ha : Order.coheight x = a) :
    ∃ t : X.CycleTest a Z, t.x = x := by
  let D := X.redSub Z
  let i : D ⟶ X := X.redImm Z
  obtain ⟨y,rfl⟩ := show x ∈ Set.range i.hom by rw [range_redImm]; exact hx.1
  have hy : IsMax y := by
    intro z hz
    rw [← i.hom.le_iff_of_isPreimmersion] at hz ⊢
    refine hx.2 ?_ hz
    exact (range_redImm X Z).le ⟨z,rfl⟩
  have := instLocallyNoetherian D
  have hl := (Scheme.mem_interior_closed_iff
    (x := y) (s := closure {y}) isClosed_closure).mpr
    (fun z hz => specializes_iff_mem_closure.mp (hy hz))
  have := D.sft
  have : IsReduced D.X := by unfold D; infer_instance
  have h := (D.π.smoothAt_of_isMax hy).eventually.and
    (isOpen_interior.eventually_mem hl)
  rw [i.hom.isClosedEmbedding.isEmbedding.nhds_eq_comap] at h
  obtain ⟨V,hV,ho,hyV⟩ := mem_nhds_iff.mp (Filter.eventually_comap.mp h)
  let U := X.openSub ⟨V,ho⟩
  let u : U ⟶ X := X.openImm _
  have := u.smooth_π
  let y' : U.X := ⟨_, hyV⟩
  have hg : IsGenericPoint y' (u.preclosed Z) := by
    refine Set.Subset.antisymm (closure_minimal ?_ (u.preclosed Z).isClosed) ?_
    · exact Set.singleton_subset_iff.mpr hx.1
    intro z hz
    obtain ⟨t,ht⟩ := show u.hom z ∈ Set.range i.hom by rw [range_redImm]; exact hz
    have hty : t ≤ y := specializes_iff_mem_closure.mpr
      (interior_subset (hV z.property t ht).2)
    have : z ≤ y' := u.hom.le_iff_of_isPreimmersion.mp
      (ht ▸ i.hom.le_iff_of_isPreimmersion.mpr hty)
    exact specializes_iff_mem_closure.mp this
  obtain ⟨g,sq⟩ := u.red_sq (Z := Z) rfl
  have : Smooth g.hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_hom sq) inferInstance
  have : Smooth (U.redSub (u.preclosed Z)).π := by
    rw [← g.over, Scheme.Hom.smooth_iff_forall_smoothAt]
    intro z
    apply (g.hom.smoothAt _).comp
    have he := (isPullback_hom sq).w
    exact (hV ((U.redImm (u.preclosed Z)).hom z).property _ (by
      rw [← Scheme.Hom.comp_apply, ← he]
      rfl)).1
  refine ⟨⟨U,u,inferInstance,(redThom_iff hg).mpr ?_,y',hg⟩,rfl⟩
  rw [← coheight_eq_of_isOpenImmersion u.hom]
  exact ha

lemma CycleTest.exists_probeTest (t : X.CycleTest a Z) :
    ∃ t' : X.ProbeTest a Z, t'.x = t.x := by
  obtain ⟨y,hy⟩ := show t.gen ∈ Set.range (t.U.redImm t.W).hom by
    rw [range_redImm]; exact t.generic.mem
  obtain ⟨V,z,hV,hz⟩ := t.thom.exists_eqns y
  rw [hy] at hV
  let u := t.U.openImm V
  let t' := t.restr u ⟨_, hV⟩ rfl
  obtain ⟨g,sq⟩ := u.red_sq (Z := t.W) rfl
  have hc := hz.pullback (isPullback_hom sq)
  obtain ⟨v,hv⟩ := exists_probe_of_cuts (hc.mono (fun y _ => y.property))
  refine ⟨⟨t',_,hv,?_⟩,rfl⟩
  have e := (range_cart_sq (isPullback_hom hv)).symm.trans (range_redImm ..)
  intro x hx
  apply e.le
  have h := (probeZero (Sp k) a).hom.support_ker
  rw [(probeZero (Sp k) a).hom.isClosedMap.isClosed_range.closure_eq] at h
  rw [← h]
  exact hx

lemma exists_probeTest [PerfectField k] [Smooth X.π]
    (hz : X.CodimGE a Z) {x} (hx : x ∈ Z) (ha : Order.coheight x = a) :
    ∃ t : X.ProbeTest a Z, t.x = x := by
  obtain ⟨t,rfl⟩ := exists_cycleTest (hz.maximal hx ha) ha
  exact t.exists_probeTest

lemma CodimGE.of_generic {x : X.X} (hg : IsGenericPoint x Z)
    (ha : Order.coheight x = a) : X.CodimGE a Z :=
  fun _ hy => ha.ge.trans (Order.coheight_anti (hg.specializes hy))

lemma CodimGE.unique_of_generic {x : X.X} (hg : IsGenericPoint x Z)
    (ha : Order.coheight x = a) {y : X.X} (hy : y ∈ Z)
    (ha' : Order.coheight y = a) : y = x := by
  have h := (CodimGE.of_generic hg ha).maximal hy ha'
  have e := hg.specializes hy
  exact (e.antisymm (h.2 hg.mem e)).eq.symm

lemma CodimGE.succ (hz : X.CodimGE a Z)
    (h : ¬ ∃ x ∈ Z, Order.coheight x = a) : X.CodimGE (a+1) Z :=
  fun x hx => by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt ((hz x hx).lt_of_ne (fun e => h ⟨x,hx,e.symm⟩))

lemma CodimGE.succ_of_generic {x : X.X} (hg : IsGenericPoint x Z)
    (ha : Order.coheight x = a) {W} (h : W ≤ Z) (hw : x ∉ W) :
    X.CodimGE (a+1) W := by
  apply ((CodimGE.of_generic hg ha).mono h).succ
  rintro ⟨y,hy,ha'⟩
  exact hw (CodimGE.unique_of_generic hg ha (h hy) ha' ▸ hy)

lemma exists_cycleTest_of_ne_bot [PerfectField k] [Smooth X.π] (hz : Z ≠ ⊥) :
    ∃ a, Nonempty (X.CycleTest a Z) := by
  classical
  have h : ∃ a : ℕ, ∃ x ∈ Z, Order.coheight x = a := by
    obtain ⟨x,hx⟩ : (Z : Set X.X).Nonempty := Set.nonempty_iff_ne_empty.mpr
      fun e => hz (SetLike.coe_injective e)
    exact ⟨_, x, hx, (ENat.natCast_toNat (X.π.coheight_lt_top x).ne).symm⟩
  have hc : X.CodimGE (Nat.find h) Z := by
    intro y hy
    have e := ENat.natCast_toNat (X.π.coheight_lt_top y).ne
    rw [← e]
    exact_mod_cast Nat.find_min' h ⟨y,hy,e.symm⟩
  obtain ⟨x,hx,ha⟩ := Nat.find_spec h
  obtain ⟨t,-⟩ := exists_cycleTest (hc.maximal hx ha) ha
  exact ⟨_, ⟨t⟩⟩

lemma CycleTest.eq_of_generic (t : X.CycleTest a Z) {x : X.X}
    (hg : IsGenericPoint x Z) (ha : Order.coheight x = a) : t.x = x :=
  CodimGE.unique_of_generic hg ha t.mem t.coheight

end AlgebraicGeometry.SFT
