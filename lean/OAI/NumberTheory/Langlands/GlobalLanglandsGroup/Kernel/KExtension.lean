module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KMotion
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.Ram.ClearBreaks
public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws
import OAI.NumberTheory.Langlands.Square
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Extension properties of the kernel argument
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open Langlands

open _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalLaws K]

private theorem exists_open {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace H] [CompactSpace H]
    [IsTopologicalGroup H] [TotallyDisconnectedSpace H]
    (f : G →ₜ* H) (hf : Function.Injective f) (U : OpenSubgroup G) :
    ∃ V : OpenSubgroup H, V.toSubgroup.comap f.toMonoidHom = U.toSubgroup := by
  obtain ⟨s, hs, he⟩ :=
    (f.continuous.isClosedEmbedding hf).isInducing.isOpen_iff.mp U.isOpen
  change f ⁻¹' s = _ at he
  have h1 : 1 ∈ s := by rw [← map_one f, ← Set.mem_preimage, he]; exact U.one_mem
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h1
  let W := V.toSubgroup ⊔ U.toSubgroup.map f.toMonoidHom
  use ⟨W, Subgroup.isOpen_mono le_sup_left V.isOpen⟩
  ext g
  change f g ∈ W ↔ g ∈ U
  refine ⟨fun h => ?_, fun h => (le_sup_right : U.toSubgroup.map _ ≤ W) ⟨_, h, rfl⟩⟩
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
  change x * f y = f g at e
  have : g / y ∈ U := by
    change _ ∈ (U : Set G)
    rw [← he, Set.mem_preimage, map_div, ← e, mul_div_cancel_right]
    exact hV hx
  simpa using U.mul_mem this hy

omit [FullLocal K] [FullLocalLaws K] in
/-- Extend a place to induce any open subgroup of the local Galois group. -/
lemma realizes (i : Site K) (U : OpenSubgroup (AbsGal i.v.Comp)) :
    ∃ (j : Site K) (b : LocalArc i.P j.P), b.g.range = U.toSubgroup := by
  obtain ⟨V,hV⟩ := exists_open _ i.P.galMap_loc_injective U
  obtain ⟨E,_,f,hf,he⟩ := ClosureHom.exists_range V
  let := f.base.toAlgebra
  have : Module.Finite i.F E := hf
  have := NumberField.of_module_finite i.F E
  obtain ⟨w,Q,b,hb,-⟩ := LocalArc.exists_above_fin i.P (MotionArc.incl K f rfl)
  refine ⟨⟨E,f.comp i.ι,w,Q⟩,b,?_⟩
  change b.g.range = _
  have h : b.a.f.IsLocRep i.P.loc Q.loc b.g 1 :=
    fun x => congrArg (fun g => g.bar x) b.square
  have h' := h.mem_range_iff i.P.denseRange_loc Q.denseRange_loc b.continuous
  rw [← hV, ← he, ← show b.a.f.range = f.range by rw [hb]; rfl]
  ext t
  simpa using (h' t).symm

variable {i j : Site K}

private lemma map_N (b : LocalArc i.P j.P) :
    (place j.P).N.map b.mapW.toMonoidHom = (place i.P).N := by
  ext x
  change (∃ y, j.P.proj y = 1 ∧ b.mapW y = x) ↔ i.P.proj x = 1
  constructor
  · rintro ⟨y,h,rfl⟩; rw [b.proj_mapW,h,map_one]
  · intro h
    have hx : x ∈ b.mapW.toMonoidHom.range := by
      rw [b.range_mapW, Subgroup.mem_comap]
      change i.P.proj x ∈ _
      rw [h]; exact Subgroup.one_mem _
    obtain ⟨y,rfl⟩ := hx
    refine ⟨y, ?_, rfl⟩
    exact LocalWeil.injective_map b.g b.continuous (by rw [← b.proj_mapW, map_one]; exact h)

private lemma gmem (b : LocalArc i.P j.P) (y) :
    LocalWeil.toGalois _ (i.P.proj (b.mapW y)) ∈ b.g.range := by
  rw [b.proj_mapW, LocalWeil.toGalois_map]
  exact ⟨_,rfl⟩

open Langlands.WeilDegree

variable (K) in
theorem shrink : Shrink (family K) where
  near i s hs hin := by
    change Set i.P.W at s
    change IsOpen s at hs
    let g := (LocalWeil.toGalois _).comp i.P.proj
    let t := g '' ((inertia i.P.W : Set i.P.W) \ s)
    have ht : IsOpen tᶜ := ((compact_ker.diff hs).image g.continuous).isClosed.isOpen_compl
    have h1 : 1 ∈ tᶜ := by
      rintro ⟨x,⟨-,hx⟩,e⟩
      exact hx (hin (show i.P.proj x = 1 from LocalWeil.injective_toGalois _ (by rw [map_one]; exact e)))
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1
    obtain ⟨j,b,hb⟩ := realizes i U.toOpenSubgroup
    use j, b.mapW, map_N b
    intro y hy
    change j.P.W at y
    have hy' : deg y = 0 := hy
    have hx : deg (b.mapW y) = 0 := by rw [b.deg_mapW,hy',mul_zero]
    have h := gmem b y
    rw [hb] at h
    by_contra ne
    exact hU h ⟨_,⟨hx,ne⟩,rfl⟩
  residue i n hn := by
    have : NeZero n := ⟨hn.ne'⟩
    let d (x) := ZHat.toZMod n (AbsGal.degree i.v.Comp x).toAdd
    have hd : Continuous d := (ZHat.continuous_toZMod n).comp (AbsGal.degree _).continuous
    obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      ((isOpen_discrete {0}).preimage hd) (show d 1 = 0 by simp [d])
    obtain ⟨j,b,hb⟩ := realizes i U.toOpenSubgroup
    use j, b.mapW, map_N b
    intro y
    have h := gmem b y
    rw [hb] at h
    have e : d _ = 0 := hU h
    unfold d at e
    rw [LocalWeil.degree_toGalois,i.P.degree_proj,map_intCast] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e

open Langlands.Ram

private lemma map_mass (f : ℝ ≃o ℝ) (r : ℝ) :
    (volume.restrict (Set.Ioi (0 : ℝ))).map f.symm (Set.Iic r) = ENNReal.ofReal (f r) := by
  rw [Measure.map_apply f.symm.continuous.measurable measurableSet_Iic]
  have : f.symm ⁻¹' Set.Iic r = Set.Iic (f r) := Set.ext fun x => f.symm_apply_le
  rw [this, Measure.restrict_apply measurableSet_Iic, Set.inter_comm,
      Set.Ioi_inter_Iic, Real.volume_Ioc, sub_zero]

variable [ExtensionLaws]

private lemma psi_congr
    {k l m : Type} [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]
    [NontriviallyNormedField l] [LocalFld l] [IsUltrametricDist l]
    [NontriviallyNormedField m] [LocalFld m] [IsUltrametricDist m]
    (f : ClosureHom k l) (g : ClosureHom k m)
    (hf : Continuous f.base) (hg : Continuous g.base) (h : f.range = g.range)
    (x : ℝ) (hx : 0 ≤ x) : psi k l x = psi k m x := by
  have e : extensionIndex f = extensionIndex g := by
    funext t
    exact congrArg (fun H => Subgroup.relIndex H _) h
  have F := ExtensionLaws.law f hf
  have G := ExtensionLaws.law g hg
  rw [← ENNReal.ofReal_eq_ofReal_iff (by simpa) (by simpa),
    ← map_mass, ← map_mass,
    F.map, G.map, ← F.zero, ← G.zero, e]

variable (K) in
theorem clear (H : ClearBreaks) : Clear (family K) := by
  intro i r hr
  obtain ⟨l,_,_,_,g,hg,n,e⟩ := H i.v.Comp r hr
  let f : ClosureHom i.v.Comp l := .of g
  obtain ⟨j,b,hb⟩ := realizes i (f.openRange (g.finite_of_continuous_local hg))
  have h := psi_congr b.g f b.continuous hg hb r (by exact_mod_cast hr)
  refine ⟨j, b.mapW, map_N b, phi i.v.Comp j.v.Comp, (phi ..).strictMono.strictMonoOn _,
    phi_zero .., fun t _ => ?_, n, ?_⟩
  · have c := b.extension_mapW.comap_ram (phi i.v.Comp j.v.Comp t)
    rw [psi_phi] at c
    exact c.symm
  · rw [← e, ← h, phi_psi]
