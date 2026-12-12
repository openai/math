import OAI.AlgebraicTopology.GroupoidVanKampen.CollaredStar
import OAI.Geometry.Manifold.PuncturedBundle
import OAI.Geometry.Manifold.TorusModel

/-!
Radial displacement retracts the complement of the core of a disk neighborhood onto the complement
of the open unit disks. Paths can be rerouted to avoid the core.
-/

/-! For generating the groups by geometry of arcs in the punctured spaces. -/

namespace OAI.Topology

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold
  OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Surface OAI.Geometry.Manifold.PuncturedBundle
  OAI.AlgebraicTopology.GroupoidVanKampen
open scoped PathOrder unitInterval ContDiff
open Path.Homotopic.Quotient
noncomputable section
variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X] {r : ℝ}

-- Chart category bundle where `1<r`.
structure DiscNeighborhood (A X : Type) [TopologicalSpace A] [TopologicalSpace X] (r : ℝ) where
  one_lt_radius : 1 < r
  parametrization : A × openDisk r → X
  isOpenEmbedding : IsOpenEmbedding parametrization

namespace DiscNeighborhood
variable (P : DiscNeighborhood A X r)

abbrev tube : Set X := range P.parametrization

abbrev exterior := DiskExterior.region r P.parametrization

abbrev openExterior := DiskExterior.openExterior r P.parametrization

def zero : openDisk r := ⟨0, mem_openDisk.mpr (by simpa using (zero_lt_one.trans P.one_lt_radius))⟩

def core (a : A) := P.parametrization (a, P.zero)

def punctured : Set X := (range P.core)ᶜ

lemma mem_punctured_iff (p : A × openDisk r) :
    P.parametrization p ∈ P.punctured ↔ (p.2 : ℂ) ≠ 0 := by
  change P.parametrization p ∉ _ ↔ _; constructor
  · intro h e; exact h ⟨p.1, congrArg P.parametrization (Prod.ext rfl (Subtype.ext e.symm) : (_, P.zero) = p)⟩
  rintro h ⟨y, k⟩; exact h (congrArg Subtype.val (congrArg Prod.snd (P.isOpenEmbedding.injective k)).symm)

lemma mem_exterior_iff (p : A × openDisk r) : P.parametrization p ∈ P.exterior ↔ 1 ≤ ‖(p.2 : ℂ)‖ :=
  (not_congr (P.isOpenEmbedding.injective.mem_set_image.trans <| (and_iff_right (mem_univ _)).trans mem_openDisk)).trans not_lt

lemma exterior_subset_punctured : P.exterior ⊆ P.punctured := by
  rintro x h ⟨a, rfl⟩; have e : 1 ≤ ‖(0 : ℂ)‖ := (P.mem_exterior_iff _).1 h; norm_num at e

lemma isOpen_punctured [CompactSpace A] [T2Space X] : IsOpen P.punctured :=
  ((isCompact_range (P.isOpenEmbedding.continuous.comp (continuous_id.prodMk
          (continuous_const (y := P.zero))))).isClosed).isOpen_compl

lemma openExterior_subset_exterior : P.openExterior ⊆ P.exterior :=
  compl_subset_compl.mpr (image_mono fun _ hk => ⟨hk.1, ball_subset_closedBall hk.2⟩)

lemma isOpen_openExterior [CompactSpace A] [T2Space X] : IsOpen P.openExterior := by
  -- With copy into extended `closedUnitDisk`.
  have h : closedUnitDisk ⊆ (openDisk r).1 :=
    fun x hx => mem_openDisk.mpr (((mem_closedUnitDisk x).1 hx).trans_lt P.one_lt_radius)
  rw [openExterior, DiskExterior.openExterior]
  let D : closedUnitDisk → openDisk r := _root_.Set.inclusion h
  have E :
      P.parametrization '' (univ ×ˢ (Subtype.val ⁻¹' closedUnitDisk)) =
        range (P.parametrization ∘ Prod.map id D) := by
    ext x; constructor
    · rintro ⟨⟨a, b⟩, ⟨-, H⟩, rfl⟩; exact ⟨(a, ⟨b, H⟩), rfl⟩
    rintro ⟨⟨x, b⟩, rfl⟩; exact ⟨(x, D b), ⟨mem_univ _, b.2⟩, rfl⟩
  rw [E]; exact (isCompact_range (P.isOpenEmbedding.continuous.comp (continuous_id.prodMap (continuous_inclusion h)))).isClosed.isOpen_compl
lemma mem_tube_of_notMem_openExterior {x} (h : x ∉ P.openExterior) : x ∈ P.tube := by
  obtain ⟨v, _, e⟩ := not_not.mp h; exact ⟨v, e⟩

lemma mem_tube_of_notMem_punctured {x} (h : x ∉ P.punctured) : x ∈ P.tube :=
  mem_tube_of_notMem_openExterior P fun k => h (P.exterior_subset_punctured
      (P.openExterior_subset_exterior k))

-- Movement within `cap` to radius at least one.
abbrev PuncturedDisc (r : ℝ) := {x : openDisk r| (x:ℂ)≠0}

lemma isOpen_puncturedDisc (r : ℝ) : IsOpen (PuncturedDisc r) :=
  isClosed_singleton.isOpen_compl.preimage continuous_subtype_val

abbrev direction (v : PuncturedDisc r) : Circle := normalize (v.val : ℂ) v.property

@[fun_prop] lemma continuous_direction : Continuous (direction : PuncturedDisc r → Circle) := by
 let h : Continuous (fun v : PuncturedDisc r => (v.val : ℂ)) :=
   continuous_subtype_val.comp continuous_subtype_val
 exact ((h.norm.inv₀ (fun v => norm_ne_zero_iff.mpr v.2)).smul h).subtype_mk _

def puncturedMap (x : A × PuncturedDisc r) : P.punctured :=
  ⟨P.parametrization (x.1, x.2.1), (P.mem_punctured_iff _).2 x.2.2⟩

lemma isOpenEmbedding_puncturedMap : IsOpenEmbedding P.puncturedMap := by
  have e : IsEmbedding (Subtype.val ∘ P.puncturedMap) := (P.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (isOpen_puncturedDisc r).isOpenEmbedding_subtypeVal)).isEmbedding
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 e, ?_⟩
  have g : range P.puncturedMap = Subtype.val ⁻¹' P.tube := by
    ext x; constructor
    · rintro ⟨v, rfl⟩; exact mem_range_self _
    rcases x with ⟨x, hx⟩; rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨(a, ⟨b, (P.mem_punctured_iff (a, b)).1 hx⟩), rfl⟩
  rw [g]; exact P.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

lemma mem_range_puncturedMap (x : P.punctured) (h : (x : X) ∈ P.tube) :
    x ∈ range P.puncturedMap := by
  obtain ⟨p, hp⟩ := h; obtain ⟨x, hx⟩ := x
  change P.parametrization p = x at hp; subst x; exact ⟨(p.1, ⟨p.2, (P.mem_punctured_iff _).1 hx⟩), rfl⟩

def targetRadius (_h : 1 < r) (v : PuncturedDisc r) := max 1 ‖(v.val : ℂ)‖

lemma targetRadius_lt (v : PuncturedDisc r) : targetRadius P.one_lt_radius v < r :=
  max_lt P.one_lt_radius (mem_openDisk.mp v.1.property)

def atRadius (_h : 1 < r) (v : PuncturedDisc r) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) : openDisk r :=
  ⟨s • (direction v : ℂ), mem_openDisk.mpr ((norm_ray _ s).trans_lt
        ((abs_of_pos hs.1).trans_lt hs.2))⟩

def interpolatedRadius (t : I) (v : PuncturedDisc r) :=
  (1-t.val)*‖(v.val : ℂ)‖+t.val*targetRadius P.one_lt_radius v

lemma interpolatedRadius_lt (t : I) (v : PuncturedDisc r) : interpolatedRadius P t v < r := by
  have E : ‖(v.val : ℂ)‖ ≤ targetRadius P.one_lt_radius v := le_max_right ..
  unfold interpolatedRadius; nlinarith only [targetRadius_lt P v, t.property.2, E]

lemma interpolatedRadius_pos (t : I) (v : PuncturedDisc r) : 0 < interpolatedRadius P t v := by
  unfold interpolatedRadius; nlinarith only [show 0 < ‖(v.val : ℂ)‖ from norm_pos_iff.mpr v.2,
    t.property.1, show ‖(v.val : ℂ)‖ ≤ targetRadius P.one_lt_radius v from le_max_right ..]

def radialHomotopy (t : I) (v : PuncturedDisc r) : PuncturedDisc r :=
  ⟨atRadius P.one_lt_radius v (interpolatedRadius P t v) ⟨interpolatedRadius_pos P t v,
        interpolatedRadius_lt P t v⟩,
  ray_ne_zero _ _ (interpolatedRadius_pos P t v).ne'⟩

lemma continuous_radialHomotopy : Continuous (uncurry (radialHomotopy P)) := by
  apply Continuous.subtype_mk (_ : Continuous fun x : I ×
      PuncturedDisc r => (P.radialHomotopy x.1 x.2).val)
  have k : Continuous fun x : I × PuncturedDisc r => ((direction x.2) : ℂ) :=
    continuous_subtype_val.comp (continuous_direction.comp continuous_snd)
  exact Continuous.subtype_mk (Continuous.smul (by unfold interpolatedRadius targetRadius; fun_prop : Continuous fun x : I × PuncturedDisc r => P.interpolatedRadius x.1 x.2) k) _

lemma radialHomotopy_apply (t : I) (v : PuncturedDisc r) :
    ((radialHomotopy P t v).val : ℂ) = (interpolatedRadius P t v) • (direction v : ℂ) := rfl

lemma radialHomotopy_zero (v : PuncturedDisc r) : radialHomotopy P 0 v = v := by
  apply Subtype.ext; apply Subtype.ext; rw [radialHomotopy_apply, interpolatedRadius]; simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul, zero_mul, add_zero]; exact norm_smul_normalize ..

lemma radialHomotopy_fixed (t : I) (v : PuncturedDisc r) (h : 1 ≤ ‖(v.val : ℂ)‖) :
    radialHomotopy P t v = v := by
  apply Subtype.ext; apply Subtype.ext; rw [radialHomotopy_apply, show interpolatedRadius P t v = ‖(v.val : ℂ)‖ from by unfold interpolatedRadius targetRadius; rw [max_eq_right h]; ring]; exact norm_smul_normalize ..

lemma norm_radialHomotopy_one (v : PuncturedDisc r) : 1 ≤ ‖((radialHomotopy P 1 v).val : ℂ)‖ := by
  rw [radialHomotopy_apply, norm_ray, abs_of_pos (interpolatedRadius_pos ..), interpolatedRadius]; simp; exact le_max_left ..

def deformation (z : I × P.punctured) : P.punctured := by
  classical exact if h : z.2 ∈ range P.puncturedMap then P.puncturedMap (h.choose.1, P.radialHomotopy z.1 h.choose.2) else z.2

lemma deformation_puncturedMap (t : I) (x : A × PuncturedDisc r) :
    deformation P (t, P.puncturedMap x) = P.puncturedMap (x.1, radialHomotopy P t x.2) := by
  rw [deformation, dite_eq_left (mem_range_self x), P.isOpenEmbedding_puncturedMap.injective
      (mem_range_self _).choose_spec]

lemma deformation_fixed (t : I) (x : P.punctured) (h : (x : X) ∈ P.exterior) :
    deformation P (t, x) = x := by
  by_cases k : x ∈ range P.puncturedMap
  · obtain ⟨x, rfl⟩ := k; rw [deformation_puncturedMap, radialHomotopy_fixed P t x.2 ((P.mem_exterior_iff ..).1 h)]
  rw [deformation, dite_eq_right k]

lemma deformation_one_mem (x : P.punctured) : ((deformation P (1, x)) : X) ∈ P.exterior := by
  by_cases k : x ∈ range P.puncturedMap
  · obtain ⟨x, rfl⟩ := k; rw [deformation_puncturedMap]; exact (P.mem_exterior_iff _).2 (P.norm_radialHomotopy_one _)
  rw [deformation, dite_eq_right k]; exact P.openExterior_subset_exterior (by_contra (fun t => k (P.mem_range_puncturedMap _ (P.mem_tube_of_notMem_openExterior t))))

lemma deformation_zero (x : P.punctured) : P.deformation (0, x) = x := by
  by_cases k : x ∈ range P.puncturedMap
  · obtain ⟨x, rfl⟩ := k; rw [deformation_puncturedMap, P.radialHomotopy_zero]
  rw [deformation, dite_eq_right k]

variable [CompactSpace A] [T2Space X]

lemma continuous_deformation : Continuous (deformation P) := by
  apply continuous_iff_continuousAt.mpr; rintro ⟨t, x⟩
  by_cases h : (x : X) ∈ P.openExterior
  · apply (continuousAt_snd (p := (t, x))).congr_of_eventuallyEq
    filter_upwards [show (Subtype.val ∘ (Prod.snd : (I × P.punctured) → _)) ⁻¹' P.openExterior ∈
        𝓝 (t, x) from
      (P.isOpen_openExterior.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds h] with u hu
    exact deformation_fixed P u.1 u.2 (P.openExterior_subset_exterior hu)
  obtain ⟨x, rfl⟩ := P.mem_range_puncturedMap x (P.mem_tube_of_notMem_openExterior h)
  have k :
      Tendsto (deformation P ∘ Prod.map id P.puncturedMap) (𝓝 (t, x))
        (𝓝 (deformation P (t, P.puncturedMap x))) := by
    have e : Continuous (deformation P ∘ Prod.map id P.puncturedMap) := by
      rw [show (deformation P ∘ Prod.map (id (α := I)) P.puncturedMap) = P.puncturedMap ∘
          (fun z : I × A × PuncturedDisc r => (z.2.1, radialHomotopy P z.1 z.2.2)) from
        funext fun _ => deformation_puncturedMap ..]; exact P.isOpenEmbedding_puncturedMap.continuous.comp ((continuous_fst.comp continuous_snd).prodMk (P.continuous_radialHomotopy.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    exact e.continuousAt
  rw [← tendsto_map'_iff] at k
  rw [(IsOpenEmbedding.id (X := (I : Type)) |>.prodMap P.isOpenEmbedding_puncturedMap).map_nhds_eq] at k; exact k

def inclusion : C(P.exterior, P.punctured) := inclusionOfSubset P.exterior_subset_punctured

def retract : C(P.punctured, P.exterior) :=
  ⟨fun x => ⟨(P.deformation (1, x)).val, P.deformation_one_mem x⟩,
  (continuous_subtype_val.comp (P.continuous_deformation.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

lemma retract_inclusion (x : P.exterior) : P.retract (P.inclusion x) = x :=
  Subtype.ext (congrArg (Subtype.val : P.punctured → _) (P.deformation_fixed 1
        (P.inclusion x) x.property))

def homotopy : (ContinuousMap.id _).Homotopy (P.inclusion.comp P.retract) where
  toFun z := P.deformation z
  continuous_toFun := P.continuous_deformation
  map_zero_left := P.deformation_zero
  map_one_left _ := rfl

end DiscNeighborhood
end

end OAI.Topology

/-! ## Join through hole removal, preserving path connectedness -/

namespace OAI.Topology.DiscNeighborhood

open Set Metric Filter Function _root_.Topology TopologicalSpace Manifold
  OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Surface
  OAI.Geometry.Manifold.Surface.RiemannSphere OAI.AlgebraicTopology.GroupoidVanKampen
open scoped PathOrder unitInterval ContDiff
open Path.Homotopic.Quotient
noncomputable section
variable {A B X : Type} {r : ℝ} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

lemma joined_map_of_open_cover {ι : Type} (U : ι → Set X) (l : ∀ x, IsOpen (U x))
    (h : ∀ x, ∃ i, x ∈ U i)
    (f : X→A) (e : ∀ i (γ : Curve X), (∀ t, γ t ∈ U i) → Joined (f (γ 0)) (f (γ 1)))
    {x y : X} (p : Joined x y) : Joined (f x) (f y) := by
  obtain ⟨p⟩ := p; let γ := p.toContinuousMap
  let D : DescentData X ι ℤˣ := {
    chart := U
    opens := l
    cover := h
    read := fun _ => Transport.trivialTransport _ (ℤˣ)
    agree := fun _ _ _ _ _ => rfl }
  obtain ⟨t, ht, _, ⟨n, hn⟩, H⟩ := D.subdivide γ
  suffices Joined (f (γ (t 0))) (f (γ (t n))) by simpa [ht,hn,γ]
  clear hn; induction n with
  | zero => exact Joined.refl _
  | succ n ih =>
    apply ih.trans; obtain ⟨i, k⟩ := H n; simpa using e i (part γ (t n) (t (n+1))) k

variable (P : DiscNeighborhood A X r)
include P
lemma pathConnected_puncturedDisc : PathConnectedSpace (PuncturedDisc r) := by
  let J := Ioo (0 : ℝ) r
  have H : J.Nonempty := ⟨1, zero_lt_one, P.one_lt_radius⟩
  let _ := (convex_Ioo (0 : ℝ) r).contractibleSpace H
  let f (x : Circle × J) : PuncturedDisc r :=
    ⟨⟨x.2.val • (x.1 : ℂ), mem_openDisk.mpr ((norm_ray _ _).trans_lt ((abs_of_pos x.2.2.1).trans_lt x.2.2.2))⟩,
      ray_ne_zero x.1 x.2.val x.2.2.1.ne'⟩
  have s : Surjective f := by
    intro x; exact ⟨(direction x,⟨‖(x.val:ℂ)‖,norm_pos_iff.mpr x.2,mem_openDisk.mp x.1.2⟩),Subtype.ext <| Subtype.ext (norm_smul_normalize _ x.2)⟩
  exact s.pathConnectedSpace (by unfold f; fun_prop)

def avoidZero (u : openDisk r) : PuncturedDisc r := if h : (u : ℂ) = 0 then
  ⟨⟨(1 : ℂ), mem_openDisk.mpr (by simpa using P.one_lt_radius)⟩, one_ne_zero⟩ else ⟨u, h⟩

lemma avoidZero_coe (x : PuncturedDisc r) : P.avoidZero x.val = x := by
  rw [avoidZero, dite_eq_right (show (x.val : ℂ) ≠ 0 from x.2)]

def avoidCore (x : X) : P.punctured := by
  classical exact if k : x ∈ P.tube then P.puncturedMap (k.choose.1, avoidZero P k.choose.2) else ⟨x, not_not.mp (fun h => k (P.mem_tube_of_notMem_punctured h))⟩

lemma avoidCore_parametrization (x : A × openDisk r) :
    P.avoidCore (P.parametrization x) = P.puncturedMap (x.1, P.avoidZero x.2) := by
  rw [avoidCore, dite_eq_left (show P.parametrization x ∈ P.tube from mem_range_self x),
      P.isOpenEmbedding.injective (mem_range_self x).choose_spec]

lemma avoidCore_coe (x : P.punctured) : P.avoidCore x = x := by
  by_cases k : x ∈ range P.puncturedMap
  · obtain ⟨x, rfl⟩ := k; change P.avoidCore (P.parametrization _) = _; rw [avoidCore_parametrization]; change P.puncturedMap (x.1, P.avoidZero x.2.1) = _; rw [avoidZero_coe]
  rw [avoidCore, dite_eq_right (k ∘ (P.mem_range_puncturedMap x))]

variable [CompactSpace A] [T2Space X] [PathConnectedSpace X]

lemma pathConnected_punctured : PathConnectedSpace P.punctured := by
  refine { nonempty := PathConnectedSpace.nonempty.map P.avoidCore, joined x y := ?_ }
  let U : Bool → Set X | true => P.punctured | false => P.tube
  have k : ∀ x, ∃ i : Bool, x ∈ U i := by
    intro x; by_cases k : x ∈ P.punctured; exact ⟨true, k⟩; exact ⟨false, P.mem_tube_of_notMem_punctured k⟩
  change Joined x y; nth_rw 1 [← avoidCore_coe P x]; rw [← avoidCore_coe P y]
  refine joined_map_of_open_cover U (fun _ => ?_) k P.avoidCore ?_ (PathConnectedSpace.joined _ _)
  · rename_i i; cases i; exact P.isOpenEmbedding.isOpen_range; exact P.isOpen_punctured
  rintro ⟨⟩ c h
  · let := P.pathConnected_puncturedDisc
    let C := liftsInto P.isOpenEmbedding.isEmbedding c h
    have e {t} : c t = P.parametrization (C t) := (of_liftsInto ..).symm
    have v : Joined (C 0).1 (C 1).1 := (Joined.map ⟨asPath C⟩ continuous_fst)
    rw [e, e, avoidCore_parametrization, avoidCore_parametrization]; apply Joined.map _ P.isOpenEmbedding_puncturedMap.continuous
    exact ⟨v.somePath.prod (PathConnectedSpace.somePath _ _)⟩
  let c' : Curve P.punctured := ⟨fun t => ⟨c t, h t⟩, by fun_prop⟩
  change Joined (P.avoidCore (c' 0)) (P.avoidCore (c' 1)); rw [avoidCore_coe, avoidCore_coe]; exact ⟨asPath c'⟩

lemma pathConnected_exterior : PathConnectedSpace P.exterior := by
  let := P.pathConnected_punctured
  exact (show Surjective P.retract from fun x => ⟨_, P.retract_inclusion x⟩).pathConnectedSpace
    P.retract.continuous

end

end OAI.Topology.DiscNeighborhood
