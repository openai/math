module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBasic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import OAI.NumberTheory.Transcendence.Arith.Adele.Defs
/-!
# Restricted products of topological groups

Coordinate subgroups, boxes, projection away from a set and single-coordinate
inclusions. `single_closed_induction` for density / generation arguments.
`box_basis` for neighborhoods when factors are tdlc and K compact open.

As in Mathlib keep the subgroups K open by typeclass; stronger hypotheses
such as compact-openness explicit arguments (so e.g. for the instance
LocallyCompactSpace use `haveI := R.loc_compact K hk`).

Everything here is about Mathlib RestrictedProduct; `R.RP` is an abbreviation.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open RestrictedProduct Topology Filter
open scoped Classical
namespace R

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (K : (i : ι) → Subgroup (G i))

abbrev RP := Πʳ i, [G i, K i]

def eval (i) : RP K →* G i := evalMonoidHom G i

@[simp] theorem eval_apply (i) (x) : eval K i x = x i := by rfl

def single (i : ι) : G i →* RP K where
  toFun := mulSingle K i
  map_one' := mulSingle_one K i
  map_mul' := mulSingle_mul K i

@[simp] theorem single_same (i x) : single K i x i = x :=
  mulSingle_eq_same (G := G) K i x

@[simp] theorem single_ne {i j} (h : j ≠ i) (x) : single K i x j = 1 :=
  mulSingle_eq_of_ne (G := G) K x h

theorem single_commute {i j} (h : i ≠ j) (x y) : Commute (single K i x) (single K j y) := by
  unfold Commute SemiconjBy
  ext k
  by_cases hk : k = i
  · simp [hk, h]
  · simp [hk]

def box (H : (i : ι) → Subgroup (G i)) : Subgroup (RP K) where
  carrier := {x | ∀ i, x i ∈ H i}
  one_mem' _ := one_mem _
  mul_mem' hx hy i := mul_mem (hx i) (hy i)
  inv_mem' hx i := inv_mem (hx i)

theorem mem_box (H) (x) : x ∈ box K H ↔ ∀ i, x i ∈ H i := Iff.rfl

@[simp] theorem single_mem_box (H) (i) (x) : single K i x ∈ box K H ↔ x ∈ H i := by
  rw [mem_box]
  constructor
  · intro h; simpa using h i
  · intro h j
    rcases eq_or_ne j i with rfl | hj
    · simpa using h
    · simp [hj]

@[simp] theorem box_le (H J) : box K H ≤ box K J ↔ ∀ i, H i ≤ J i := by
  constructor
  · intro h i x hx
    exact (single_mem_box ..).mp (h ((single_mem_box ..).mpr hx))
  · exact fun h x hx i => h i (hx i)

def mask (S : Set ι) : RP K →* RP K where
  toFun x := ⟨fun i => if i ∈ S then x i else 1,
    x.2.mono fun i hi => by dsimp only; split; exact hi; exact one_mem (K _)⟩
  map_one' := RestrictedProduct.ext _ _ (fun i => show (if i ∈ S then _ else _) = _ by split <;> rfl)
  map_mul' x y := RestrictedProduct.ext _ _ (fun i => by
    change (if i ∈ S then _ else _) = (if i ∈ S then x i else _) * (if i ∈ S then y i else _)
    split <;> simp)

theorem mask_apply (S x i) [Decidable (i ∈ S)] :
    mask K S x i = if i ∈ S then x i else 1 := by
  have e : mask K S x i = @ite _ (i ∈ S) (Classical.propDecidable _) (x i) 1 := rfl
  rw [e]
  congr

def away (S : Set ι) : Subgroup (RP K) := (mask K S).ker

theorem mem_away (S x) : x ∈ away K S ↔ ∀ i ∈ S, x i = 1 := by
  simp [away, DFunLike.ext_iff,mask_apply]

def prAway (S) : RP K →* away K S :=
  (mask K Sᶜ).codRestrict _ (fun _ => (mem_away ..).mpr fun i hi => by simp [mask_apply,hi])

@[simp] theorem val_prAway (S x) : (prAway K S x : RP K) = mask K Sᶜ x := by rfl

@[simp] theorem prAway_val (S) (x : away K S) : prAway K S x = x := by
  ext i
  by_cases h : i ∈ S
  · simp [mask_apply,h, (mem_away ..).mp x.property i h]
  · simp [mask_apply,h]

theorem mask_mul_compl (S x) : mask K S x * mask K Sᶜ x = x := by
  ext i; by_cases h : i ∈ S <;> simp [mask_apply,h]

variable [∀ i, TopologicalSpace (G i)] [hK : Fact (∀ i, IsOpen (K i : Set (G i)))]

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → RP K} {x} :
    Tendsto f l (𝓝 x) ↔ (∀ i, Tendsto (fun a => f a i) l (𝓝 (x i))) ∧
      ∃ S ∈ (cofinite : Filter ι), ∀ᶠ a in l, ∀ i ∈ S, f a i ∈ K i :=
  Arith.RProd.tendsto_iff hK.out

omit hK in
@[fun_prop] theorem continuous_eval (i) : Continuous (eval K i) :=
  RestrictedProduct.continuous_eval i

instance [∀ i, TotallyDisconnectedSpace (G i)] : TotallyDisconnectedSpace (RP K) :=
  ⟨isTotallyDisconnected_of_image
    (continuous_pi fun i => continuous_eval K i).continuousOn
    DFunLike.coe_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem continuous_of_eventually {X : Type*} [TopologicalSpace X] {f : X → RP K}
    (hc : ∀ i, Continuous (fun x => f x i))
    (he : ∀ᶠ i in cofinite, ∀ x, f x i ∈ K i) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x =>
    (tendsto_iff K).mpr ⟨fun i => (hc i).tendsto x, _, he, .of_forall fun _ _ h => h _⟩

@[fun_prop] theorem continuous_single (i) : Continuous (single K i) := by
  apply continuous_of_eventually
  · intro j
    rcases eq_or_ne j i with rfl | h
    · simp [continuous_id']
    · simp [h,continuous_const]
  · filter_upwards [eventually_cofinite_ne i] with j hj x; simp [hj]

@[fun_prop] theorem continuous_mask (S) : Continuous (mask K S) := by
  refine continuous_iff_continuousAt.mpr fun x => (tendsto_iff K).mpr ?_
  obtain ⟨hc,T,hT,he⟩ := (tendsto_iff K).mp (tendsto_id (x := 𝓝 x))
  simp only [mask_apply]
  refine ⟨fun i => ?_,T,hT, he.mono fun y hy i hi => ?_⟩
  · by_cases h : i ∈ S <;> simp [h]
    · exact hc i
    · exact tendsto_const_nhds
  · split
    · exact hy i hi
    · exact one_mem _

@[fun_prop] theorem continuous_prAway (S) : Continuous (prAway K S) :=
  (continuous_mask K _).subtype_mk _

theorem tendsto_mask (x) :
    Tendsto (fun s : Finset ι => mask K s x) atTop (𝓝 x) := by
  rw [tendsto_iff]; simp only [mask_apply]
  refine ⟨fun i => tendsto_const_nhds.congr' ?_, {i | x i ∈ K i},x.2,
    .of_forall fun s i hi => ?_⟩
  · filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    simp [Finset.singleton_subset_iff.mp hs]
  · split
    · exact hi
    · exact one_mem _

omit hK [∀ i, TopologicalSpace (G i)] in
theorem mask_insert (x) (s : Finset ι) (i) (h : i ∉ s) [DecidableEq ι] :
    mask K (insert i s : Finset ι) x = single K i (x i) * mask K s x := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [mask_apply,h]
  · simp [mask_apply,hj]

theorem single_closed_induction (x) (P : RP K → Prop) (hc : IsClosed {z | P z})
    (ho : P 1) (hs : ∀ i y, P y → P (single K i (x i) * y)) :
    P x := by
  refine hc.mem_of_tendsto (tendsto_mask K x) (.of_forall fun s => ?_)
  change P (mask K s x)
  induction s using Finset.induction_on with
  | empty =>
    convert ho using 1
    ext; simp [mask_apply]
  | @insert i s hi ih => rw [mask_insert K x s i hi]; exact hs i _ ih

section
variable (H : (i : ι) → Subgroup (G i)) (he : ∀ᶠ i in cofinite, H i = K i)

include he

def boxEquiv : box K H ≃* ((i : ι) → H i) where
  toFun x i := ⟨x.val i,(mem_box ..).mp x.property i⟩
  invFun y := ⟨⟨fun i => (y i).val,
    he.mono fun i hi => show (y i).val ∈ K i by rw [← hi]; exact (y i).property⟩,
    (mem_box ..).mpr fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit hK [∀ i, TopologicalSpace (G i)] in
@[simp] theorem boxEquiv_apply (x i) :
    (boxEquiv K H he x i : G i) = x.val i := by rfl

omit hK [∀ i, TopologicalSpace (G i)] in
@[simp] theorem boxEquiv_symm_apply (y i) :
    ((boxEquiv K H he).symm y).val i = (y i).val := by rfl

def boxHomeomorph : box K H ≃ₜ ((i : ι) → H i) where
  toEquiv := (boxEquiv K H he).toEquiv
  continuous_toFun := continuous_pi fun i =>
    ((continuous_eval K i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr
    (continuous_of_eventually K
      (fun i => continuous_subtype_val.comp (continuous_apply i))
      (he.mono fun i hi y => show (y i).val ∈ K i by rw [← hi]; exact (y i).property))

theorem coe_boxHomeomorph : ⇑(boxHomeomorph K H he) = boxEquiv K H he := by rfl
theorem coe_boxHomeomorph_symm :
    ⇑(boxHomeomorph K H he).symm = (boxEquiv K H he).symm := by rfl

theorem box_open (ho : ∀ i, IsOpen (H i : Set (G i))) :
    IsOpen (box K H : Set (RP K)) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨hc,T,hT,ht⟩ := (tendsto_iff K).mp (tendsto_id (x := 𝓝 x))
  let S := (T ∩ {i | H i = K i})ᶜ
  have hf : S.Finite := inter_mem hT he
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, y i ∈ H i :=
    (eventually_all_finite hf).mpr fun i _ =>
      hc i ((ho i).mem_nhds ((mem_box ..).mp hx i))
  filter_upwards [h,ht] with y hy hy'
  refine (mem_box ..).mpr fun i => ?_
  by_cases hi : i ∈ T ∩ {i | H i = K i}
  · rw [show H i = K i from hi.2]
    exact hy' i hi.1
  · exact hy i hi

theorem box_co (h : ∀ i, (H i).IsCO) : (box K H).IsCO := by
  have := fun i => (h i).compactSpace
  exact ⟨isCompact_iff_compactSpace.mpr (boxHomeomorph K H he).symm.compactSpace,
    box_open K H he (fun i => (h i).isOpen)⟩
end

theorem loc_compact [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
    (hk : ∀ i, (K i).IsCO) : LocallyCompactSpace (RP K) :=
  RestrictedProduct.locallyCompactSpace_of_group G (.of_forall fun i => (hk i).isCompact)

theorem eventually_single {s : Set (RP K)} (hs : s ∈ 𝓝 (1 : RP K)) :
    ∀ᶠ i in cofinite, ∀ g ∈ K i, single K i g ∈ s := by
  choose x h using fun i => show ∃ x : K i, single K i x ∈ s → ∀ g ∈ K i, single K i g ∈ s by
    by_contra! H
    obtain ⟨g,hg,hn⟩ := (H 1).2
    exact hn (H ⟨g,hg⟩).1
  have ht : Tendsto (fun i => single K i (x i)) cofinite (𝓝 1) := by
    rw [tendsto_iff]
    refine ⟨fun i => tendsto_const_nhds.congr' ((eventually_cofinite_ne i).mono
      fun j hj => (single_ne K hj.symm _).symm), Set.univ, univ_mem,
      .of_forall fun i j _ => ?_⟩
    exact (mem_box ..).mp ((single_mem_box K K ..).mpr (x i).property) j
  exact (ht.eventually hs).mono h

section
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)] [∀ i, T2Space (G i)]

theorem box_basis (hk : ∀ i, (K i).IsCO) :
    (𝓝 (1 : RP K)).HasBasis
      (fun H : (i : ι) → Subgroup (G i) =>
        (∀ i, (H i).IsCO) ∧ (∀ᶠ i in cofinite, H i = K i) ∧ ∀ i, H i ≤ K i)
      (fun H => ↑(box K H)) := by
  have := loc_compact K hk
  refine ⟨fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨U,hU,hu⟩ := Subgroup.exists_co hs
    let H (i : ι) := K i ⊓ U.comap (single K i)
    have hc (i) : (H i).IsCO := (hk i).of_le
      ((hk i).isOpen.inter (hU.isOpen.preimage (continuous_single K i))) inf_le_left
    refine ⟨H,⟨hc,?_, fun _ => inf_le_left⟩, fun x hx => hu ?_⟩
    · exact (eventually_single K hU.nhds).mono fun _ hi => inf_eq_left.mpr hi
    · exact single_closed_induction K x (· ∈ U) hU.isClosed (one_mem _)
        (fun i _ => mul_mem (((mem_box ..).mp hx i).2))
  · rintro ⟨H,⟨hc,he,-⟩,h⟩
    exact mem_of_superset (box_co K H he hc).nhds h

end

theorem secondCountable [Countable ι] [∀ i, SecondCountableTopology (G i)] :
    SecondCountableTopology (RP K) :=
  Arith.RProd.secondCountable hK.out

section Closed
-- only need Hausdorff on RP
variable [T2Space (RP K)]

theorem closed_away (S) : IsClosed (away K S : Set (RP K)) :=
  isClosed_eq (continuous_mask K S) continuous_const

instance [LocallyCompactSpace (RP K)] (S) : LocallyCompactSpace (away K S) :=
  (closed_away K S).isClosedEmbedding_subtypeVal.locallyCompactSpace
end Closed

private theorem open_aux {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    (f : A →* B) (g : B →* A) (hc : Continuous g) (h : ∀ x, f (g x) = x) :
    IsOpenMap f := by
  intro s hs
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  let t (y) := x * ((g (f x))⁻¹ * g y)
  have ht : Continuous t := continuous_const.mul (continuous_const.mul hc)
  filter_upwards [(hs.preimage ht).mem_nhds (show t (f x) ∈ s by simpa [t])] with y hy
  exact ⟨t y,hy,by simp [t,h]⟩

variable [∀ i, IsTopologicalGroup (G i)]

theorem open_eval (i) : IsOpenMap (eval K i) :=
  open_aux _ _ (continuous_single K i) (single_same K i)

theorem open_prAway (S) : IsOpenMap (prAway K S) :=
  open_aux _ (away K S).subtype continuous_subtype_val (prAway_val K S)
