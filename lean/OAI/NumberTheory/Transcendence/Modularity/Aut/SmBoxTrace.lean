module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSliceDimension
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmIsolate
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor

/-!
# Traces on restricted-product boxes

Given local factors of an admissible irreducible, the coset traces on a box
are products of the local coset traces. This uses the slice partial trace
after separating off averaging on one factor.

In particular the local factors determine the isomorphism class.
-/

noncomputable section

namespace Rep

open Module Filter
open scoped Topology

namespace ProductPf

open OAI.NumberTheory.Transcendence.Modularity

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {K U : ∀ i, Subgroup (G i)}
  {π : Rep.{0} ℂ (R.RP K)} {σ : ∀ i, Rep.{0} ℂ (G i)}


/-- The box omitting one coordinate. -/
def restBox (K U : ∀ i, Subgroup (G i)) (i : ι) : Subgroup (R.RP K) :=
  R.box K U ⊓ (R.eval K i).ker

theorem at_rest {i : ι} {g : R.RP K} (hg : g ∈ restBox K U i) : g i = 1 :=
  (R.eval_apply ..).symm.trans hg.2

theorem box_split (i : ι) {g : R.RP K} (hg : g ∈ R.box K U) :
    ∃ a ∈ U i, ∃ w ∈ restBox K U i, g = R.single K i a * w := by
  have ha := (R.mem_box ..).mp hg i
  have hs := (R.single_mem_box K U i _).mpr ha
  refine ⟨g i,ha,(R.single K i (g i))⁻¹ * g, ⟨(R.box K U).mul_mem ((R.box K U).inv_mem hs) hg, ?_⟩, by simp⟩
  simp

def restFixed (π : Rep.{0} ℂ (R.RP K)) (U : ∀ i, Subgroup (G i))
    (i : ι) : (π.pull (R.single K i)).Sub where
  toSubmodule := π.Fixed (restBox K U i)

  apply_mem_toSubmodule a x hx :=
    π.mem_Fixed.mpr fun g hg =>
      ((awayEnd π g (at_rest hg)).map_ρ a x).trans (congrArg _ (π.mem_Fixed.mp hx g hg))

theorem fixed_split (i : ι) (x : π) :
    x ∈ π.Fixed (R.box K U) ↔
      x ∈ π.Fixed (restBox K U i) ∧ x ∈ (π.pull (R.single K i)).Fixed (U i) := by
  rw [mem_Fixed, mem_Fixed, mem_Fixed]
  refine ⟨fun h => ⟨fun g hg => h g hg.1,
    fun a ha => h _ ((R.single_mem_box ..).mpr ha)⟩, ?_⟩
  rintro ⟨hw,ha⟩ g hg
  obtain ⟨a,ha',w,hw',rfl⟩ := box_split i hg
  rw [map_mul, End.mul_apply, hw w hw']
  exact ha a ha'

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

section Split

variable [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {i : ι} (hp : π.IsSmooth)
  (hr : IsCompact (restBox K U i : Set (R.RP K)))

include hp hr

local notation "πi" => π.pull (R.single K i)

/-- Averaging away from i as a local intertwiner. -/
def restAvg : (πi).Hom' πi := by
  refine hom _ _ (π.avg (restBox K U i)) ?_
  intro a x
  symm
  refine hp.map_avg hr hp ((πi).ρ a) (fun w hw y => ?_) x
  exact ((awayEnd π w (at_rest hw)).map_ρ a y).symm

theorem avg_split (hu : IsCompact (U i : Set (G i)))
    (hb : IsCompact (R.box K U : Set (R.RP K))) :
    π.avg (R.box K U) = (πi).avg (U i) ∘ₗ (restAvg hp hr).toLinearMap := by
  have hi := hp.pull (R.continuous_single K i)
  symm
  refine hp.eq_avg hb _ ?_ ?_
  · intro g hg x
    obtain ⟨a,ha,w,hw,rfl⟩ := box_split i hg
    change (πi).avg _ (restAvg hp hr (π.ρ _ x)) = (πi).avg _ (restAvg hp hr x)
    rw [map_mul, End.mul_apply, ← pull_ρ, (restAvg hp hr).map_ρ, (πi).avg_ρ ha]
    exact congrArg _ (π.avg_ρ hw x)
  · intro x hx
    obtain ⟨hw,ha⟩ := (fixed_split i x).mp hx
    change (πi).avg _ (π.avg _ x) = x
    rw [hp.avg_of_mem hr hw, hi.avg_of_mem hu ha]

end Split

section

variable [Fact (∀ i, IsOpen (K i : Set (G i)))] [∀ i, T2Space (G i)]

/-- Varying one coordinate, the global trace is a constant times the local one. -/
theorem vary (hp : π.IsAdm) {i : ι} (hf : π.HasFactor (R.single K i) (σ i))
    (hu : (U i).IsCO) (hb : (R.box K U).IsCO)
    (hn : Nontrivial ((σ i).Fixed (U i))) (w : R.RP K) (hw : w i = 1) :
    ∃ c, ∀ a, π.cosetTrace (R.single K i a * w) (R.box K U) =
      (σ i).cosetTrace a (U i) * c := by
  have hr : IsCompact (restBox K U i : Set (R.RP K)) :=
    hb.isCompact.inter_right (isClosed_eq (R.continuous_eval K i) continuous_const)
  let k := (restAvg hp.smooth hr).comp' (awayEnd π w hw)
  let B : End ℂ (multSub (σ i) (restFixed π U i)) :=
    (Rep.compHom _ _ _ k).restrict fun {f} _ y => π.avg_mem _ (π.ρ w (f y))
  have hs := hp.smooth.pull (R.continuous_single K i)
  have := hp.finite _ hb.isOpen
  have := hf.ai.adm.finite _ hu.isOpen
  refine ⟨LinearMap.trace ℂ _ B, fun a => partial_trace hf
    (W := restFixed π U i)
    (fun x => (fixed_split i x).trans (and_congr_right' (hf.mem_fixed_iff (U i) x)))
    (π.cosetEnd _ _) ((σ i).cosetEnd a _) B (fun b f => Subtype.ext ?_)⟩
  change π.avg (R.box K U) (π.ρ (R.single K i a * w) (f.val b)) =
    (B f).val ((σ i).avg (U i) ((σ i).ρ a b))
  rw [(B f).val.map_avg hf.ai.smooth hs hu.isCompact, (B f).val.map_ρ,
    avg_split hp.smooth hr hu.isCompact hb.isCompact, LinearMap.comp_apply,
    map_mul, End.mul_apply, ← pull_ρ]
  exact congrArg _ ((restAvg hp.smooth hr).map_ρ a _)

end

variable [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]
variable (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
  (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
include hp hK hf
variable (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i)
include hu he

public theorem cosetTrace_box (g : R.RP K) :
    π.cosetTrace g (R.box K U) = ∏ᶠ i, (σ i).cosetTrace (g i) (U i) := by
  classical
  have := openFact hK
  have hb := R.box_co K U he hu
  let d i := finrank ℂ ((σ i).Fixed (U i))
  let t i (a : G i) := (σ i).cosetTrace a (U i)
  have one (i) (a : G i) (ha : a ∈ U i) : t i a = (d i : ℂ) :=
    (by simpa using (σ i).cosetTrace_mul_right 1 ha :
      t i a = (σ i).cosetTrace 1 (U i)).trans ((hf i).ai.adm.cosetTrace_one (hu i))
  obtain ⟨T,hd,hg⟩ : ∃ T : Finset ι, (∀ i ∉ T, d i = 1) ∧ (∀ i ∉ T, g i ∈ U i) := by
    have h : ∀ᶠ i in cofinite, d i = 1 ∧ g i ∈ U i := by
      filter_upwards [eventually_fixed_line hp hK hf he, g.property, he] with i h hx hi
      exact ⟨h,hi ▸ hx⟩
    have hn : {i | ¬ (d i = 1 ∧ g i ∈ U i)}.Finite := h
    refine ⟨hn.toFinset,?_⟩
    rw [← forall_and]
    intro i
    rw [← forall_and]
    simp
  change _ = ∏ᶠ i, t i (g i)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (fun i hi => by
    by_contra h
    exact hi (show t i (g i) = 1 by rw [one i _ (hg i h), hd i h, Nat.cast_one]))]
  by_cases hn : ∀ i, (σ i).Fixed (U i) ≠ ⊥
  swap
  · have hz : π.Fixed (R.box K U) = ⊥ :=
      not_ne_iff.mp (mt (fixed_box_ne_bot hp hK hf hu he).mp hn)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have : Subsingleton ((σ i).Fixed (U i)) := by rw [hi]; infer_instance
    have : Subsingleton (π.Fixed (R.box K U)) := by rw [hz]; infer_instance
    have hiT : i ∈ T := by
      by_contra h
      exact Nat.zero_ne_one ((show d i = 0 from finrank_zero_of_subsingleton).symm.trans (hd i h))
    rw [π.cosetTrace_zero]
    exact (Finset.prod_eq_zero hiT ((σ i).cosetTrace_zero ..)).symm
  suffices h : ∀ S ⊆ T, ∀ g : R.RP K, (∀ i ∉ S, g i ∈ U i) →
      π.cosetTrace g (R.box K U) = ∏ i ∈ T, t i (g i) from h T le_rfl g hg
  clear hg g
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ g hg
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const] at hg
    have eq := π.cosetTrace_mul_right 1 ((R.mem_box ..).mpr hg)
    rw [one_mul, hp.adm.cosetTrace_one hb, finrank_fixed_box hp hK hf hu he] at eq
    change _ = ((∏ᶠ i, d i : ℕ) : ℂ) at eq
    rw [eq, finprod_eq_prod_of_mulSupport_subset d (s := T)
        (fun i hi => by by_contra h; exact hi (hd i h)), Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => (one i _ (hg i)).symm
  | @insert i S hi ih =>
    intro hS g hg
    obtain ⟨hiT,hS'⟩ := Finset.insert_subset_iff.mp hS
    let w := (R.single K i (g i))⁻¹ * g
    have hw : w i = 1 := by simp [w]
    have hw' (j) (h : j ≠ i) : w j = g j := by simp [w,h]
    have hwS (j) (hj : j ∉ S) : w j ∈ U j := by
      rcases eq_or_ne j i with rfl|h
      · rw [hw]; exact Subgroup.one_mem _
      · rw [hw' j h]; exact hg j (by simp [h,hj])
    have hni := Submodule.nontrivial_iff_ne_bot.mpr (hn i)
    obtain ⟨c,hc⟩ := vary hp.adm (hf i) (hu i) hb hni w hw
    have h1 := hc 1
    rw [map_one, one_mul, ih hS' w hwS, ← Finset.mul_prod_erase _ _ hiT, hw] at h1
    have hprod : c = ∏ j ∈ T.erase i, t j (w j) :=
      mul_left_cancel₀ (((hf i).ai.adm.cosetTrace_one_ne_zero (hu i)).mpr hni) h1.symm
    have ha := hc (g i)
    rw [show R.single K i (g i) * w = g by simp [w]] at ha
    rw [ha,hprod, ← Finset.mul_prod_erase T _ hiT]
    exact congrArg (t i (g i) * ·) (Finset.prod_congr rfl fun j hj => by
      rw [hw' j (Finset.mem_erase.mp hj).1])

omit hu he

public theorem isEquiv_of_single {τ : Rep.{0} ℂ (R.RP K)}
    (ht : τ.IsAI) (hf' : ∀ i, τ.HasFactor (R.single K i) (σ i)) :
    π.IsEquiv τ := by
  have := openFact hK
  have := R.loc_compact K hK
  refine isEquiv_of_cosetTrace hp.adm hp.ss ht.adm ht.ss (fun L hL g => ?_)
  obtain ⟨U,⟨hu,he,-⟩,hle⟩ := (R.box_basis K hK).mem_iff.mp hL.nhds
  have hb := R.box_co K U he hu
  have := hL.compactSpace
  let J := (R.box K U).subgroupOf L
  have := J.quotient_finite_of_isOpen (hb.isOpen.preimage continuous_subtype_val)
  let := Fintype.ofFinite (L ⧸ J)
  let r (i : L ⧸ J) : L := i.out
  have hr : Function.Bijective (fun i => (r i : L ⧸ J)) := by
    rw [show (fun i => (r i : L ⧸ J)) = id from funext fun i => i.out_eq']
    exact Function.bijective_id
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := L ⧸ J)))
  rw [← hp.adm.cosetTrace_partition hL hb hle r hr,
      ← ht.adm.cosetTrace_partition hL hb hle r hr]
  simp only [cosetTrace_box hp hK hf hu he, cosetTrace_box ht hK hf' hu he]

omit hp hK hf

public theorem cosetTrace_pi [Fintype ι] [DecidableEq ι] {π : Rep.{0} ℂ (∀ i, G i)}
    (hp : π.IsAI) (hf : ∀ i, π.HasFactor (MonoidHom.mulSingle G i) (σ i))
    (hu : ∀ i, (U i).IsCO) (g : ∀ i, G i) :
    π.cosetTrace g (Subgroup.pi Set.univ U) = ∏ i, (σ i).cosetTrace (g i) (U i) := by
  have := openFact hu
  let e : R.RP U ≃ₜ* (∀ i, G i) := {
    toFun := fun x => x
    invFun := fun y => ⟨y, by simp [cofinite_eq_bot]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_pi fun i => RestrictedProduct.continuous_eval i
    continuous_invFun := R.continuous_of_eventually U (fun i => continuous_apply i)
      (by simp [cofinite_eq_bot])
  }
  let f : R.RP U →* (∀ i, G i) := e.toMulEquiv
  have hp' : (π.pull f).IsAI := hp.pullEquiv e
  have hf' (i) : (π.pull f).HasFactor (R.single U i) (σ i) := by
    apply (hasFactor_comp_iff ..).mp
    have eq : f.comp (R.single U i) = MonoidHom.mulSingle G i := by
      ext x j
      change R.single U i x j = Pi.mulSingle i x j
      rcases eq_or_ne j i with rfl|h
      · rw [R.single_same, Pi.mulSingle_eq_same]
      · rw [R.single_ne U h, Pi.mulSingle_eq_of_ne h]
    rw [eq]
    exact hf i
  have eq : (R.box U U).map f = Subgroup.pi Set.univ U := by
    ext y
    rw [Subgroup.mem_map, Subgroup.mem_pi]
    exact ⟨by rintro ⟨x,hx,rfl⟩ i _; exact (R.mem_box ..).mp hx i,
      fun h => ⟨e.symm y,(R.mem_box ..).mpr (fun i => h i (Set.mem_univ _)),rfl⟩⟩
  have he : ∀ᶠ i in cofinite, U i = U i := .of_forall fun _ => rfl
  have hb := R.box_co U U he hu
  change π.cosetTrace (f (e.symm g)) _ = _
  rw [← eq, ← hp.smooth.cosetTrace_pull (i := f) e.continuous hb.isCompact,
    cosetTrace_box hp' hu hf' hu he]
  exact finprod_eq_prod_of_mulSupport_subset _ fun _ _ => Finset.mem_univ _

end ProductPf

end Rep
