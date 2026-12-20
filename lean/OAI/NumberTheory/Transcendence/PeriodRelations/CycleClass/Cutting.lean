module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FiniteIntersection
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Bertini
public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink

/-!
# Cutting cycles

We deduce `Cutting`:

* good cuts of a prime cycle to a finite nonempty reduced scheme, by
  complete-intersection Bertini;
* comparison of degrees of cuts across a generically finite map, by
  pulling back a good cut supported inside a finite-flat open. The
  finite scheme on the source side needn't be reduced.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open BettiCycles
open AlgebraicGeometry CategoryTheory
open Scheme.Hom Scheme.IdealSheafData

variable {k : Type} [Field k] {X Y : SchFT k}
  {ι : Type} [Fintype ι] {n : ℕ}

lemma MultiCut.degree_eq_finrank [IsAlgClosed k] {x : X.X} {L : X.X.Line}
    (c : MultiCut x L n) (j : Y ⟶ X) [IsClosedImmersion j.hom]
    (h : c.I = j.hom.ker) [IsFinite Y.π] (p : Sp k) :
    c.degree = Y.π.finrank p := by
  have := Y.π.finite_of_isFinite_field
  let := Fintype.ofFinite Y.X
  rw [← Nat.cast_inj (R := ℕ∞), finrank_field, degree, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun y _ => j.hom y) (fun y _ => ?_)
    (fun _ _ _ _ e => j.hom.injective e) ?_ (fun y _ => ?_)
  · rw [mem_points, h, mem_support_ker]
    exact Set.mem_range_self _
  · intro x hx
    rw [mem_points, h, mem_support_ker] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, Finset.mem_univ _, rfl⟩
  · rw [ENat.natCast_toNat (c.finite_length _).ne, h, colength_ker]

namespace Cutting

section Closure

variable (x : X.X)

/-- Reduced closure of a point. -/
def V : SchFT k := X.closedSub (pointIdeal x)

def incl : V x ⟶ X := X.closedImm (pointIdeal x)

instance : IsClosedImmersion (incl x).hom :=
  inferInstanceAs (IsClosedImmersion (X.closedImm _).hom)

lemma ker_incl : (incl x).hom.ker = pointIdeal x := X.ker_closedImm _

lemma range_incl : Set.range (incl x).hom = closure {x} := by
  ext y
  rw [← mem_support_ker, ker_incl, support_pointIdeal]
  rfl

lemma incl_le (y) : (incl x).hom y ≤ x :=
  specializes_iff_mem_closure.mpr ((range_incl x).le (Set.mem_range_self y))

lemma exists_pt : ∃ y, (incl x).hom y = x :=
  (range_incl x).ge (subset_closure rfl)

def η : (V x).X := (exists_pt x).choose

lemma incl_η : (incl x).hom (η x) = x :=
  (exists_pt x).choose_spec

lemma le_η (y) : y ≤ η x := by
  apply (incl x).hom.isEmbedding.isInducing.specializes_iff.mp
  rw [incl_η]
  exact incl_le x _

lemma max_η : IsMax (η x) := fun _ _ => le_η x _

instance : IsIntegral (V x).X := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced, irreducibleSpace_def]
  constructor
  · have h : closure {η x} = ⊤ :=
      Set.eq_univ_of_forall fun y => specializes_iff_mem_closure.mp (le_η x y)
    exact h ▸ isIrreducible_singleton.closure
  · change IsReduced (pointIdeal x).subscheme
    unfold pointIdeal
    infer_instance

instance [IsProper X.π] : IsProper (V x).π := by
  rw [← (incl x).over]
  infer_instance

lemma height_η : Order.height (η x) = Order.height x :=
  ((incl x).hom.height_of_isClosedImmersion _).symm.trans (by rw [incl_η])

lemma comap_point (f : X ⟶ Y) :
    (pointIdeal (f.hom x)).comap f.hom ≤ pointIdeal x := by
  have : IsReduced (pointIdeal x).subscheme :=
    inferInstanceAs (IsReduced (V x).X)
  rw [le_iff_support, support_comap, support_pointIdeal, support_pointIdeal]
  exact fun _ hz => specializes_iff_mem_closure.mp
    ((specializes_iff_mem_closure.mpr hz).map f.hom.continuous)

def Vmap (f : X ⟶ Y) : V x ⟶ V (f.hom x) :=
  f.closedSub _ _ (comap_point x f)

lemma Vmap_incl (f : X ⟶ Y) :
    (Vmap x f).hom ≫ (incl _).hom = (incl x).hom ≫ f.hom := by
  rw [← SFT.comp_hom, ← SFT.comp_hom]
  exact congrArg SFT.Hom.hom (f.closedSub_imm ..)

lemma Vmap_η (f : X ⟶ Y) : (Vmap x f).hom (η x) = η (f.hom x) := by
  apply (incl (f.hom x)).hom.injective
  rw [incl_η, ← comp_apply, Vmap_incl, comp_apply, incl_η]

end Closure

/-- Cutting a closed subscheme by an ambient ideal gives the sum ideal. -/
lemma ker_cut {A B C : Scheme} (i : B ⟶ A) (j : C ⟶ B)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (J : A.IdealSheafData) (hj : j.ker = J.comap i) :
    (j ≫ i).ker = i.ker ⊔ J := by
  let I := i.ker ⊔ J
  apply le_antisymm
  · let p := IsClosedImmersion.lift i I.subschemeι (by rw [ker_subschemeι]; exact le_sup_left)
    have hp : p ≫ i = I.subschemeι := IsClosedImmersion.lift_fac ..
    have h : j.ker ≤ p.ker := by
      rw [hj, ← comap_eq_bot_iff, ← comap_comp, hp, comap_eq_bot_iff, ker_subschemeι]
      exact le_sup_right
    have hq : IsClosedImmersion.lift j p h ≫ j ≫ i = I.subschemeι := by
      rw [IsClosedImmersion.lift_fac_assoc, hp]
    exact le_trans (le_ker_comp (IsClosedImmersion.lift j p h) _)
      (by rw [hq, ker_subschemeι])
  · refine sup_le (le_ker_comp j i) ?_
    rw [← comap_eq_bot_iff, comap_comp, ← hj, comap_eq_bot_iff]
variable (x : X.X) (T : System X ι) (a : Fin n → ι → k)

private def J : (V x).X.IdealSheafData :=
  (T.pull (incl x)).zeros a

private theorem eq_J : J x T a = (T.zeros a).comap (incl x).hom :=
  T.zeros_pull (incl x) a

private def Z : SchFT k := (V x).closedSub (J x T a)

private def j : Z x T a ⟶ V x := (V x).closedImm _

private def total : Z x T a ⟶ X := j x T a ≫ incl x

private instance : IsClosedImmersion (j x T a).hom :=
  inferInstanceAs (IsClosedImmersion ((V x).closedImm _).hom)

private instance : IsClosedImmersion (total x T a).hom :=
  inferInstanceAs (IsClosedImmersion ((j x T a).hom ≫ (incl x).hom))

private lemma ker_j : (j x T a).hom.ker = J x T a := (V x).ker_closedImm _

private lemma ker_total : (total x T a).hom.ker = pointIdeal x ⊔ T.zeros a :=
  (ker_cut (incl x).hom (j x T a).hom _ ((ker_j ..).trans (eq_J ..))).trans
    (congrArg (· ⊔ _) (ker_incl x))

private structure Good : Prop where
  finite : IsFinite (Z x T a).π
  smooth (z : (Z x T a).X) : (V x).π.SmoothAt ((j x T a).hom z)

variable {x T a}

private lemma Good.multi (h : Good x T a) (hx : Order.height x = n) :
    ∃ c : MultiCut x T.line n, c.I = (total x T a).hom.ker := by
  refine ⟨⟨hx, _, fun i => T.reg_eval (a i), (total x T a).hom.ker, ?_, ?_, ?_⟩, rfl⟩
  · intro y
    rw [ker_total, stalk_sup, T.stalk_zeros]
  · intro y hy
    obtain ⟨z, rfl⟩ := ((total x T a).hom.mem_support_ker _).mp hy
    have := h.finite
    have := (Z x T a).π.discrete_of_isFinite_field
    rw [← Set.image_singleton]
    exact (total x T a).hom.isClosedMap _ isClosed_singleton
  · intro y hy
    obtain ⟨z, rfl⟩ := ((total x T a).hom.mem_support_ker _).mp hy
    have := (h.smooth z).isRegularLocalRing
    let v := (j x T a).hom z
    change IsRegularLocalRing (_ ⧸ (pointIdeal x).stalk ((incl x).hom v))
    rw [← ker_incl, stalk_ker]
    exact IsRegularLocalRing.of_ringEquiv (R := (V x).X.Os v)
      (RingHom.quotientKerEquivOfSurjective
      (SurjectiveOnStalks.stalkMap_surjective (incl x).hom v)).symm

private lemma choose [Infinite k] [PerfectField k] [IsProper X.π]
    (ha : T.line.IsAmple) (hm : T.GivesMono)
    (hx : Order.height x = n)
    {U : (V x).X.Opens} (hu : η x ∈ U) :
    ∃ a : Fin n → ι → k, Good x T a ∧ IsReduced (Z x T a).X ∧
      Nonempty (Z x T a).X ∧ ∀ z, (j x T a).hom z ∈ U := by
  have he := (height_η x).trans hx
  have sm := (V x).π.smoothAt_of_isMax (max_η x)
  have dim : (V x).π.rdim (η x) = n :=
    Nat.cast_injective (R := ℕ∞) ((sm.rdim_eq_of_isMax (max_η x)).trans he)
  obtain ⟨W, hw, ho, hη⟩ := mem_nhds_iff.mp
    ((sm.eventually.and sm.eventually_rdim).and (U.isOpen.eventually_mem hu))
  have low (v) (hv : v ∉ W) : Order.height v < n := by
    have hlt : v < η x :=
      lt_of_le_not_ge (le_η x _) (fun h => hv (Specializes.mem_open h ho hη))
    exact (ENat.add_one_le_iff ((V x).π.height_lt_top v).ne).mp
      ((Order.height_add_one_le hlt).trans_eq he)
  have mono := hm.pull (incl x)
  obtain ⟨a, sub, hsm, hd⟩ := ((T.pull (incl x)).smooth ho
    (fun _ hv => (hw hv).1.1) (fun v _ => mono.jet v) mono.gen 0 low
    (fun _ hv => (hw hv).1.2.trans (dim.trans (zero_add n).symm))).exists
  change Smooth (Z x T a).π at hsm
  have : LocallyQuasiFinite (Z x T a).π :=
    (lqf_iff_all _).mpr fun z => (((Z x T a).π.smoothAt z).etaleAt (hd z)).quasiFiniteAt
  have hj (z) : (j x T a).hom z ∈ W :=
    sub ((J x T a).range_subschemeι.le (Set.mem_range_self _))
  refine ⟨a, ⟨.of_locallyQuasiFinite _, fun z => (hw (hj z)).1.1⟩,
    Smooth.isReduced (Z x T a).π, ?_, fun z => (hw (hj z)).2⟩
  exact (T.pull (incl x)).nonempty (ha.pull_affine _) inferInstance
    (dim ▸ sm.rdim_le) _

private lemma pull (f : X ⟶ Y) (x : X.X) (T : System Y ι) (a : Fin n → ι → k) :
    ∃ g : Z x (T.pull f) a ⟶ Z (f.hom x) T a,
      IsPullback (j _ _ _).hom g.hom (Vmap x f).hom (j _ _ _).hom := by
  have h : J x (T.pull f) a = (J (f.hom x) T a).comap (Vmap x f).hom := by
    rw [eq_J, T.zeros_pull, eq_J, ← comap_comp, ← comap_comp, Vmap_incl]
  unfold Z j
  rw [h]
  exact ⟨_, ((Vmap x f).isPullback_closedSub _).flip⟩

theorem assemblyStep : Cutting where
  section_exists {k} _ _ {X} hp {x} _ ha _ hx {U} hu := by
    obtain ⟨ι, _, T, rfl, hm⟩ := System.exists_mono ha
    obtain ⟨a, h, _, ⟨z⟩, hw⟩ := choose ha.isAmple hm hx (U := (incl x).hom ⁻¹ᵁ U)
      (show (incl x).hom (η x) ∈ U by rwa [incl_η])
    obtain ⟨c, he⟩ := h.multi hx
    refine ⟨c, ?_⟩
    rw [he]
    let p := (total x T a).hom
    refine ⟨?_, ⟨p z, (p.mem_support_ker _).mpr (Set.mem_range_self _)⟩,
      isReduced_of_isOpenImmersion (inv p.toImage)⟩
    intro y hy
    obtain ⟨w, rfl⟩ := (p.mem_support_ker _).mp hy
    exact hw w
  scaled {k} _ _ {X Y} hp hq f {x} _ ha _ hx hy := by
    obtain ⟨ι, _, T, rfl, hm⟩ := System.exists_mono ha
    have : IsProper (Vmap x f).hom :=
      (IsProper.comp_iff (g := (V (f.hom x)).π)).mp (by rw [(Vmap x f).over]; infer_instance)
    have cmp := (Vmap x f).hom.genericFiniteFlat (V (f.hom x)).π (max_η x)
      (by rw [Vmap_η]; exact max_η _)
      (by rw [Vmap_η, height_η, height_η, hx, hy])
    rw [Vmap_η, (Vmap x f).over,
      residueDegree_square _ _ _ _ (Vmap_incl x f).symm, incl_η] at cmp
    obtain ⟨pos, U, hu, sm, ff⟩ := cmp
    obtain ⟨a, good, -, ⟨z⟩, hw⟩ := choose ha.isAmple hm hy hu
    obtain ⟨g, sq⟩ := pull f x T a
    obtain ⟨_, _, rank⟩ := ff sq hw
    have := good.finite
    have good' : Good x (T.pull f) a := by
      refine ⟨by rw [← g.over]; infer_instance, fun w => sm _ ?_⟩
      rw [← comp_apply, sq.w, comp_apply]
      exact hw _
    have := good'.finite
    obtain ⟨c, hc⟩ := good'.multi hx
    obtain ⟨d, hd⟩ := good.multi hy
    have pd : 0 < d.degree := d.degree_pos (by
      rw [hd]
      exact ⟨_, (mem_support_ker _ _).mpr (Set.mem_range_self z)⟩)
    have e : c.degree = d.degree * f.hom.residueDegree x := by
      rw [c.degree_eq_finrank _ hc default, d.degree_eq_finrank _ hd default, ← g.over]
      exact finrank_comp _ _ _ fun v _ => rank v
    exact ⟨c, d, e.symm ▸ Nat.mul_pos pd pos, pd, e⟩

end Cutting

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
