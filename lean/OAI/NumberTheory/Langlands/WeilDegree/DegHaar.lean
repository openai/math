module

public import OAI.NumberTheory.Langlands.KernelDefs
import OAI.MeasureTheory.Langlands.OpenSubgroupHaar

/-! Degree Haar under finite-index extension. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeilDegree

open MeasureTheory.Langlands

open _root_.MeasureTheory Topology

lemma relIndex_cover {G : Type*} [Group G] {H K N : Subgroup G}
    (h : H ≤ N) (hc : ∀ x ∈ N, ∃ y ∈ H, y⁻¹*x ∈ K) :
    K.relIndex H = K.relIndex N := by
  let u : H → N := Subgroup.inclusion h
  let e : H ⧸ K.subgroupOf H → N ⧸ K.subgroupOf N :=
    Quotient.lift (fun y => QuotientGroup.mk (u y))
      (fun _ _ he => QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := K.subgroupOf H)).mp he))
  apply Nat.card_congr
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b
    induction a using QuotientGroup.induction_on with | _ y =>
    induction b using QuotientGroup.induction_on with | _ z =>
    change QuotientGroup.mk (u y) = (QuotientGroup.mk (u z) : N ⧸ K.subgroupOf N) → _
    rw [QuotientGroup.eq, QuotientGroup.eq]
    exact id
  · intro a
    induction a using QuotientGroup.induction_on with | _ x =>
    obtain ⟨y,hy,hk⟩ := hc x x.property
    exact ⟨QuotientGroup.mk (⟨y,hy⟩ : H), QuotientGroup.eq.mpr hk⟩

variable {W U : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group U] [TopologicalSpace U] [WeilDegree U]

public theorem Compatible.index_eq {f : W →* U} (hf : Compatible f) :
    f.range.index = f.range.relIndex (inertia U) * hf.d := by
  let π : U →* Multiplicative (ZMod hf.d) :=
    { toFun := fun x => .ofAdd (deg x)
      map_one' := by simp
      map_mul' := by simp }
  have hp : Function.Surjective π := by
    intro n
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective n.toAdd
    obtain ⟨x,rfl⟩ := (deg_surjective (W := U)) j
    exact ⟨x, Multiplicative.toAdd.injective hj⟩
  have : NeZero hf.d := ⟨hf.d_pos.ne'⟩
  have hi : π.ker.index = hf.d := by
    rw [Subgroup.index_ker, π.range_eq_top_of_surjective hp, Subgroup.card_top]
    change Nat.card (ZMod hf.d) = _
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have he (x) : x ∈ π.ker ↔ (hf.d : ℤ) ∣ deg x :=
    ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have hk : f.range ≤ π.ker := by
    rintro _ ⟨y,rfl⟩
    rw [he,hf.deg_eq]
    exact dvd_mul_right ..
  have hl : inertia U ≤ π.ker := by
    intro x hx
    rw [he, (mem_inertia U).mp hx]
    exact dvd_zero _
  rw [← Subgroup.relIndex_mul_index hk, hi, relIndex_cover hl]
  intro x hx
  obtain ⟨j,hj⟩ := (he x).mp hx
  obtain ⟨z,rfl⟩ := (deg_surjective (W := W)) j
  refine ⟨x / f z, ?_, ?_⟩
  · rw [mem_inertia, deg_div, hf.deg_eq, hj, sub_self]
  · exact ⟨z, by simp [div_eq_mul_inv]⟩

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace U] [BorelSpace U]

-- As in KernelExtension, but here we don't need upper ramification.
lemma degHaar_rep (x : W) :
    degHaar W (deg x) = (subHaar (inertia W)).map (x * ·) := by
  have h : (frob W ^ deg x)⁻¹ * x ∈ inertia W := by simp
  unfold degHaar
  conv_lhs => rw [← map_mul_subHaar h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext; simp [mul_assoc]

public theorem Compatible.degHaar_map {f : W →ₜ* U} (hf : Compatible f.toMonoidHom)
    (ho : IsOpen (Set.range f)) (e : ℕ) (he : f.toMonoidHom.range.index = e * hf.d) (j : ℤ) :
    (degHaar W j).map f = e • (degHaar U (hf.d * j)).restrict (Set.range f) := by
  rw [hf.index_eq, mul_left_inj' hf.d_pos.ne'] at he
  have hm : inertia W = (inertia U).comap f.toMonoidHom :=
    Subgroup.ext (fun _ => hf.inertia_iff.symm)
  have hi : (subHaar (inertia W)).map f = e • (subHaar (inertia U)).restrict (Set.range f) := by
    rw [map_subHaar _ compact_ker, hm, Subgroup.map_comap_eq, inf_comm,
      subHaar_inf compact_ker ho, he]
    rfl
  obtain ⟨x,rfl⟩ := (deg_surjective (W := W)) j
  have hr : (f x * ·) ⁻¹' (Set.range f) = Set.range f :=
    Set.ext fun _ => f.toMonoidHom.range.mul_mem_cancel_left ⟨x,rfl⟩
  rw [degHaar_rep, Measure.map_map (by fun_prop) (by fun_prop),
      show f ∘ (x * ·) = (f x * ·) ∘ f from funext (map_mul f _),
      ← Measure.map_map (by fun_prop) (by fun_prop), hi, Measure.map_smul _ (by fun_prop),
      ← show deg (f x) = _ from hf.deg_eq x, degHaar_rep,
      Measure.restrict_map (by fun_prop) ho.measurableSet, hr]

end OAI.NumberTheory.Langlands.WeilDegree
