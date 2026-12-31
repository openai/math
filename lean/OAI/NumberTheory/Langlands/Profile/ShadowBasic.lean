module

public import OAI.NumberTheory.Langlands.Profile.Shadow

/-! Basic operations on compact roofs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Set TimeGroup Function

variable {G : Type*}

section

theorem grow_mono [Mul G] {S S' T T' : Set (TimeGroup G × ℝ)}
    (h : S ⊆ S') (k : T ⊆ T') : grow S T ⊆ grow S' T' := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨_, h hx, _, k hy, rfl⟩

variable [Group G] (p q r : TimeGroup G × ℝ)

theorem rise_assoc : rise (rise p q) r = rise p (rise q r) := by
  simp only [rise, mul_assoc, scale_mul, Prod.mk.injEq, true_and]
  rw [add_div, add_assoc, mul_comm (scale p.1), div_div]

theorem grow_assoc (S T U : Set (TimeGroup G × ℝ)) :
    grow (grow S T) U = grow S (grow T U) :=
  image2_assoc rise_assoc

@[simp] theorem rise_id_left : rise (1, 0) p = p := by simp [rise]
@[simp] theorem rise_id_right : rise p (1, 0) = p := by simp [rise]
@[simp] theorem reflect_reflect : reflect (reflect p) = p := by
  simp [reflect, scale_ne_zero]

theorem reflect_rise : reflect (rise p q) = rise (reflect q) (reflect p) := by
  simp only [reflect, rise, scale_mul, scale_inv, mul_inv_rev, Prod.mk.injEq, true_and]
  have := scale_ne_zero p.1
  rw [div_inv_eq_mul]
  field_simp
  ring
theorem reflect_grow (S T : Set (TimeGroup G × ℝ)) :
    reflect '' grow S T = grow (reflect '' T) (reflect '' S) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hy, _, mem_image_of_mem _ hx, (reflect_rise ..).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hy, _, hx, rfl⟩, reflect_rise ..⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

@[fun_prop] theorem continuous_reflect : Continuous (reflect (G := G)) := by
  unfold reflect
  fun_prop

@[fun_prop] theorem continuous_rise {X : Type*} [TopologicalSpace X]
    {f g : X → TimeGroup G × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => rise (f t) (g t)) := by
  unfold rise
  fun_prop (disch := exact fun _ => scale_ne_zero _)

end
variable [TopologicalSpace G]

/-- Compact downward closed regions at nonnegative heights. -/
structure IsRoof (S : Set (TimeGroup G × ℝ)) : Prop where
  compact : IsCompact S
  nonneg {p} : p ∈ S → 0 ≤ p.2
  shrink {p} : p ∈ S → ∀ c ∈ Icc (0 : ℝ) 1, (p.1, c * p.2) ∈ S

namespace IsRoof

variable {S T : Set (TimeGroup G × ℝ)} (hS : IsRoof S)

include hS

theorem down {p} (hp : p ∈ S) {t} (ht : t ∈ Icc 0 p.2) : (p.1, t) ∈ S := by
  rcases ht.2.eq_or_lt with e|e
  · simpa only [e]
  have hp0 : 0 < p.2 := lt_of_le_of_lt ht.1 e
  simpa only [div_mul_cancel₀ _ hp0.ne'] using
    hS.shrink hp (t / p.2) ⟨div_nonneg ht.1 hp0.le, (div_le_one hp0).mpr ht.2⟩

section
variable [Group G] [IsTopologicalGroup G]

theorem grow (hT : IsRoof T) : IsRoof (grow S T) where
  compact := by
    rw [Profile.grow, ← image_prod]
    exact (hS.compact.prod hT.compact).image (continuous_rise continuous_fst continuous_snd)
  nonneg := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact add_nonneg (hS.nonneg hx) (div_nonneg (hT.nonneg hy) (scale_pos _).le)
  shrink := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ c hc
    refine ⟨_, hS.shrink hx c hc, _, hT.shrink hy c hc, ?_⟩
    simp [rise]; ring
end

private theorem bdd (x : TimeGroup G) : BddAbove (insert 0 {t | (x, t) ∈ S}) := by
  apply BddAbove.insert
  refine (hS.compact.image continuous_snd).bddAbove.mono ?_
  exact fun t ht => ⟨(x, t), ht, rfl⟩

theorem roof_nonneg (x) : 0 ≤ roof S x :=
  le_csSup (hS.bdd x) (mem_insert ..)

theorem le_roof {p} (hp : p ∈ S) : p.2 ≤ roof S p.1 :=
  le_csSup (hS.bdd p.1) (mem_insert_of_mem _ hp)

variable [T2Space G]

theorem roof_mem {x} (h : 0 < roof S x) : (x, roof S x) ∈ S := by
  have hcl : IsClosed (insert 0 {t | (x, t) ∈ S}) := by
    rw [← singleton_union]
    exact isClosed_singleton.union (hS.compact.isClosed.preimage (continuous_const.prodMk continuous_id))
  exact (hcl.csSup_mem (insert_nonempty ..) (hS.bdd x)).resolve_left (Ne.symm h.ne)
theorem usc_roof : UpperSemicontinuous (roof S) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro t
  by_cases ht : 0 < t
  · have : roof S ⁻¹' Ici t = (fun x => (x, t)) ⁻¹' S := by
      ext x
      change t ≤ roof S x ↔ _
      exact ⟨fun h => hS.down (hS.roof_mem (ht.trans_le h)) ⟨ht.le, h⟩, fun h => hS.le_roof h⟩
    rw [this]
    exact hS.compact.isClosed.preimage (by fun_prop)
  have : roof S ⁻¹' Ici t = univ := eq_univ_iff_forall.mpr fun x =>
    (not_lt.mp ht).trans (hS.roof_nonneg x)
  rw [this]
  exact isClosed_univ

end IsRoof

variable [MeasurableSpace G] (A B : Profile G)

theorem fst_shadow {p} (hp : p ∈ A.shadow) : p.1 ∈ tsupport A :=
  closure_minimal (s := A.subgraph) (t := Prod.fst ⁻¹' tsupport A)
    (fun _ h => subset_closure (Ne.symm h.1.ne))
    ((isClosed_tsupport _).preimage continuous_fst) hp

theorem isRoof_shadow [T2Space G] : IsRoof A.shadow where
  compact := by
    obtain ⟨C, hC⟩ := A.bdd
    refine (A.hasCompactSupport.prod (isCompact_Icc (a := 0) (b := C))).closure_of_subset ?_
    intro p hp
    exact ⟨subset_closure (Ne.symm hp.1.ne), hp.2.1,
      hp.2.2.trans (by simpa only [norm_apply] using hC p.1)⟩
  nonneg hp :=
    closure_minimal (s := A.subgraph) (fun _ h => h.2.1)
      (isClosed_le continuous_const continuous_snd) hp
  shrink hp c hc := by
    have : MapsTo (fun p => (p.1, c * p.2)) A.subgraph A.subgraph :=
      fun p h => ⟨h.1, mul_nonneg hc.1 h.2.1, (mul_le_of_le_one_left h.2.1 hc.2).trans h.2.2⟩
    exact this.closure (by fun_prop) hp

theorem shadow_mono {A B : Profile G} (h : A ≤ B) : A.shadow ⊆ B.shadow :=
  closure_mono fun _ hp => ⟨hp.1.trans_le (h _), hp.2.1, hp.2.2.trans (h _)⟩

@[simp] theorem shadow_zero : (0 : Profile G).shadow = ∅ := by simp [shadow, subgraph]

theorem shadow_sup : (A ⊔ B).shadow = A.shadow ∪ B.shadow := by
  refine Subset.antisymm ?_ (union_subset (shadow_mono le_sup_left) (shadow_mono le_sup_right))
  rw [shadow, shadow, shadow, ← closure_union]
  refine closure_mono fun p hp => ?_
  rcases le_total (A p.1) (B p.1) with h|h
  · right; simpa only [subgraph, mem_ofPred, sup_apply, sup_eq_right.mpr h] using hp
  · left; simpa only [subgraph, mem_ofPred, sup_apply, sup_eq_left.mpr h] using hp

theorem le_of_shadow {p} (hp : p ∈ A.shadow) (hc : ContinuousAt A p.1) :
    p.2 ≤ A p.1 := by
  by_contra! h
  have hc' : ContinuousAt (fun q => A q.1) p :=
    hc.comp continuous_fst.continuousAt
  obtain ⟨q, hq, hlt⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
    (hc'.eventually_lt continuous_snd.continuousAt h)).exists
  exact hlt.not_ge hq.2.2

theorem le_roof_shadow [T2Space G] (x) : A x ≤ roof A.shadow x :=
  if h : 0 < A x then A.isRoof_shadow.le_roof (A.shadow_mem h) else
    (not_lt.mp h).trans (A.isRoof_shadow.roof_nonneg x)

theorem roof_shadow_eq [T2Space G] {x} (hc : ContinuousAt A x) :
    roof A.shadow x = A x := by
  refine le_antisymm ?_ (A.le_roof_shadow x)
  by_cases h : 0 < roof A.shadow x
  · exact A.le_of_shadow (A.isRoof_shadow.roof_mem h) hc
  · exact (not_lt.mp h).trans (A.nonneg x)

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

theorem shadow_adjoint : A.adjoint.shadow = reflect '' A.shadow := by
  have hd : MapsTo reflect A.subgraph A.adjoint.subgraph := by
    intro p hp
    simp only [reflect, subgraph, mem_ofPred, adjoint_inv]
    exact ⟨mul_pos (scale_pos _) hp.1, mul_nonneg (scale_pos _).le hp.2.1,
      mul_le_mul_of_nonneg_left hp.2.2 (scale_pos _).le⟩
  have hr : MapsTo reflect A.adjoint.subgraph A.subgraph := by
    intro p hp
    simp only [subgraph, mem_ofPred, adjoint_apply, scale_inv] at hp
    have ht : scale p.1 * ((scale p.1)⁻¹ * A p.1⁻¹) = A p.1⁻¹ := by
      rw [mul_inv_cancel_left₀ (scale_ne_zero _)]
    simp only [reflect, subgraph, mem_ofPred]
    rw [← ht]
    exact ⟨mul_pos (scale_pos _) hp.1, mul_nonneg (scale_pos _).le hp.2.1,
      mul_le_mul_of_nonneg_left hp.2.2 (scale_pos _).le⟩
  apply Subset.antisymm ?_ (hd.closure continuous_reflect).image_subset
  intro p hp
  exact ⟨_, hr.closure continuous_reflect hp, reflect_reflect p⟩

theorem isRoof_upper [T2Space G] : IsRoof (upper A B) :=
  A.adjoint.isRoof_shadow.grow B.isRoof_shadow

theorem mem_upper {q} : q ∈ upper A B ↔
    ∃ x ∈ A.shadow, ∃ y ∈ B.shadow,
      (x.1⁻¹ * y.1, scale x.1 * (x.2 + y.2)) = q := by
  have hf (x y : TimeGroup G × ℝ) :
      rise (reflect x) y = (x.1⁻¹ * y.1, scale x.1 * (x.2 + y.2)) := by
    simp only [rise, reflect, scale_inv, div_inv_eq_mul, mul_add, mul_comm y.2]
  rw [upper, shadow_adjoint]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨_, hx, _, hy, (hf ..).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, _, hy, hf ..⟩

end OAI.NumberTheory.Langlands.Profile
