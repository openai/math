module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Average

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

open MeasureTheory

section compact
variable [CompactSpace G]

section
variable [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] in
lemma Density.avg_top {μ : Measure G} [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (h : A.Density μ (fun _ => 1)) : A.Avg ⊤ := by
  refine ⟨within_univ _, ?_, fun x _ => (h.point_mul x).eq h⟩
  rw [h.mass]; simp

lemma avg_prob (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    (ofDensity μ (fun _ => 1)).Avg ⊤ :=
  (density_ofDensity μ continuous_const (.of_compactSpace _)).avg_top

end

lemma prob_top [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

attribute [local instance] prob_top

lemma exists_avg_top : ∃ A : Amp G, A.Avg ⊤ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ⟨_,avg_prob (Measure.haarMeasure ⊤)⟩

/-- Normalized Haar amplifier (compact groups). -/
def haar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    Amp G := exists_avg_top.choose

lemma avg_haar : (haar G).Avg ⊤ := exists_avg_top.choose_spec

lemma density_haar [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    (haar G).Density μ (fun _ => 1) := by
  rw [avg_haar.unique (avg_prob μ)]
  exact density_ofDensity μ continuous_const (.of_compactSpace _)

lemma haar_apply [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (hf : Continuous f) :
    haar G f = ∫ x, f x ∂μ := by
  simpa using (density_haar μ).eval hf

lemma bound_haar : (haar G).Bound 1 Set.univ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  simpa [Function.support] using (density_haar (Measure.haarMeasure (G := G) ⊤)).bound

end compact

variable {K : Subgroup G}

/-- Normalized Haar on subgroup (zero unless compact). -/
def sub (K : Subgroup G) : Amp G := by
  classical
  exact if h : CompactSpace K then (haar K).push K.subtype else 0

lemma sub_eq_haar [CompactSpace K] : sub K = (haar K).push K.subtype := by
  rw [sub,dite_eq_left (inferInstance : CompactSpace K)]

lemma sub_of_not_compact (h : ¬IsCompact (K : Set G)) : sub K = 0 := by
  rw [sub,dite_eq_right (show ¬ CompactSpace K from mt isCompact_iff_compactSpace.mpr h)]

lemma avg_sub (h : IsCompact (K : Set G)) : (sub K).Avg K := by
  have := isCompact_iff_compactSpace.mp h
  rw [sub_eq_haar]
  apply avg_haar.push_of_surj continuous_subtype_val
  · simp
  · intros; rfl

lemma sub_bound (K : Subgroup G) : (sub K).Bound 1 K := by
  by_cases h : IsCompact (K : Set G)
  · have := isCompact_iff_compactSpace.mp h
    rw [sub_eq_haar]
    exact (bound_haar.push K.subtype).mono le_rfl (by rintro _ ⟨x,_,rfl⟩; exact x.2)
  rw [sub_of_not_compact h]
  exact (bound_zero _).mono zero_le_one (Set.Subset.refl _)

lemma sub_within (K : Subgroup G) : (sub K).Within K := (sub_bound K).within

@[simp] lemma sub_star_eq (K : Subgroup G) : star (sub K) = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).star_eq
  rw [sub_of_not_compact h,star_zero]

lemma sub_left {x : G} (hx : x ∈ K) : point x * sub K = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).left x hx
  rw [sub_of_not_compact h,mul_zero]

lemma sub_right {x : G} (hx : x ∈ K) : sub K * point x = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).right x hx
  rw [sub_of_not_compact h,zero_mul]

@[simp] lemma sub_idem (K : Subgroup G) : sub K * sub K = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).idem
  rw [sub_of_not_compact h,zero_mul]

lemma mass_sub_of_compact (h : IsCompact (K : Set G)) : (sub K).mass = 1 :=
  (avg_sub h).mass

@[simp] lemma sub_bot_eq : sub (⊥ : Subgroup G) = 1 :=
  (avg_sub (by simp)).unique avg_one

@[simp] lemma sub_top_eq [CompactSpace G] : sub (⊤ : Subgroup G) = haar G :=
  (avg_sub isCompact_univ).unique avg_haar

lemma sub_push_map (h : IsCompact (K : Set G)) {p : G →* H} (c : Continuous p) :
    (sub K).push p = sub (K.map p) :=
  ((avg_sub h).push c).unique (avg_sub (h.image c))

lemma sub_prod_eq {J : Subgroup H} (h : IsCompact (K : Set G)) (j : IsCompact (J : Set H)) :
    sub (K.prod J) = (sub K).prod (sub J) :=
  (avg_sub (h.prod j)).unique ((avg_sub h).prod (avg_sub j))

variable {J L : Subgroup G}

lemma sub_factor (h : IsCompact (K : Set G)) (l : IsCompact (L : Set G))
    (fac : (J : Set G) = (K : Set G) * (L : Set G)) :
    sub J = sub K * sub L := by
  have j : IsCompact (J : Set G) := fac.symm ▸ h.mul l
  refine (avg_sub j).factor (avg_sub h) (avg_sub l) ?_ ?_ fac.subset
  · intro x hx
    exact fac.symm.subset ⟨x,hx,1,L.one_mem,mul_one _⟩
  · intro x hx
    exact fac.symm.subset ⟨1,K.one_mem,x,hx,one_mul _⟩

lemma smaller_mul_sub (h : IsCompact (K : Set G)) (e : K ≤ L) :
    sub K * sub L = sub L :=
  (avg_sub h).mul_of_left (fun _ hx => sub_left (e hx))

lemma sub_mul_smaller (h : IsCompact (K : Set G)) (e : K ≤ L) :
    sub L * sub K = sub L :=
  (avg_sub h).mul_of_right (fun _ hx => sub_right (e hx))

end OAI.NumberTheory.RankCircuits.LT.Amp
