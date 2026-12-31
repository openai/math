module

public import OAI.NumberTheory.Langlands.LFieldNormal
public import OAI.NumberTheory.Langlands.FinPlace.Place

/-!
# The Galois label envelope

Normal closure over the rationals of the field fixed by an open subgroup of a
number field's Galois group. The degree is polynomial in the index (for normal
subgroups, with number field fixed). We control prime-to-p transitions too.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

section General

variable {K L : Type} [Field K] [Field L] [PerfectField L] (f : ClosureHom K L)

lemma openEmbedding_galMap (h : f.base.Finite) : Topology.IsOpenEmbedding f.galMap :=
  ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap h)).isEmbedding,
   f.isOpen_range h⟩

/-- The open subgroup viewed in the group downstairs. -/
@[expose] def pushOpen (h : f.base.Finite) (U : OpenSubgroup (AbsGal L)) :
    OpenSubgroup (AbsGal K) :=
  ⟨U.toSubgroup.map f.galMap.toMonoidHom, (f.openEmbedding_galMap h).isOpenMap _ U.isOpen⟩

end General

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
variable (U : OpenSubgroup (AbsGal F))

/-- The located field fixed by `U`. -/
def cutout : LField := LField.fixed (ι.pushOpen ι.finite U)

/-- Galois envelope over ℚ of an open subgroup. -/
def envelope : GField := (ι.cutout U).normal

lemma U_cutout :
    (ι.cutout U).U.toSubgroup = U.toSubgroup.map ι.galMap.toMonoidHom := by
  rw [cutout, LField.U_fixed]; rfl

lemma U_envelope :
    (ι.envelope U).U.toSubgroup =
      (U.toSubgroup.map ι.galMap.toMonoidHom).normalCore := by
  rw [envelope, LField.U_normal, U_cutout]

lemma cutout_antitone : Antitone ι.cutout := by
  intro U V h
  rw [← LField.U_le]
  change (ι.cutout U).U.toSubgroup ≤ _
  rw [U_cutout, U_cutout]
  exact Subgroup.map_mono h

lemma envelope_antitone : Antitone ι.envelope :=
  fun _ _ h => LField.normal_mono (ι.cutout_antitone h)

@[simp] lemma cutout_top : ι.cutout ⊤ = LField.of ι := by
  apply LField.U_injective
  apply OpenSubgroup.toSubgroup_injective
  rw [U_cutout, OpenSubgroup.toSubgroup_top, ← MonoidHom.range_eq_map, LField.U_of]
  rfl

lemma of_le_cutout : LField.of ι ≤ ι.cutout U := by
  rw [← cutout_top]
  exact ι.cutout_antitone le_top

lemma cutout_le_envelope : ι.cutout U ≤ (ι.envelope U).toLField :=
  LField.le_normal _

lemma of_le_envelope : LField.of ι ≤ (ι.envelope U).toLField :=
  (ι.of_le_cutout U).trans (ι.cutout_le_envelope U)

lemma mem_U_cutout (σ : AbsGal F) :
    ι.galMap σ ∈ (ι.cutout U).U ↔ σ ∈ U := by
  change _ ∈ (ι.cutout U).U.toSubgroup ↔ _
  rw [U_cutout]
  refine ⟨?_, fun h => ⟨σ, h, rfl⟩⟩
  rintro ⟨τ, h, he⟩
  exact ι.injective_galMap ι.finite he ▸ h

lemma mem_of_galMap_mem {σ : AbsGal F} (h : ι.galMap σ ∈ (ι.envelope U).U) :
    σ ∈ U :=
  (ι.mem_U_cutout ..).mp ((LField.U_le.mpr (ι.cutout_le_envelope U)) h)

lemma mem_of_proj_eq {K : GField} (h : ι.envelope U ≤ K) {σ τ : AbsGal F}
    (he : K.proj (ι.galMap σ) = K.proj (ι.galMap τ)) : σ * τ⁻¹ ∈ U := by
  apply ι.mem_of_galMap_mem
  apply LField.U_le.mpr (GField.toLField_le.mpr h)
  rw [← K.proj_eq_one, map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one]
  exact he

lemma d_of : (LField.of ι).d = Module.finrank ℚ F :=
  (AlgEquiv.ofRingEquiv (f := (LField.ofEquiv ι).symm)
    (LField.ofEquiv ι).symm.toRingHom.toRatAlgHom.commutes).toLinearEquiv.finrank_eq

lemma d_cutout :
    (ι.cutout U).d = U.toSubgroup.index * Module.finrank ℚ F := by
  rw [← LField.index_U, U_cutout, Subgroup.index_map,
    (MonoidHom.ker_eq_bot_iff _).mpr (ι.injective_galMap ι.finite),
    sup_bot_eq, ← ι.d_of, ← LField.index_U, LField.U_of]
  rfl

lemma d_envelope_le (hu : U.toSubgroup.Normal) :
    (ι.envelope U).d ≤
      (U.toSubgroup.index * Module.finrank ℚ F) ^ Module.finrank ℚ F := by
  rw [← ι.d_cutout, ← ι.d_of]
  apply LField.d_normal_le
  change _ ≤ Subgroup.normalizer ((ι.cutout U).U.toSubgroup : Set (AbsGal ℚ))
  rw [U_cutout, LField.U_of]
  have hm := U.toSubgroup.le_normalizer_map ι.galMap.toMonoidHom
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map] at hm
  exact hm

end OAI.NumberTheory.Langlands.ClosureHom

namespace OAI.NumberTheory.Langlands.GField

/-- Transition isolated for p-th power. Implies prime-to-p relative degree and,
in particular, relative inertia order. -/
@[expose] def PrimeTo (p : ℕ) (K₀ K : GField) : Prop :=
  ∀ σ ∈ K₀.U, σ ^ p ∈ K.U → σ ∈ K.U

variable {p : ℕ} {K₀ K K' L₀ L : GField}

lemma PrimeTo.refl (p) (K) : PrimeTo p K K :=
  fun _ h _ => h

lemma PrimeTo.trans (h : PrimeTo p K₀ K) (h' : PrimeTo p K K') (hle : K ≤ K') :
    PrimeTo p K₀ K' :=
  fun σ hσ he => h' σ (h σ hσ (LField.U_le.mpr (toLField_le.mpr hle) he)) he

lemma PrimeTo.sup (h : PrimeTo p K₀ K) (h' : PrimeTo p L₀ L) :
    PrimeTo p (K₀ ⊔ L₀) (K ⊔ L) := by
  rw [PrimeTo, toLField_sup, toLField_sup, LField.U_sup, LField.U_sup]
  exact fun σ hσ he => ⟨h σ hσ.1 he.1, h' σ hσ.2 he.2⟩

lemma PrimeTo.of_le_left (h : PrimeTo p K₀ K) (hle : K₀ ≤ K') :
    PrimeTo p K' K :=
  fun σ hσ => h σ (LField.U_le.mpr (toLField_le.mpr hle) hσ)

lemma PrimeTo.ker (h : PrimeTo p K₀ K) (hle : K₀ ≤ K) (hp : p.Prime) :
    ¬ p ∣ Nat.card (res hle).ker := by
  have := Fact.mk hp
  intro hdvd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨σ, he⟩ := K.surjective_proj g.val
  have hσ : σ ∈ K₀.U := by
    rw [← K₀.proj_eq_one, ← res_proj hle, he]
    exact g.property
  have hpow : σ ^ p ∈ K.U := by
    rw [← K.proj_eq_one, map_pow, he, ← hg]
    exact congrArg Subtype.val (pow_orderOf_eq_one g)
  have e : g = 1 := Subtype.ext (he.symm.trans (K.proj_eq_one.mpr (h σ hσ hpow)))
  rw [e, orderOf_one] at hg
  exact hp.one_lt.ne hg

lemma PrimeTo.degree (h : PrimeTo p K₀ K) (hle : K₀ ≤ K) (hp : p.Prime) :
    ¬ p ∣ K.d / K₀.d := by
  have hc : Nat.card (res hle).ker * K₀.d = K.d := card_fiber_res hle 1
  rw [← hc, Nat.mul_div_cancel _ K₀.d_pos]
  exact h.ker hle hp

lemma PrimeTo.relE (h : PrimeTo p K₀ K) (hle : K₀ ≤ K) (hp : p.Prime) (v : FinPlace K) :
    ¬ p ∣ v.relE hle := by
  rw [← v.card_inertiaKer]
  intro hdvd
  exact h.ker hle hp (hdvd.trans (Subgroup.card_dvd_of_le inf_le_right))

end OAI.NumberTheory.Langlands.GField

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
variable {U₀ U : OpenSubgroup (AbsGal F)} {p : ℕ}

/-- Prime-to-p transitions by bounds on p-torsion. No normality needed. -/
lemma envelope_primeTo (h : ∀ σ ∈ U₀, σ ^ p ∈ U → σ ∈ U) :
    GField.PrimeTo p (ι.envelope U₀) (ι.envelope U) := by
  intro σ
  change σ ∈ (ι.envelope U₀).U.toSubgroup →
      σ ^ p ∈ (ι.envelope U).U.toSubgroup → σ ∈ (ι.envelope U).U.toSubgroup
  rw [U_envelope, U_envelope]
  intro hσ hp τ
  obtain ⟨g, hg, he⟩ := hσ τ
  obtain ⟨g', hg', he'⟩ := hp τ
  have heq : g ^ p = g' := by
    apply ι.injective_galMap ι.finite
    change ι.galMap g = _ at he
    change ι.galMap g' = _ at he'
    rw [map_pow, he, he', conj_pow]
  exact ⟨g, h g hg (heq.symm ▸ hg'), he⟩

end OAI.NumberTheory.Langlands.ClosureHom

namespace OAI.NumberTheory.Langlands.LField

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma U_le_range {K : LField} (h : of ι ≤ K) :
    K.U.toSubgroup ≤ ι.range := by
  have h' := U_le.mpr h
  rw [U_of] at h'
  exact h'

lemma mem_range_map {K : LField} (h : of ι ≤ K) (σ : AbsGal F) :
    σ ∈ (map h).range ↔ ι.galMap σ ∈ K.U := by
  change _ ↔ _ ∈ K.base.range
  rw [← map_comp h]
  change (∃ τ, (map h).galMap τ = σ) ↔ ∃ τ, ((map h).comp ι).galMap τ = ι.galMap σ
  simp_rw [ClosureHom.comp_galMap_apply]
  exact exists_congr fun _ => (ι.injective_galMap ι.finite).eq_iff.symm

variable {K : GField}

lemma mem_range_of_proj_eq (h : of ι ≤ K.toLField) {σ τ : AbsGal ℚ}
    (he : K.proj σ = K.proj τ) (ht : τ ∈ ι.range) : σ ∈ ι.range := by
  have hq : σ * τ⁻¹ ∈ K.U := by rw [← K.proj_eq_one, map_mul, map_inv, he, mul_inv_cancel]
  exact (ι.range.mul_mem_cancel_right (ι.range.inv_mem ht)).mp (U_le_range h hq)

lemma exists_of_res_eq {K₀ : GField} (h₀ : of ι ≤ K₀.toLField) (h : K₀ ≤ K)
    {g : K.G} {σ : AbsGal F} (he : GField.res h g = K₀.proj (ι.galMap σ)) :
    ∃ τ : AbsGal F, K.proj (ι.galMap τ) = g := by
  obtain ⟨γ, rfl⟩ := K.surjective_proj g
  rw [GField.res_proj] at he
  obtain ⟨τ, rfl⟩ := mem_range_of_proj_eq h₀ he ⟨σ, rfl⟩
  exact ⟨τ, rfl⟩

lemma mem_range_iff_proj_fixed (h : of ι ≤ K.toLField) (σ : AbsGal ℚ) :
    σ ∈ ι.range ↔ ∀ x, K.proj σ ((map h).base x) = (map h).base x := by
  rw [ι.mem_range_iff ι.finite]
  refine forall_congr' fun x => ?_
  rw [← K.emb.injective.eq_iff, K.emb_proj, emb_map]

lemma exists_proj_iff (h : of ι ≤ K.toLField) (g : K.G) :
    (∃ σ, K.proj (ι.galMap σ) = g) ↔ ∀ x, g ((map h).base x) = (map h).base x := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact (mem_range_iff_proj_fixed h _).mp ⟨σ, rfl⟩
  · obtain ⟨γ, rfl⟩ := K.surjective_proj g
    rw [← mem_range_iff_proj_fixed]
    rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

end OAI.NumberTheory.Langlands.LField
