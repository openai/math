module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ML

/-!
# Marked lattices: basic theory
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Module MeasureTheory

variable {ι κ B C : Type} [AddCommGroup B] [AddCommGroup C] {J K : ML ι B}

lemma ML.mem_proj {x : V ι} : x ∈ J.proj ↔ ∃ b, (x,b) ∈ J := by
  constructor
  · rintro ⟨⟨y, b⟩, h, rfl⟩
    exact ⟨b, h⟩
  · rintro ⟨b, h⟩
    exact ⟨(x,b), h, rfl⟩

lemma ML.fst_mem_proj {x} (h : x ∈ J) : x.1 ∈ J.proj := ⟨x, h, rfl⟩

lemma ML.proj_mono (h : J ≤ K) : J.proj ≤ K.proj :=
  AddSubgroup.map_mono h

lemma IsML.fst_inj [IsML J] {x y} (hx : x ∈ J) (hy : y ∈ J) (e : x.1 = y.1) :
    x = y :=
  IsML.inj hx hy e

lemma IsML.relIndex_proj [IsML K] (h : J ≤ K) :
    J.proj.toAddSubgroup.relIndex K.proj.toAddSubgroup = J.relIndex K := by
  change (J.map (AddMonoidHom.fst _ _)).relIndex (K.map (AddMonoidHom.fst _ _)) = _
  rw [← AddSubgroup.relIndex_comap]
  unfold AddSubgroup.relIndex
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact show x.val ∈ J from IsML.fst_inj (h hy) x.property he ▸ hy
  · intro hx
    exact ⟨x.val, hx, rfl⟩

section Full

variable [Fintype ι] {L : V ι ≃ₗ[ℝ] V ι}

lemma ML.IsBasis.proj_span (h : J.IsBasis L) :
    J.proj = Submodule.span ℤ (Set.range ((Pi.basisFun ℝ ι).map L)) := by
  ext x
  obtain ⟨x, rfl⟩ := L.surjective x
  rw [h x, Basis.mem_span_iff_repr_mem]
  simp [Set.mem_range]

lemma ML.IsBasis.isML (h : J.IsBasis L) (hin : Set.InjOn Prod.fst (J : Set (G ι B))) :
    IsML J where
  inj := hin
  discrete := by rw [h.proj_span]; infer_instance
  span_top := by rw [h.proj_span]; exact IsZLattice.span_top

lemma ML.IsBasis.isML' [Subsingleton B] (h : J.IsBasis L) : IsML J :=
  h.isML fun _ _ _ _ e => Prod.ext e (Subsingleton.elim ..)

lemma ML.IsBasis.covolume (h : J.IsBasis L) :
    ZLattice.covolume J.proj = |(L.det : ℝ)| := by
  classical
  rw [h.proj_span, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain _ _), ZSpan.volume_real_fundamentalDomain,
    ← Pi.basisFun_det_apply]
  have : ⇑((Pi.basisFun ℝ ι).map L) = L.toLinearMap ∘ (Pi.basisFun ℝ ι) := by ext; simp
  rw [this, Basis.det_comp, Basis.det_self, mul_one, LinearEquiv.coe_det]

lemma ML.IsBasis.vol (h : J.IsBasis L) : J.vol = Nat.card B * |(L.det : ℝ)| :=
  congrArg _ h.covolume

lemma IsML.exists_basis (J : ML ι B) [IsML J] : ∃ L, J.IsBasis L := by
  let b := IsZLattice.basis J.proj
  let e := b.ofZLatticeBasis ℝ
  refine ⟨e.equivFun.symm, fun x => ?_⟩
  rw [← b.ofZLatticeBasis_span ℝ, Basis.mem_span_iff_repr_mem]
  apply forall_congr'; intro i
  rw [← Basis.equivFun_apply]
  change (e.equivFun (e.equivFun.symm x)) i ∈ _ ↔ _
  rw [LinearEquiv.apply_symm_apply]
  simp [Set.mem_range]

lemma IsML.vol_pos (J : ML ι B) [Finite B] [IsML J] : 0 < J.vol :=
  mul_pos (Nat.cast_pos.mpr Nat.card_pos) (ZLattice.covolume_pos _ _)

lemma IsML.covolume_of_le [IsML J] [IsML K] (h : J ≤ K) :
    ZLattice.covolume J.proj = J.relIndex K * ZLattice.covolume K.proj :=
  (div_eq_iff (ZLattice.covolume_ne_zero _ _)).mp (by
    rw [ZLattice.covolume_div_covolume_eq_relIndex _ _ (ML.proj_mono h),
      IsML.relIndex_proj h])

lemma IsML.vol_of_le [IsML J] [IsML K] (h : J ≤ K) :
    J.vol = J.relIndex K * K.vol := by
  unfold ML.vol
  rw [IsML.covolume_of_le h, mul_left_comm]

lemma IsML.relIndex_pos [IsML J] [IsML K] (h : J ≤ K) : 0 < J.relIndex K := by
  refine Nat.pos_of_ne_zero fun h0 => ZLattice.covolume_ne_zero J.proj volume ?_
  rw [IsML.covolume_of_le h, h0, Nat.cast_zero, zero_mul]

lemma IsML.finite_quotient [IsML J] [IsML K] (h : J ≤ K) :
    Finite (K ⧸ J.addSubgroupOf K) :=
  (Nat.card_pos_iff.mp (IsML.relIndex_pos h)).2

end Full

lemma IsML.of_relIndex [IsML K] (h : J ≤ K) (h0 : J.relIndex K ≠ 0) : IsML J where
  inj := IsML.inj.mono h
  discrete := by
    have he : Topology.IsEmbedding (Submodule.inclusion (ML.proj_mono h)) :=
      Topology.IsEmbedding.inclusion (ML.proj_mono h)
    exact he.discreteTopology
  span_top := eq_top_iff.mpr <| by
    rw [← IsML.span_top (J := K), Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe]
    apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ) |>.mpr h0)).mp
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span
      (ML.fst_mem_proj (x := J.relIndex K • x) <|
        (J.addSubgroupOf K).nsmul_index_mem ⟨x, hx⟩)

section Push

variable (L : V ι ≃ₗ[ℝ] V κ) (e : B ≃+ C)

lemma move_symm : (move L e).symm = move L.symm e.symm := rfl

@[simp] lemma move_refl :
    move (LinearEquiv.refl ℝ (V ι)) (AddEquiv.refl B) = .refl _ := rfl

lemma ML.mem_push {x} :
    x ∈ J.push L e ↔ move L.symm e.symm x ∈ J := by
  rw [← move_symm]
  simpa only [AddEquiv.apply_symm_apply] using
    ML.move_mem_push J L e ((move L e).symm x)

@[simp] lemma ML.push_refl (J : ML ι B) :
    J.push (.refl _ _) (.refl _) = J :=
  AddSubgroup.ext fun _ => ML.mem_push _ _

lemma move_trans {κ' C' : Type} [AddCommGroup C']
    (L' : V κ ≃ₗ[ℝ] V κ') (e' : C ≃+ C') :
    move (L.trans L') (e.trans e') = (move L e).trans (move L' e') := rfl

lemma ML.push_trans (J : ML ι B) {κ' C' : Type} [AddCommGroup C']
    (L' : V κ ≃ₗ[ℝ] V κ') (e' : C ≃+ C') :
    J.push (L.trans L') (e.trans e') = (J.push L e).push L' e' := by
  ext
  rw [ML.mem_push, ML.mem_push, ML.mem_push]
  rfl

lemma ML.push_mono (h : J ≤ K) : J.push L e ≤ K.push L e :=
  AddSubgroup.map_mono h

@[simp] lemma ML.mem_push_proj (x : V ι) :
    L x ∈ (J.push L e).proj ↔ x ∈ J.proj := by
  rw [ML.mem_proj, ML.mem_proj, e.surjective.exists]
  exact exists_congr fun b => ML.move_mem_push _ L e (x,b)

instance IsML.push [Fintype ι] [Fintype κ] (J : ML ι B) [IsML J] :
    IsML (J.push L e) := by
  have h : (J.push L e).proj =
     ZLattice.comap ℝ J.proj L.toContinuousLinearEquiv.symm.toLinearMap := by
    ext x
    change _ ↔ L.symm x ∈ J.proj
    rw [← ML.mem_push_proj L e, LinearEquiv.apply_symm_apply]
  refine ⟨?_, by rw [h]; infer_instance, by rw [h]; exact IsZLattice.span_top⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  rw [IsML.fst_inj hx hy (L.injective he)]

end Push

lemma ML.IsBasis.push {L₀ : V ι ≃ₗ[ℝ] V ι} (h : J.IsBasis L₀)
    (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ C) :
    (J.push L e).IsBasis (L₀.trans L) :=
  fun x => (ML.mem_push_proj L e _).trans (h x)

lemma IsML.vol_push [Fintype ι] (J : ML ι B) [IsML J]
    (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ C) :
    (J.push L e).vol = |(L.det : ℝ)| * J.vol := by
  obtain ⟨L₀,h⟩ := IsML.exists_basis J
  rw [(h.push L e).vol, h.vol, LinearEquiv.det_trans, Units.val_mul, abs_mul,
    Nat.card_congr e.toEquiv]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
