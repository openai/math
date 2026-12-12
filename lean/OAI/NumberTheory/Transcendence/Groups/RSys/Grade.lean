module

public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory
public import OAI.NumberTheory.Transcendence.Groups.RSys.Semipure
public import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.RSys.Kernel
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjFamily

/-!
# Weights and unipotent radical

Projection to the graded has unipotent kernel (strictly lowers
weights), identifying the unipotent radical if the graded pieces have
reductive group.

In this setting the group is reductive iff a direct sum of pure objects:
for the forward direction, the graded then tensor-generates.

Assembly step for `GradeTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
variable {h : HT → I} {w : ℤ}

/-! ## Graded pieces -/

lemma Weights.exists_weightQuot (hx : X.Weights h) (w : ℤ) :
    ∃ (a : FI) (Y : RSys K I a), X.WeightQuot h w Y := by
  obtain ⟨_, _, _, hf, hi, hr, hz, _⟩ := hx.exists_sub w
  obtain ⟨a, Y, _, hg, hs, hk, _, _⟩ := hz.exists_quot (w - 1)
  exact ⟨a, Y, _, _, _, _, hf, hi, hr, hg, hs,
    hk.trans (hf.comap_W_of_mono hz.exhausts hi _).symm⟩

lemma WeightQuot.pureWeight (hy : X.WeightQuot h w Y) (hx : X.Exhausts h) :
    Y.PureWeight h w := by
  obtain ⟨_, _, _, _, hf, hi, hr, hg, hs, hk⟩ := hy
  have hz := hx.of_mono hf hi
  apply pureWeight_of_W
  · rw [← hg.map_W_of_epi hz hs, ← hf.comap_W_of_mono hz hi, ← hk]
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
  · apply (Subquotient.of_epi hg hs).W_top hz
    rw [← hf.comap_W_of_mono hz hi, ← hr]
    exact top_unique fun v _ => ⟨v, rfl⟩

lemma IsGrade.semipure (hy : X.IsGrade h Y) (hx : X.Exhausts h) :
    Y.Semipure h := by
  obtain ⟨S, _, _, hZ, he, _⟩ := hy
  exact ⟨.of S, _, _, he, fun w => ⟨_, (hZ w).pureWeight hx⟩⟩

lemma Weights.exists_grade (hx : X.Weights h) :
    ∃ (a : FI) (Y : RSys K I a), X.IsGrade h Y := by
  obtain ⟨a, ha⟩ := X.exists_W_bot h
  obtain ⟨b, hb⟩ := hx.exhausts.exists_W_top
  let S := Finset.Ioc a b
  choose d Z hz using fun w : S => hx.exists_weightQuot w
  refine ⟨.of _, iSum Z, S, d, Z, hz, .refl _, fun w hw =>
    le_antisymm (X.mono_W h (by omega)) ?_⟩
  simp only [S, Finset.mem_Ioc] at hw
  rcases le_or_gt w a with h' | _
  · exact (X.mono_W h h').trans (ha.trans_le bot_le)
  exact (le_top.trans hb.ge).trans (X.mono_W h (by omega))

/-! ## Lowering weights -/

/-- A matrix sending each W(w) into W(w-d). -/
def Lowers (X : RSys K I n) (h : HT → I) (d : ℤ) (A : Matrix n n ℂ) : Prop :=
  ∀ w, ∀ v ∈ X.W h w, A *ᵥ v ∈ X.W h (w - d)

variable {A B : Matrix n n ℂ} {d e : ℤ}

lemma lowers_one (X : RSys K I n) (h : HT → I) : X.Lowers h 0 1 :=
  fun _ _ hv => by rwa [one_mulVec, sub_zero]

lemma Lowers.mul (ha : X.Lowers h d A) (hb : X.Lowers h e B) :
    X.Lowers h (d + e) (A * B) := by
  intro w v hv
  rw [← mulVec_mulVec, add_comm, ← sub_sub]
  exact ha _ _ (hb w v hv)

lemma Lowers.pow_of_one (ha : X.Lowers h 1 A) (n : ℕ) :
    X.Lowers h n (A^n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, pow_zero] using X.lowers_one h
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    exact ih.mul ha

lemma Exhausts.zeros (hx : X.Exhausts h) :
    ∃ n : ℕ, ∀ ⦃d : ℤ⦄, n ≤ d → ∀ ⦃A⦄, X.Lowers h d A → A = 0 := by
  obtain ⟨a, ha⟩ := X.exists_W_bot h
  obtain ⟨b, hb⟩ := hx.exists_W_top
  refine ⟨(b - a).toNat, fun d hd A hA => ext_iff_mulVec.mpr fun v => ?_⟩
  rw [zero_mulVec, ← Submodule.mem_bot (R := ℂ)]
  exact (le_trans (X.mono_W h (show b - d ≤ a by omega)) ha.le) (hA b v (hb.ge trivial))

lemma Lowers.isNilpotent (ha : X.Lowers h 1 A) (hx : X.Exhausts h) :
    IsNilpotent A := by
  obtain ⟨n, hn⟩ := hx.zeros
  exact ⟨n, hn le_rfl (ha.pow_of_one n)⟩

variable {g : X.group}

lemma Weights.lowers_zero (hx : X.Weights h) (g : X.group) :
    X.Lowers h 0 g.val.val := by
  intro w v hv
  rw [sub_zero]
  exact (isSub_iff_group.mp (hx.isSub_W w)).2 _ g.prop hv

lemma WeightQuot.lowers_at (hy : X.WeightQuot h w Y)
    (hg : g ∈ hy.subquotient.generatedBy.proj.ker)
    (v) (hv : v ∈ X.W h w) :
    (g.val.val - 1) *ᵥ v ∈ X.W h (w - 1) := by
  have hy' := hy.subquotient.generatedBy
  obtain ⟨_, _, f, k, hf, hi, hr, hk, _, hk'⟩ := id hy
  have hz := GeneratedBy.of_mono hf hi
  obtain ⟨u, rfl⟩ := hr.ge hv
  have comm := hf.proj_comm hz (.refl X) g
  rw [GeneratedBy.proj_refl, MonoidHom.id_apply] at comm
  rw [mulVecLin_apply, sub_mulVec, one_mulVec, mulVec_mulVec,
    ← comm, ← mulVec_mulVec, ← mulVec_sub]
  apply hk'.le
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hk.proj_comm hz hy',
    MonoidHom.mem_ker.mp hg, Subgroup.coe_one, Units.val_one, Matrix.one_mul, sub_self]

lemma IsGrade.lowers (hy : X.IsGrade h Y) (hx : X.Weights h)
    (hg : g ∈ hy.generatedBy.proj.ker) :
    X.Lowers h 1 (g.val.val - 1) := by
  obtain ⟨S, _, Z, hz, he, hS⟩ := id hy
  intro w v hv
  by_cases hw : w ∈ S
  · let u : S := ⟨w, hw⟩
    exact (hz u).lowers_at (((hz u).subquotient.generatedBy.generatedBy_iff_ker
      hy.generatedBy).mp ((generatedBy_iSum Z u).trans he.symm.generatedBy) hg) v hv
  rw [hS w hw, sub_mulVec, one_mulVec]
  have := hx.lowers_zero g w v hv
  rw [sub_zero] at this
  exact (X.W h w).sub_mem this hv

/-! ## Unipotent radical -/

lemma map_subtype_radical (X : RSys K I n) :
    X.radical.map X.group.subtype = unipotentRadical X.group := by
  rw [radical, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr (unipotentRadical_le _)]

lemma IsGrade.ker_le_radical (hy : X.IsGrade h Y) (hx : X.Weights h) :
    hy.generatedBy.proj.ker ≤ X.radical := by
  rw [← Subgroup.map_subtype_le_map_subtype, map_subtype_radical]
  apply le_unipotentRadical (Subgroup.map_subtype_le _)
  · rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le _)]
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective X.group.subtype_injective]
    infer_instance
  · rintro _ ⟨g, hg, rfl⟩
    exact (hy.lowers hx hg).isNilpotent hx.exhausts

variable [StructureTheory]

lemma reductive_iff_radical_bot (X : RSys K I n) :
    Reductive X.group ↔ X.radical = ⊥ := by
  rw [X.zClosed_group.theory.reductive_iff, ← map_subtype_radical]
  exact Subgroup.map_eq_bot_iff_of_injective _ X.group.subtype_injective

lemma GeneratedBy.map_radical (hy : Y.GeneratedBy X) :
    X.radical.map hy.proj = Y.radical := by
  have range : hy.rep.range = Y.group := by
    rw [rep, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hy.surjective_proj]
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  apply Subgroup.map_injective Y.group.subtype_injective
  rw [map_subtype_radical, Subgroup.map_map]
  exact ((congrArg unipotentRadical range).symm.trans
    (X.zClosed_group.theory.radical_range hy.rep hy.regular_rep)).symm

lemma GeneratedBy.radical_bot_iff (hy : Y.GeneratedBy X) :
    Y.radical = ⊥ ↔ X.radical ≤ hy.proj.ker := by
  rw [← hy.map_radical, Subgroup.map_eq_bot_iff]

namespace Pred.Weighted

variable {p : Pred K I} (hp : p.Weighted h)
include hp

omit [StructureTheory] in
lemma purePart_closed : TensorClosed (p.purePart h) :=
  hp.toTensorClosed.purePart (fun _ _ _ _ hX => (hp.weights hX).exhausts)

lemma radical_le_ker (hY : p Y) (hy : Y.Semipure h) (hYX : Y.GeneratedBy X) :
    X.radical ≤ hYX.proj.ker := by
  obtain ⟨_, _, Z, he, hz⟩ := hy
  have hZX i := (generatedBy_iSum Z i).trans (he.symm.generatedBy.trans hYX)
  refine le_trans ?_ ((hYX.generatedBy_iff_ker (.iSum hZX)).mp he.generatedBy)
  rw [ker_proj_iSum hZX]
  refine le_iInf fun i => (hZX i).radical_bot_iff.mp ?_
  rw [← reductive_iff_radical_bot]
  exact hp.reductive_pure
    (hp.toTensorClosed.generatedBy hY ((generatedBy_iSum Z i).trans he.symm.generatedBy))
    (hz i).choose_spec

lemma ker_grade (hX : p X) (hy : X.IsGrade h Y) : hy.generatedBy.proj.ker = X.radical :=
  le_antisymm (hy.ker_le_radical (hp.weights hX).weights)
    (hp.radical_le_ker (hp.toTensorClosed.generatedBy hX hy.generatedBy)
      (hy.semipure (hp.weights hX).exhausts) hy.generatedBy)

lemma lowers_radical (hX : p X) (hg : g ∈ X.radical) : X.Lowers h 1 (g.val.val - 1) := by
  have hx := (hp.weights hX).weights
  obtain ⟨_, _, hy⟩ := hx.exists_grade
  exact hy.lowers hx ((hp.ker_grade hX hy).ge hg)

lemma radical_bot_iff (hX : p X) : X.radical = ⊥ ↔ X.Semipure h := by
  refine ⟨fun hb => ?_, fun hs =>
    (GeneratedBy.refl X).radical_bot_iff.mpr (hp.radical_le_ker hX hs _)⟩
  have hx := (hp.weights hX).weights
  obtain ⟨_, Y, hy⟩ := hx.exists_grade
  have hY : p.purePart h Y :=
    ⟨hp.toTensorClosed.generatedBy hX hy.generatedBy, hy.semipure hx.exhausts⟩
  exact (hp.purePart_closed.generatedBy hY
    (hy.generatedBy.injective_proj_iff.mp
      ((MonoidHom.ker_eq_bot_iff _).mp ((hp.ker_grade hX hy).trans hb)))).2

lemma results : p.GradeResults h where
  exists_grade _ _ _ _ hX := (hp.weights hX).weights.exists_grade
  pure_part := hp.purePart_closed
  radical_bot _ _ _ _ hX := hp.radical_bot_iff hX
  ker_grade _ _ _ _ _ _ _ _ := hp.ker_grade
  inf_of_ker _ _ _ _ _ _ _ _ hX hy hker := by
    apply le_antisymm
    · rintro _ _ _ Z ⟨hz, hZ, hs⟩
      exact (GeneratedBy.generatedBy_iff_ker hz hy).mpr
        (hker.le.trans (hp.radical_le_ker hZ hs hz))
    · have hY := hp.toTensorClosed.generatedBy hX hy
      exact le_inf hy.principal_le (hp.purePart_closed.principal_le
        ⟨hY, (hp.radical_bot_iff hY).mp (hy.radical_bot_iff.mpr hker.ge)⟩)

end Pred.Weighted

theorem GradeTheory.assemblyStep : GradeTheory.{u} where
  results := Pred.Weighted.results

end OAI.NumberTheory.Transcendence.Groups.RSys
