module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws

/-!
# Basic API for products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
  {I J : Type} [Finite I] [Finite J] {X : B.R.N}

@[simp] theorem act_one :
    T.act (1 : J → T.Z) = .id _ := (T.action J).act_one

theorem act_mul (z z' : J → T.Z) (p : (T.prod J).pred X) :
    T.act (z * z') p = T.act z' (T.act z p) := (T.action J).act_mul_app z z' p

@[simp] theorem actAt_one (y : J) :
    T.actAt y 1 = .id _ := (T.actionAt y).act_one

theorem actAt_mul (y : J) (z z' : T.Z) (p : (T.prod J).pred X) :
    T.actAt y (z * z') p = T.actAt y z' (T.actAt y z p) :=
  (T.actionAt y).act_mul_app z z' p

theorem actAt_act (y : J) (w : T.Z) (z : J → T.Z) (h : Commute (z y) w)
    (p : (T.prod J).pred X) :
    T.actAt y w (T.act z p) = T.act z (T.actAt y w p) := by
  rw [actAt_eq, ← act_mul, ← act_mul]
  have : z * T.here y w = T.here y w * z := by
    funext i
    by_cases hi : i = y
    · simpa [hi] using h.eq
    · simp [hi]
  rw [this]

theorem actAt_comm {y y' : J} (hy : y ≠ y') (z z') (p : (T.prod J).pred X) :
    T.actAt y z (T.actAt y' z' p) = T.actAt y' z' (T.actAt y z p) :=
  T.actAt_act y z (T.here y' z') (by rw [T.here_ne hy]; exact Commute.one_left _) _

theorem actAt_act_conj (y : J) (w : T.Z) (z : J → T.Z) (p : (T.prod J).pred X) :
    T.actAt y w (T.act z p) = T.act z (T.actAt y (z y * w * (z y)⁻¹) p) := by
  rw [actAt_eq, actAt_eq, ← act_mul, ← act_mul]
  have : z * T.here y w = T.here y (z y * w * (z y)⁻¹) * z := by
    funext i
    by_cases hi : i = y <;> simp [hi]
  rw [this]

theorem const_stable (y : J) : (T.action J).Stable (T.const y) := by
  intro z X p hp
  show (T.const y).mem (T.act z p)
  refine T.mem_const.mpr fun w => ?_
  rw [actAt_act_conj, T.mem_const.mp hp]

theorem stage_stable (y : J) (L : T.Level) : (T.action J).Stable (T.stage y L) := by
  intro z X p hp
  show (T.stage y L).mem (T.act z p)
  refine T.mem_stage.mpr fun k hk => ?_
  have h : z y * (1,k) * (z y)⁻¹ = (1, (z y).2 * k * (z y).2⁻¹) := by ext <;> simp
  rw [actAt_act_conj, h, T.mem_stage.mp hp]
  exact Subgroup.Normal.conj_mem inferInstance k hk _

@[simp] theorem act_mem_const (y : J) (z) (p : (T.prod J).pred X) :
    (T.const y).mem (T.act z p) ↔ (T.const y).mem p := by
  refine ⟨fun h => ?_, fun h => T.const_stable y z h⟩
  simpa [act] using T.const_stable y z⁻¹ h

@[simp] theorem act_mem_stage (y : J) (L : T.Level) (z) (p : (T.prod J).pred X) :
    (T.stage y L).mem (T.act z p) ↔ (T.stage y L).mem p := by
  refine ⟨fun h => ?_, fun h => T.stage_stable y L z h⟩
  simpa [act] using T.stage_stable y L z⁻¹ h

@[simp] theorem reindex_mem_const (f : I ↪ J) (i : I) (p : (T.prod I).pred X) :
    (T.const (f i)).mem (T.reindex f p) ↔ (T.const i).mem p := by
  simp [mem_const, actAt_reindex, (T.reindex f).injective.eq_iff]

@[simp] theorem reindex_mem_stage (f : I ↪ J) (i : I) (L) (p : (T.prod I).pred X) :
    (T.stage (f i) L).mem (T.reindex f p) ↔ (T.stage i L).mem p := by
  simp [mem_stage, actAt_reindex, (T.reindex f).injective.eq_iff]

theorem reindex_mem_const_of_notMem (f : I ↪ J) {y : J} (hy : y ∉ Set.range f)
    (p : (T.prod I).pred X) :
    (T.const y).mem (T.reindex f p) :=
  T.mem_const.mpr fun z => T.actAt_reindex_of_notMem f hy z _

@[simp] theorem reindex_mem_stages (f : I ↪ J) (L) (p : (T.prod I).pred X) :
    (T.stages L).mem (T.reindex f p) ↔ (T.stages (L ∘ f)).mem p := by
  rw [mem_stages, mem_stages]
  refine ⟨fun h i => (T.reindex_mem_stage ..).mp (h (f i)), fun h y => ?_⟩
  by_cases hy : y ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hy
    exact (T.reindex_mem_stage ..).mpr (h i)
  · exact T.const_le_stage _ _ (T.reindex_mem_const_of_notMem f hy p)

variable [T.ProductLaws]

theorem action_continuous (J : Type) [Finite J] : (T.action J).IsContinuous :=
  ProductLaws.continuous J

@[fun_prop] theorem continuous_act (p : (T.prod J).pred X) : Continuous fun z => T.act z p :=
  T.action_continuous J p

@[fun_prop] theorem continuous_actAt (y : J) (p : (T.prod J).pred X) :
    Continuous fun z => T.actAt y z p :=
  (T.continuous_act p).comp (T.here y).continuous

theorem generated (J : Type) [Finite J] :
    (⨆ j : J, (T.axis j).range).attain = ⊤ :=
  T.product.generated J

theorem mass_prod (J : Type) [Finite J] (X) : (T.prod J).mass X = len B.R.N X :=
  ProductLaws.mass J X

theorem axis_surjective [Subsingleton J] (j : J) (p : (T.prod J).pred X) :
    ∃ q, T.axis j q = p :=
  ProductLaws.axis_singleton j p

theorem act_axis (z : J → T.Z) (j : J) (p : T.unary.pred X) :
    T.act z (T.axis j p) = T.axis j (T.D.action.act (z j) p) :=
  T.product.act_axis z j p

theorem actAt_axis (j : J) (z) (p : T.unary.pred X) :
    T.actAt j z (T.axis j p) = T.axis j (T.D.action.act z p) := by
  rw [actAt_eq, act_axis, here_self]

theorem axis_const {y j : J} (h : y ≠ j) (p : T.unary.pred X) :
    (T.const y).mem (T.axis j p) := by
  refine T.mem_const.mpr fun z => ?_
  rw [actAt_eq, act_axis, here_ne _ h.symm, RightAct.act_one, Emb.id_app]

theorem axis_stage (j : J) (L : T.Level) (p : T.unary.pred X) :
    (T.stage j L).mem (T.axis j p) ↔ L.D.sub.mem p.val :=
  ProductLaws.axis_stage j L p

theorem reindex_iff (f : I ↪ J) (p : (T.prod J).pred X) :
    (∃ q, T.reindex f q = p) ↔ ∀ y ∉ Set.range f, (T.const y).mem p :=
  ProductLaws.reindex_iff f p

theorem reindex_range_eq_const (f : I ↪ J) (y : J)
    (hf : ∀ j, j ∈ Set.range f ↔ j ≠ y) :
    (T.reindex f).range = T.const y := by
  ext X p
  simp [Emb.mem_range, T.reindex_iff, hf]

theorem d_axis (y : J) (p : T.unary.pred X) :
    T.d y (T.axis y p) = B.R.wireDeg p.val :=
  ProductLaws.d_axis y p

theorem d_reindex (f : I ↪ J) (i : I) (p : (T.prod I).pred X) :
    T.d (f i) (T.reindex f p) = T.d i p :=
  ProductLaws.d_reindex f i p

theorem d_act (z : J → T.Z) (y : J) (p : (T.prod J).pred X) :
    T.d y (T.act z p) = (TimeGroup.scale (z y) : EReal) * T.d y p :=
  ProductLaws.d_act z y p

theorem d_nonpos (y : J) (p : (T.prod J).pred X) :
    T.d y p ≤ 0 :=
  ProductLaws.d_nonpos y p

theorem d_eq_zero {y : J} {p : (T.prod J).pred X} :
    T.d y p = 0 ↔ (T.const y).mem p :=
  ProductLaws.d_eq_zero y p

theorem fixed_iff {y : J} {z : T.Z} (hz : z.1 ≠ 1) {p : (T.prod J).pred X} :
    T.actAt y z p = p ↔ (T.const y).mem p :=
  ⟨ProductLaws.fixed _ _ _ hz, fun h => T.mem_const.mp h z⟩

/-- Inactive translations leave an axis pointwise fixed. -/
theorem act_axis_of_one {z : J → T.Z} {y : J} (hz : z y = 1) (p : T.unary.pred X) :
    T.act z (T.axis y p) = T.axis y p := by
  rw [act_axis, hz, RightAct.act_one, Emb.id_app]

theorem act_enter_of_one {z : J → T.Z} {y : J} (hz : z y = 1) (p : B.R.wires.pred X) :
    T.act z (T.enter y p) = T.enter y p := by
  unfold enter
  split
  · exact T.act_axis_of_one hz _
  · simp

namespace Atlas

variable {T} (A : T.Atlas) [A.Valid] {w : ℝ}

theorem sections_greatest (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    IsGreatest { q | A.IsSection y hw p q } (A.sections y hw p) :=
  ProductLaws.sections_greatest A y hw p

theorem isSection_sections (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    A.IsSection y hw p (A.sections y hw p) :=
  (A.sections_greatest y hw p).1

theorem sections_const (y : J) (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    (T.const y).mem (A.sections y hw p) :=
  ProductLaws.sections_const A y hw p

theorem sections_reindex (f : I ↪ J) (i : I) (hw : 0 ≤ w) (p : (T.prod I).pred X) :
    A.sections (f i) hw (T.reindex f p) = T.reindex f (A.sections i hw p) :=
  ProductLaws.sections_reindex A f i hw p

theorem test_act {z : J → T.Z} {y : J} (hz : z y = 1) (hw : 0 ≤ w)
    (p : (T.prod J).pred X) (f u) :
    A.test y hw (T.act z p) f u = T.act z (A.test y hw p f u) := by
  have hc : Commute (z y) u := by rw [hz]; exact Commute.one_left _
  unfold test kernel
  rw [RawPP.Hom.app_sup, Emb.app_cyl, Emb.app_lcyl, T.act_enter_of_one hz,
    T.actAt_act _ _ _ hc]

theorem isSection_act_iff {z : J → T.Z} {y : J} (hz : z y = 1) (hw : 0 ≤ w)
    (p : (T.prod J).pred X) (q) :
    A.IsSection y hw (T.act z p) (T.act z q) ↔ A.IsSection y hw p q := by
  simp only [IsSection, A.test_act hz, Emb.gap_app]

theorem sections_act {z : J → T.Z} {y : J} (hz : z y = 1) (hw : 0 ≤ w)
    (p : (T.prod J).pred X) :
    A.sections y hw (T.act z p) = T.act z (A.sections y hw p) := by
  have h := A.sections_greatest y hw p
  have h' := A.sections_greatest y hw (T.act z p)
  refine le_antisymm ?_ (h'.2 ((A.isSection_act_iff hz _ _ _).mpr h.1))
  set q := A.sections y hw (T.act z p)
  have he : T.act z (T.act z⁻¹ q) = q := RightAct.act_act_inv ..
  rw [← he, Emb.app_le_app]
  refine h.2 ((A.isSection_act_iff hz _ _ _).mp ?_)
  rw [he]
  exact h'.1

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
