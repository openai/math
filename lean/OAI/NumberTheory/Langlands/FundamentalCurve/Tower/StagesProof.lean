module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family.Sub
public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-!
# Stagewise generation of tower products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

variable (L : T.Level)

/-- Limiting the unary system to this level. -/
def Level.unaryPart : T.unary.Sub := T.D.sub.incl.comap L.D.sub

/-- Action on unary system, restricted to the compact kernel subgroup. -/
def Level.kAct : T.unary.RightAct L.kernel :=
  T.D.action.comp {
    toFun k := (1,k.1)
    map_one' := rfl
    map_mul' _ _ := Prod.ext (one_mul _).symm rfl
  }

/-- Action at a single axis by the compact kernel subgroup. -/
def Level.kActAt (y : J) : (T.prod J).RightAct L.kernel :=
  (T.actionAt y).comp {
    toFun k := (1,k.1)
    map_one' := rfl
    map_mul' _ _ := Prod.ext (one_mul _).symm rfl
  }

theorem Level.kActAt_fix (y : J) :
    (L.kActAt y).fix Set.univ = T.stage y L := by
  ext X p
  rw [mem_stage]
  exact ⟨fun h k hk => h ⟨k,hk⟩ trivial, fun h k _ => h k k.2⟩

/-- Existence of regular labels for all these compact actions. -/
def KernelLabels (T : Tower B) : Prop :=
  ∀ L : T.Level, ∃ X, ∃ m : T.unary.Label X L.kernel, L.kAct.Covariant m

variable [TowerCompletionAPI] [B.Valid] [T.Valid]

theorem Level.kAct_fix :
    L.kAct.fix Set.univ = L.unaryPart := by
  rw [unaryPart, ← L.fix_kernel, SubRightAct.fix]
  change _ = T.D.fiber.sub.incl.comap (T.D.fiber.sub.incl.image _)
  rw [Emb.comap_image]
  ext X p
  exact ⟨fun h k hk => h ⟨k,hk⟩ trivial, fun h k _ => h k k.2⟩

variable [T.product.Valid]

omit [TowerCompletionAPI] [B.Valid] [T.Valid] in
private theorem equiv (k : L.kernel) (p : T.unary.pred X) :
    (L.kActAt y).act k (T.axis y p) = T.axis y (L.kAct.act k p) := by
  change (T.product.action J).act (T.here y (1,k.1)) (T.product.axis y p) = _
  rw [T.product.act_axis, here_self]
  rfl

theorem stage_comap (y : J) :
    (T.axis y).comap (T.stage y L) = L.unaryPart := by
  rw [← L.kActAt_fix, ← L.kAct_fix]
  ext X p
  rw [Emb.mem_comap, RightAct.mem_fix, RightAct.mem_fix]
  simp only [equiv, (T.axis y).injective.eq_iff]

theorem axis_stage_iff_part (y : J) (p : T.unary.pred X) :
    (T.stage y L).mem (T.axis y p) ↔ L.D.sub.mem p.val := by
  change ((T.axis y).comap (T.stage y L)).mem p ↔ _
  rw [stage_comap]; rfl

theorem sub_le_stage (y : J) (U : J → T.unary.Sub) (h : U y ≤ L.unaryPart) :
    T.product.sub U ≤ T.stage y L := by
  refine T.product.sub_le ((T.actionAt y).attainClosed_fix _) ?_
  intro j
  change (T.axis j).image (U j) ≤ T.stage y L
  rw [Emb.image_le_iff]
  by_cases hj : j = y
  · rw [hj, stage_comap]; exact h
  intro X p _
  apply T.mem_stage.mpr
  intro k _
  change (T.product.action J).act (T.here y (1,k)) (T.product.axis j p) = _
  rw [T.product.act_axis, here_ne _ hj, RightAct.act_one_app]
  rfl

variable (hT : T.KernelLabels)
include hT

theorem inf_sub_stage (y : J) (U V : J → T.unary.Sub) (hu : U y = ⊤)
    (hv : V y = L.unaryPart) (h : ∀ j ≠ y, U j = V j) :
    T.stage y L ⊓ T.product.sub U = T.product.sub V := by
  have : T.unary.Attained := T.complete.attained
  have : CompactSpace L.kernel :=
    isCompact_iff_compactSpace.mp L.isClosed_kernel.isCompact
  have hvu : V ≤ U := by
    intro j
    by_cases he : j = y
    · rw [he, hu]; exact le_top
    · rw [h j he]
  have hcont : (L.kActAt y).IsContinuous := by
    intro X p
    exact (T.product.continuous T.complete.continuous J p).comp
      ((T.here y).continuous.comp (continuous_const.prodMk continuous_subtype_val))
  obtain ⟨X,m,hm⟩ := hT L
  have hm' : (L.kActAt y).Covariant ((T.axis y).label m) := {
    pos := (T.axis y).mass_eq _ ▸ hm.pos
    cell k D := (equiv ..).trans (congrArg ((T.axis y).app (X := X)) (hm.cell k D)) }
  have hs : (L.kActAt y).Stable (T.axis y).range := by
    rintro k Z p ⟨q,rfl⟩
    rw [equiv]
    exact (T.axis y).app_mem_range _
  have hV : T.product.sub V ≤ T.stage y L := sub_le_stage L y V hv.le
  rw [T.product.sub_eq_of_isolating U V y hvu (fun j hj => (h j hj).le), hu, Emb.image_top]
  change T.stage y L ⊓ ((T.axis y).range ⊔ _).attain = _
  rw [← L.kActAt_fix] at hV ⊢
  rw [hcont.fix_adjoin hm' ((T.axis y).range_hasLabel m) hs
      (T.axis y).attainClosed_range.metricClosed hV, L.kActAt_fix, ← Emb.image_comap,
      stage_comap, ← hv, axis,
      sup_eq_right.mpr (T.product.image_le_sub V y)]
  exact Sub.attain_eq.mpr (T.product.attainClosed_sub V)

theorem KernelLabels.stages (Λ : J → T.Level) :
    T.stages Λ = T.product.sub (fun j => (Λ j).unaryPart) := by
  classical
  let : Fintype J := Fintype.ofFinite _
  suffices h : ∀ s : Finset J,
      (⨅ j ∈ s, T.stage j (Λ j)) =
        T.product.sub (fun j => if j ∈ s then (Λ j).unaryPart else ⊤) by
    simpa [Tower.stages] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact (T.product.sub_top (J := J)).symm
  | @insert j s hj ih =>
    rw [Finset.iInf_insert, ih]
    apply inf_sub_stage (Λ j) hT j _ _ (ite_eq_right hj) (ite_eq_left (Finset.mem_insert_self j s))
    intro i hi
    simp only [Finset.mem_insert, hi, false_or]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
