module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault

/-! # Hodge filtration on smooth forms

On manifolds, step p means "only types (i,j) with i ≥ p". We extend to
all plot spaces in a functorial way by imposing
* total degree at least p;
* pullback to holomorphic plots has holomorphic degree at least p.

No claim about Hodge theory for singular spaces is intended.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {x y : Ext E} {p q : ℤ}

/-- Fᵖ in the fiber. -/
@[expose] def IsFil (x : Ext E) (p : ℤ) : Prop :=
  ∀ i, i < p → hproj i x = 0

theorem IsFil.mono (hx : IsFil x p) (h : q ≤ p) : IsFil x q :=
  fun i hi => hx i (hi.trans_le h)

@[simp] theorem isFil_zero (p : ℤ) : IsFil (0 : Ext E) p := by simp [IsFil]

theorem IsFil.add (hx : IsFil x p) (hy : IsFil y p) : IsFil (x+y) p :=
  fun i hi => by rw [map_add, hx i hi, hy i hi, zero_add]

theorem IsFil.smul (hx : IsFil x p) (c : ℂ) : IsFil (c • x) p :=
  fun i hi => by rw [map_smul, hx i hi, smul_zero]

theorem HasHDeg.isFil (hx : HasHDeg x p) : IsFil x p :=
  fun i hi => by rw [hx.hproj_eq, ite_eq_right hi.ne]

theorem isFil_nonpos (h : p ≤ 0) (x : Ext E) : IsFil x p :=
  fun _ hi => (hasHDeg_hproj ..).eq_zero_of_neg (hi.trans_le h)

theorem IsFil.proj (hx : IsFil x p) (n : ℤ) : IsFil (proj n x) p :=
  fun i hi => by rw [← proj_hproj, hx i hi, map_zero]

theorem IsFil.total (hx : IsFil x p) (n : ℤ) (hn : n < p) : Ext.proj n x = 0 := by
  refine ext_hproj fun i => ?_
  rw [map_zero]
  by_cases hi : i < p
  · exact hx.proj n i hi
  exact ((hasDeg_proj ..).type_hproj _).eq_zero_of_neg (by omega)

theorem IsFil.mul (hx : IsFil x p) (hy : IsFil y q) : IsFil (x*y) (p+q) := by
  intro i hi
  rw [← sum_hproj x, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(hasHDeg_hproj ..).hproj_mul_right]
  by_cases hj : j < p
  · rw [hx j hj, zero_mul]
  rw [hy _ (by omega), mul_zero]

theorem isFil_d {a : E → Ext E} {t : E} (ha : DifferentiableAt ℝ a t)
    (h : ∀ᶠ y in 𝓝 t, IsFil (a y) p) : IsFil (d a t) p := by
  intro i hi
  have he (j : ℤ) (hj : j < p) : (fun y => hproj j (a y)) =ᶠ[𝓝 t] fun _ => 0 :=
    h.mono fun _ hy => hy _ hj
  rw [← del_add_dbar, map_add, hproj_del _ ha, hproj_dbar _ ha,
    del_congr (he _ (by omega)), dbar_congr (he _ hi), del_const, dbar_const, zero_add]

omit [NormedSpace ℂ E] in
theorem total_mul
    (hx : ∀ i, i < p → proj i x = 0) (hy : ∀ j, j < q → proj j y = 0) :
    ∀ i, i < p+q → proj i (x*y) = 0 := by
  intro i hi
  rw [← sum_proj x, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(hasDeg_proj ..).proj_mul_right]
  by_cases hj : j < p
  · rw [hx j hj, zero_mul]
  rw [hy _ (by omega), mul_zero]

end Ext

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {U U' : Opens X} {V : Opens Y}
  {α β : Form X U} {p q n : ℤ}

/-- Hodge filtration. -/
structure IsFil (α : Form X U) (p : ℤ) : Prop where
  total : ∀ i, i < p → proj i α = 0
  test : ∀ ⦃n : ℕ⦄ ⦃P : Cn n → X⦄ ⦃t⦄, HolAt P t → Tests U P t → (α.eval P t).IsFil p

theorem IsFil.mono (hα : IsFil α p) (h : q ≤ p) : IsFil α q :=
  ⟨fun i hi => hα.total i (hi.trans_le h), fun _ _ _ hp ht => (hα.test hp ht).mono h⟩

theorem isFil_nonpos (h : p ≤ 0) (α : Form X U) : IsFil α p :=
  ⟨fun _ hi => (hasDeg_proj ..).eq_zero_of_neg (hi.trans_le h),
   fun _ _ _ _ _ => Ext.isFil_nonpos h _⟩

@[simp] theorem isFil_zero (p : ℤ) : IsFil (0 : Form X U) p := ⟨by simp, by simp⟩

theorem IsFil.add (hα : IsFil α p) (hβ : IsFil β p) : IsFil (α + β) p :=
  ⟨fun i hi => by simp [hα.total i hi, hβ.total i hi],
   fun _ _ _ hp ht => by rw [eval_add]; exact (hα.test hp ht).add (hβ.test hp ht)⟩

theorem IsFil.smul (hα : IsFil α p) (c : ℂ) : IsFil (c • α) p :=
  ⟨fun i hi => by simp [hα.total i hi],
   fun _ _ _ hp ht => by rw [eval_smul]; exact (hα.test hp ht).smul c⟩

@[expose] def fil (p : ℤ) : Submodule ℂ (Form X U) where
  carrier := {α | IsFil α p}
  add_mem' := IsFil.add
  smul_mem' c _ h := IsFil.smul h c
  zero_mem' := isFil_zero p

@[simp] theorem mem_fil : α ∈ fil p ↔ IsFil α p := Iff.rfl

theorem IsFil.neg (hα : IsFil α p) : IsFil (-α) p := (fil p).neg_mem hα

theorem IsFil.sub (hα : IsFil α p) (hβ : IsFil β p) : IsFil (α - β) p :=
  (fil p).sub_mem hα hβ

theorem IsFil.mul (hα : IsFil α p) (hβ : IsFil β q) : IsFil (α * β) (p+q) := by
  constructor
  · intro i hi
    ext
    rw [eval_proj, eval_mul, eval_zero]
    exact Ext.total_mul (fun _ hj => by rw [← eval_proj, hα.total _ hj, eval_zero])
      (fun _ hj => by rw [← eval_proj, hβ.total _ hj, eval_zero]) i hi
  · intro _ _ _ hp ht
    rw [eval_mul]; exact (hα.test hp ht).mul (hβ.test hp ht)

theorem IsFil.mul_left (hβ : IsFil β p) (α : Form X U) : IsFil (α * β) p :=
  zero_add p ▸ (isFil_nonpos le_rfl α).mul hβ

theorem IsFil.mul_right (hα : IsFil α p) (β : Form X U) : IsFil (α * β) p :=
  add_zero p ▸ hα.mul (isFil_nonpos le_rfl β)

theorem IsFil.d (hα : IsFil α p) : IsFil (d α) p := by
  constructor
  · intro i hi; rw [proj_d, hα.total _ (by omega), map_zero]
  · intro _ _ _ hp ht
    rw [eval_d _ ht]
    exact Ext.isFil_d (α.differentiableAt_eval ht)
      ((hp.eventually.and ht.eventually).mono fun _ h => hα.test h.1 h.2)

theorem IsFil.proj (hα : IsFil α p) (n : ℤ) : IsFil (proj n α) p := by
  constructor
  · intro i hi
    rw [proj_proj]
    split
    · subst n; exact hα.total i hi
    · rfl
  · intro _ _ _ hp ht
    rw [eval_proj]; exact (hα.test hp ht).proj n

theorem IsFil.pull {b : Form Y V} (hb : IsFil b p)
    {f : X → Y} (hf : HolOn f U) (mf : MapsTo f U V) :
    IsFil (pull f hf.smoothOn mf b) p := by
  constructor
  · intro i hi; rw [proj_pull, hb.total i hi, map_zero]
  · intro _ _ _ hp ht
    rw [eval_pull ht]
    exact hb.test ((hf ht.mem).comp hp) (ht.map hf.smoothOn mf)

theorem IsFil.restr {b : Form X U'} (hb : IsFil b p) (le : U ≤ U') :
    IsFil (restr le b) p := hb.pull regOn_id _

theorem isFil_of_local
    (h : ∀ x ∈ U, ∃ (V : Opens X) (b : Form X V), x ∈ V ∧ α.EqAt b x ∧ IsFil b p) :
    IsFil α p := by
  constructor
  · intro i hi
    ext _ P t ht
    obtain ⟨V,b,_,he,hb⟩ := h _ ht.mem
    rw [(he.proj i).eval, hb.total i hi, eval_zero, eval_zero]
  · intro _ P t hp ht
    obtain ⟨V,b,hv,he,hb⟩ := h _ ht.mem
    rw [he.eval]; exact hb.test hp ⟨ht.smoothAt,hv⟩

theorem isFil_d_ofFun {f : X → ℂ} (hf : HolOn f U) :
    IsFil (d (ofFun f hf.smoothOn)) 1 := by
  constructor
  · intro i hi
    rw [(hasDeg_ofFun _).d.proj_eq, ite_eq_right]
    exact hi.ne
  · intro _ _ _ hp ht
    rw [eval_d_ofFun ht]
    exact (Ext.hasType_ι_plus (((hf ht.mem).comp hp).isPlus_fderiv)).hdeg.isFil

theorem IsFil.eq_zero (hα : IsFil α p) (hd : HasDeg α n) (hn : n < p) : α = 0 :=
  hd.proj_self.symm.trans (hα.total n hn)

variable [CManifold X]

theorem isFil_iff_hproj : IsFil α p ↔ ∀ i, i < p → hproj i α = 0 := by
  constructor
  · intro h i hi
    exact ext_hol fun _ _ _ hp ht => by rw [eval_hproj _ _ hp, eval_zero]; exact h.test hp ht i hi
  · intro h
    have hh : ∀ ⦃n : ℕ⦄ ⦃P : Cn n → X⦄ ⦃t⦄, HolAt P t → (α.eval P t).IsFil p :=
      fun _ _ _ hp i hi => by rw [← eval_hproj _ _ hp, h i hi, eval_zero]
    exact ⟨fun i hi => ext_hol fun _ _ _ hp _ => by rw [eval_proj, eval_zero]; exact (hh hp).total i hi,
      fun _ _ _ hp _ => hh hp⟩

theorem IsFil.hproj_eq_zero (hα : IsFil α p) (hq : q < p) : hproj q α = 0 :=
  isFil_iff_hproj.mp hα q hq

theorem HasHDeg.isFil (hα : HasHDeg α p) : IsFil α p :=
  isFil_iff_hproj.mpr fun i hi => by rw [hα.hproj_eq, ite_eq_right hi.ne]

theorem HasType.isFil (hα : HasType α p q) : IsFil α p := hα.hdeg.isFil

theorem HasDeg.type_of_isFil (hα : HasDeg α n) (h : IsFil α n) :
    HasType α n 0 := by
  have he : Form.hproj n α = α := by
    refine ext_hproj fun i => ?_
    rw [hproj_hproj]
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [ite_eq_right hi.ne, h.hproj_eq_zero hi]
    · simp
    · rw [ite_eq_right hi.ne', (hα.type_hproj _).eq_zero_of_neg (by omega)]
  exact ⟨by simpa, hproj_eq_self_iff.mp he⟩

theorem isFil_add_one :
    IsFil α (p+1) ↔ IsFil α p ∧ hproj p α = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h.hproj_eq_zero (by omega)⟩,
    fun h => isFil_iff_hproj.mpr fun i hi => ?_⟩
  rcases lt_or_eq_of_le (show i ≤ p by omega) with hi|rfl
  · exact h.1.hproj_eq_zero hi
  · exact h.2

theorem IsFil.del (hα : IsFil α p) : IsFil (del α) (p+1) :=
  isFil_iff_hproj.mpr fun i hi => by rw [hproj_del, hα.hproj_eq_zero (by omega), map_zero]

theorem IsFil.dbar (hα : IsFil α p) : IsFil (dbar α) p :=
  isFil_iff_hproj.mpr fun i hi => by rw [hproj_dbar, hα.hproj_eq_zero hi, map_zero]

theorem IsFil.hproj_d (hα : IsFil α p) :
    hproj p (Form.d α) = Form.dbar (hproj p α) := by
  rw [← del_add_dbar, map_add, hα.del.hproj_eq_zero (by omega), zero_add, hproj_dbar]

end Form
end OAI.NumberTheory.Transcendence.Analytic
