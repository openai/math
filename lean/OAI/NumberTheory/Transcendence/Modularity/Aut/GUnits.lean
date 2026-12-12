module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GLocal

/-!
# Units, residue tori and Iwahori cosets

* `uq` is inclusion, `up` unit part,
  `ordq` is the additive valuation on nonzero elements.
* `rf` and `residue` reduction to the residue field `ZMod q`.
* `iRed` on Iwahori is the pair of residual diagonal entries.
* `nw` gives the K/I coset representatives parametrized by
  `Option (Fin q.val)`. We also describe the Iwahori action on the
  finite set of U cosets with compatibility for `iRed`.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Topology Filter Matrix Matrix.GeneralLinearGroup
namespace GLq

variable (q : Nat.Primes)

def uq : ℤ_[q]ˣ →* ℚ_[q]ˣ := Units.map PadicInt.Coe.ringHom.toMonoidHom
theorem val_uq (x : ℤ_[q]ˣ) : (uq q x).val = (x.val : ℚ_[q]) := by rfl

@[simp] theorem norm_uq (x : ℤ_[q]ˣ) : ‖(uq q x).val‖ = 1 := PadicInt.norm_units x

theorem uq_range (x : ℚ_[q]ˣ) : x ∈ (uq q).range ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact norm_uq ..
  · exact fun h => ⟨PadicInt.mkUnits h,Units.ext rfl⟩

theorem openEmbedding_uq : IsOpenEmbedding (uq q) := by
  have : IsEmbedding (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]) := .subtypeVal
  refine ⟨this.units_map,?_⟩
  have : Set.range (uq q) = Units.val ⁻¹' Metric.sphere 0 1 := by
    ext x
    simpa using uq_range q x
  rw [this]
  exact (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage Units.continuous_val

@[fun_prop] theorem continuous_uq : Continuous (uq q) := (openEmbedding_uq q).continuous

def ordq (x : ℚ_[q]ˣ) : ℤ := x.val.valuation

theorem ordq_def (x) : ordq q x = x.val.valuation := by rfl

@[simp] theorem ordq_πq : ordq q (πq q) = 1 := by rw [ordq_def,val_πq,Padic.valuation_p]

@[simp] theorem ordq_one : ordq q 1 = 0 := Padic.valuation_one

@[simp] theorem ordq_mul (x y) : ordq q (x*y) = ordq q x + ordq q y :=
  Padic.valuation_mul x.ne_zero y.ne_zero

@[simp] theorem ordq_inv (x) : ordq q x⁻¹ = -ordq q x := by simp [ordq_def]

@[simp] theorem ordq_zpow (x) (j : ℤ) : ordq q (x^j) = j * ordq q x := by
  simp [ordq_def,Padic.valuation_zpow]

@[simp] theorem ordq_pow (x) (j : ℕ) : ordq q (x^j) = j * ordq q x := by
  simpa using ordq_zpow q x j

theorem norm_ordq (x : ℚ_[q]ˣ) : ‖x.val‖ = r q ^ ordq q x := by
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, r_def,ordq_def,zpow_neg,inv_zpow]

theorem r_strict : StrictAnti (fun j : ℤ => r q ^ j) :=
  zpow_right_strictAnti₀ (r_pos q) (r_lt q)

theorem ordq_eq (x) (j : ℤ) : ordq q x = j ↔ ‖x.val‖ = r q ^ j := by
  rw [norm_ordq]; exact (r_strict q).injective.eq_iff.symm

theorem ordq_zero (x) : ordq q x = 0 ↔ ‖x.val‖ = 1 := by rw [ordq_eq,zpow_zero]

theorem le_ordq (x) (j : ℤ) : j ≤ ordq q x ↔ ‖x.val‖ ≤ r q ^ j := by
  rw [norm_ordq]; exact (r_strict q).le_iff_ge.symm

@[simp] theorem ordq_uq (x) : ordq q (uq q x) = 0 := (ordq_zero ..).mpr (norm_uq ..)

@[fun_prop] theorem continuous_ordq : Continuous (ordq q) := by
  refine continuous_def.mpr fun s _ => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  refine ⟨Units.val ⁻¹' Metric.sphere 0 (r q ^ ordq q x),fun y hy => ?_, ?_, ?_⟩
  · change ordq q y ∈ s
    rw [(ordq_eq q y (ordq q x)).mpr (by simpa using hy)]
    exact hx
  · exact (IsUltrametricDist.isOpen_sphere _ (zpow_pos (r_pos q) _).ne').preimage Units.continuous_val
  · simpa using norm_ordq q x

private theorem up_exists (x : ℚ_[q]ˣ) :
    ∃ y, uq q y = x * (πq q) ^ (-ordq q x) :=
  (uq_range ..).mpr ((ordq_zero ..).mp (by simp))

theorem injective_uq : Function.Injective (uq q) := (openEmbedding_uq q).injective

def up : ℚ_[q]ˣ →* ℤ_[q]ˣ where
  toFun x := (up_exists q x).choose
  map_one' := injective_uq q ((up_exists q 1).choose_spec.trans (by simp))
  map_mul' x y := injective_uq q (by
    rw [(up_exists q (x*y)).choose_spec,map_mul,(up_exists q x).choose_spec,
      (up_exists q y).choose_spec, ordq_mul, neg_add, zpow_add]
    ac_rfl)

theorem uq_up (x) : uq q (up q x) = x * πq q ^ (-ordq q x) := (up_exists q x).choose_spec

@[simp] theorem up_uq (x) : up q (uq q x) = x := injective_uq q (by simp [uq_up])

@[simp] theorem up_πq : up q (πq q) = 1 := injective_uq q (by simp [uq_up])

theorem uq_up_mul (x) : uq q (up q x) * πq q ^ ordq q x = x := by
  rw [uq_up,mul_assoc,zpow_neg,inv_mul_cancel,mul_one]

@[fun_prop] theorem continuous_up : Continuous (up q) := by
  apply (openEmbedding_uq q).isInducing.continuous_iff.mpr
  simp only [Function.comp_def,uq_up]
  exact continuous_id.mul ((continuous_of_discreteTopology (f := fun i : ℤ => πq q ^ (-i))).comp
    (continuous_ordq q))

theorem norm_lt_zpow (x : ℚ_[q]) (i : ℤ) :
    ‖x‖ < r q ^ i ↔ ‖x‖ ≤ r q ^ (i+1) := by
  by_cases hx : x = 0
  · simp [hx,zpow_pos (r_pos q), (zpow_pos (r_pos q) (i+1)).le]
  let y := Units.mk0 x hx
  change ‖y.val‖ < _ ↔ ‖y.val‖ ≤ _
  rw [norm_ordq, (r_strict q).lt_iff_gt, (r_strict q).le_iff_ge]
  omega

theorem norm_lt_one (x : ℚ_[q]) : ‖x‖ < 1 ↔ ‖x‖ ≤ r q := by simpa using norm_lt_zpow q x 0

theorem toZMod_ne_zero (x : ℤ_[q]) :
    PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  rw [Ne,← RingHom.mem_ker,PadicInt.ker_toZMod]
  exact not_not

theorem toZMod_eq (x y : ℤ_[q]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖(x : ℚ_[q]) - y‖ ≤ r q := by
  rw [← norm_lt_one, ← sub_eq_zero, ← map_sub, ← not_ne_iff, toZMod_ne_zero,
    PadicInt.isUnit_iff, ← PadicInt.coe_sub]
  exact (x-y).property.lt_iff_ne.symm

def rf : ℤ_[q]ˣ →* (ZMod q)ˣ := Units.map PadicInt.toZMod.toMonoidHom

@[simp] theorem val_rf (x) : (rf q x).val = PadicInt.toZMod x.val := by rfl

theorem rf_eq (x y) : rf q x = rf q y ↔ ‖(uq q x).val - (uq q y).val‖ ≤ r q := by
  rw [Units.ext_iff,val_rf,val_rf,toZMod_eq,val_uq,val_uq]

theorem surjective_rf : Function.Surjective (rf q) := by
  intro y
  let x : ℤ_[q] := y.val.val
  have e : PadicInt.toZMod x = y.val := by simp [x]
  have h := (toZMod_ne_zero q x).mp (e.symm ▸ y.ne_zero)
  exact ⟨h.unit,Units.ext e⟩

@[fun_prop] theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[q] →+* _) := by
  refine continuous_def.mpr fun s _ => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  refine ⟨Metric.closedBall x (r q), fun y hy => ?_,
    IsUltrametricDist.isOpen_closedBall _ (r_pos q).ne', Metric.mem_closedBall_self (r_pos q).le⟩
  change PadicInt.toZMod y ∈ s
  rw [(toZMod_eq q y x).mpr ((dist_eq_norm y x) ▸ (Metric.mem_closedBall.mp hy))]
  exact hx

@[fun_prop] theorem continuous_rf : Continuous (rf q) :=
  (continuous_toZMod q).units_map

@[fun_prop] theorem continuous_integral : Continuous (integral q) := by
  apply (incl_embedding q).isInducing.continuous_iff.mpr
  simp only [Function.comp_def,incl_integral]
  exact continuous_subtype_val

/-- Reduction modulo q. -/
def residue : K q →* GL (Fin 2) (ZMod q) :=
  (GeneralLinearGroup.map PadicInt.toZMod).comp (integral q).toMonoidHom

@[fun_prop] theorem continuous_residue : Continuous (residue q) :=
  (continuous_toZMod q).generalLinearGroup_map.comp (continuous_integral q)

theorem residue_apply (g : K q) (i j) :
    residue q g i j = PadicInt.toZMod (integral q g i j) := by rfl

theorem residue_eq (g : K q) (i j) (x : ℤ_[q]) :
    residue q g i j = PadicInt.toZMod x ↔ ‖g.val i j - x‖ ≤ r q := by
  rw [residue_apply,toZMod_eq,coe_integral_apply]

theorem residue_zero (g : K q) (i j) :
    residue q g i j = 0 ↔ ‖g.val i j‖ ≤ r q := by simpa using residue_eq q g i j 0

theorem residue_ne (g : K q) (i j) :
    residue q g i j ≠ 0 ↔ ‖g.val i j‖ = 1 := by
  rw [Ne,residue_zero, ← norm_lt_one, (((mem_K _ _).mp g.property).1 i j).lt_iff_ne,
    not_ne_iff]

theorem mem_I_residue (g : K q) :
    (g : GLq q) ∈ I q ↔ residue q g ∈ G2.B _ := by
  rw [G2.mem_B,residue_zero,I,mem_K0,pow_one,and_iff_right g.property]

def resB : I q →* G2.B (ZMod q) :=
  ((residue q).comp (Subgroup.inclusion (K0_le q 1))).codRestrict _
    fun x => (mem_I_residue ..).mp x.property

def iRed : I q →* (ZMod q)ˣ × (ZMod q)ˣ :=
  ((G2.tl _).prod (G2.br _)).comp (resB q)

@[fun_prop] theorem continuous_resB : Continuous (resB q) :=
  ((continuous_residue q).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

@[fun_prop] theorem continuous_iRed : Continuous (iRed q) :=
  (continuous_of_discreteTopology (f := (G2.tl _).prod (G2.br _))).comp (continuous_resB q)

theorem val_resB (g) :
    (resB q g).val = residue q ⟨g.val,K0_le _ _ g.property⟩ := by rfl

theorem iRed_fst (g) :
    (iRed q g).1.val = (resB q g).val 0 0 := by
  exact G2.val_tl _ _

theorem iRed_fst_eq (g) (x) :
    (iRed q g).1 = rf q x ↔ ‖g.val 0 0 - (uq q x).val‖ ≤ r q := by
  rw [Units.ext_iff, iRed_fst,val_resB,val_rf,residue_eq,val_uq]

theorem norm_I_00 (g : GLq q) (hg : g ∈ I q) : ‖g 0 0‖ = 1 :=
  (residue_ne q ⟨g,K0_le _ _ hg⟩ _ _).mp (by
    rw [← val_resB q ⟨g,hg⟩,← iRed_fst]; exact Units.ne_zero _)

theorem iRed_snd (g) :
    (iRed q g).2.val = (resB q g).val 1 1 := by
  exact G2.val_br _ _

theorem iRed_snd_eq (g) (x) :
    (iRed q g).2 = rf q x ↔ ‖g.val 1 1 - (uq q x).val‖ ≤ r q := by
  rw [Units.ext_iff, iRed_snd,val_resB,val_rf,residue_eq,val_uq]

theorem norm_I_11 (g : GLq q) (hg : g ∈ I q) : ‖g 1 1‖ = 1 :=
  (residue_ne q ⟨g,K0_le _ _ hg⟩ _ _).mp (by
    rw [← val_resB q ⟨g,hg⟩,← iRed_snd]; exact Units.ne_zero _)

theorem iRed_eq (g h : I q) :
    iRed q g = iRed q h ↔
      ‖g.val 0 0 - h.val 0 0‖ ≤ r q ∧ ‖g.val 1 1 - h.val 1 1‖ ≤ r q := by
  simp only [Prod.ext_iff,Units.ext_iff,iRed_fst,iRed_snd,val_resB,residue_apply,toZMod_eq,
    coe_integral_apply]

theorem iRed_W (g : I q) :
    iRed q ⟨W q * g.val * (W q)⁻¹,
      ((Subgroup.mem_normalizer_iff.mp (W_normal q)) _).mp g.property⟩ = (iRed q g).swap := by
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, Units.ext_iff,iRed_fst,iRed_snd,
    val_resB,residue_apply,toZMod_eq,coe_integral_apply,W_conj]
  simp [(r_pos q).le]

theorem surjective_iRed : Function.Surjective (iRed q) := by
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := surjective_rf q x
  obtain ⟨v,rfl⟩ := surjective_rf q y
  refine ⟨⟨a q (uq q u) * d q (uq q v), mul_mem (by simp [I]) (by simp [I])⟩,
    Prod.ext ((iRed_fst_eq ..).mpr ?_) ((iRed_snd_eq ..).mpr ?_)⟩ <;>
    simp [(r_pos q).le]

theorem exists_fin (x : ℚ_[q]) (hx : ‖x‖ ≤ 1) :
    ∃! j : Fin q.val, ‖x - j.val‖ ≤ r q := by
  let y := PadicInt.toZMod (⟨x,hx⟩ : ℤ_[q])
  have e (m : ℕ) : ‖x - m‖ ≤ r q ↔ y = m := by
    simpa using (toZMod_eq q ⟨x,hx⟩ m).symm
  exact ⟨⟨y.val,y.val_lt⟩, (e _).mpr (ZMod.natCast_zmod_val y).symm,
    fun j hj => Fin.ext (by dsimp; rw [(e _).mp hj, ZMod.val_natCast_of_lt j.isLt])⟩

theorem exists_fin_mul (x y : ℚ_[q]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    ∃! j : Fin q.val, ‖x - j.val * y‖ ≤ r q := by
  refine (existsUnique_congr fun j => ?_).mp (exists_fin q (x/y) (by simpa [norm_div,hy]))
  rw [div_sub' (norm_ne_zero_iff.mp (hy.symm ▸ one_ne_zero)), norm_div, hy, div_one, mul_comm y]

theorem norm_nat (m : ℕ) : ‖(m : ℚ_[q])‖ ≤ 1 := by
  simpa using (m : ℤ_[q]).property

theorem nw_K (m : ℕ) : n q m * w q ∈ K q :=
  mul_mem ((n_mem_K ..).mpr (norm_nat ..)) (w_mem_K q)

theorem nw_not_I (m : ℕ) : n q m * w q ∉ I q := by
  simp [I,mem_K0,(r_lt q).not_ge]

/-- The non-identity K/I cosets have the canonical representatives n(i) w. -/
theorem nw_reps (g) (hg : g ∈ K q) (hn : g ∉ I q) :
    ∃! j : Fin q.val, (n q j.val * w q)⁻¹ * g ∈ I q := by
  have he := ((mem_K _ _).mp hg).1
  have hu : ‖g 1 0‖ = 1 := by
    by_contra h
    exact hn ((mem_K0 ..).mpr ⟨hg, by
      rw [pow_one,← norm_lt_one]; exact (he ..).lt_of_ne h⟩)
  refine (existsUnique_congr fun j => ?_).mp (exists_fin_mul q _ _ (he 0 0) hu)
  rw [I,mem_K0,pow_one,and_iff_right (mul_mem (inv_mem (nw_K ..)) hg),
    _root_.mul_inv_rev,← AddChar.map_neg_eq_inv,Units.val_mul,Units.val_mul,G2.val_w_inv]
  conv_rhs => rw [eta_fin_two g.val]
  simp
  rw [norm_sub_rev, add_comm, sub_eq_add_neg]

def nw : Option (Fin q.val) → GLq q
  | none => 1
  | some j => n q j.val * w q

@[simp] theorem nw_none : nw q none = 1 := by rfl
@[simp] theorem nw_some (j) : nw q (some j) = n q j.val * w q := by rfl

theorem nw_mem : ∀ i, nw q i ∈ K q
  | none => one_mem _
  | some _ => nw_K ..

theorem nw_transversal (g) (hg : g ∈ K q) :
    ∃! i, (nw q i)⁻¹ * g ∈ I q := by
  by_cases h : g ∈ I q
  · refine ⟨none, by simpa, ?_⟩
    rintro (_|i) hi
    · rfl
    · change (n q i.val * w q)⁻¹ * g ∈ I q at hi
      rw [Subgroup.mul_mem_cancel_right _ h, inv_mem_iff] at hi
      exact (nw_not_I _ _ hi).elim
  · obtain ⟨i,hi,hu⟩ := nw_reps q g hg h
    refine ⟨some i,hi,?_⟩
    rintro (_|j) hj
    · exact (h (by simpa using hj)).elim
    · rw [hu j hj]

/-- Left K action permutes the right I-orbits. -/
theorem nw_perm (g) (hg : g ∈ K q) :
    ∃ σ : Equiv.Perm (Option (Fin q.val)),
      ∀ j, (nw q (σ j))⁻¹ * (g * nw q j) ∈ I q := by
  choose f hf using fun j => (nw_transversal q _ (mul_mem hg (nw_mem q j))).exists
  have hin : Function.Injective f := by
    intro i j hij
    apply (nw_transversal q _ (nw_mem q i)).unique (by simp)
    have h := mul_mem (inv_mem (hf j)) (hf i)
    rwa [hij,_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
      _root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin), hf⟩

theorem nw_perm_I (g) (hg : g ∈ I q) :
    ∃ σ : Equiv.Perm (Fin q.val),
      ∀ j, (n q (σ j).val * w q)⁻¹ * (g * (n q j.val * w q)) ∈ I q := by
  obtain ⟨σ,hσ⟩ := nw_perm q g (K0_le _ _ hg)
  have h0 : σ none = none :=
    (nw_transversal q _ (K0_le _ _ hg)).unique (by simpa using hσ none) (by simpa)
  have (i : Fin q.val) : ∃ j, σ (some i) = some j := by
    cases h : σ (some i)
    · rw [← h0] at h
      cases σ.injective h
    · exact ⟨_,rfl⟩
  choose f hf using this
  have hin : Function.Injective f := fun i j h =>
    Option.some.inj (σ.injective (by rw [hf,hf,h]))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),fun j => ?_⟩
  have h := hσ (some j); rw [hf] at h; exact h

theorem nw_mul_W (x) :
    n q x * w q * W q = n q x * a q (πq q) * z q (-1) := by simp [Units.ext_iff]

/-- Diagonal swap under the coset permutation. -/
theorem iRed_nw (g h : I q) (i j : ℕ)
    (e : g.val * (n q i * w q) = n q j * w q * h.val) :
    iRed q h = (iRed q g).swap := by
  simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,Units.ext_iff,iRed_fst,iRed_snd,
    val_resB,residue_apply,toZMod_eq,coe_integral_apply]
  rw [Units.ext_iff,Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,
    eta_fin_two g.val.val,eta_fin_two h.val.val] at e
  simp at e
  have b := ((mem_K0 ..).mp g.property).2
  rw [pow_one] at b
  constructor
  · rw [← e.2.1,add_sub_cancel_right,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_nat ..)).trans b
  · rw [sub_eq_add_neg,e.1.2,add_left_comm, add_neg_cancel, add_zero,
      ← e.2.2,norm_mul,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat ..)).trans b

/-- Iwahori action on right cosets representing the U operator. -/
theorem na_perm_I (g : I q) :
    ∃ σ : Equiv.Perm (Fin q.val), ∀ i, ∃ h : I q, iRed q h = iRed q g ∧
      g.val * (n q i.val * a q (πq q)) = (n q (σ i).val * a q (πq q)) * h.val := by
  obtain ⟨σ,hσ⟩ := nw_perm_I q _ g.property
  refine ⟨σ,fun i => ?_⟩
  let k : I q := ⟨_,hσ i⟩
  have he : g.val * (n q i.val * w q) = n q (σ i).val * w q * k.val :=
    inv_mul_eq_iff_eq_mul.mp rfl
  let h : I q := ⟨(W q)⁻¹ * k.val * ((W q)⁻¹)⁻¹,
    ((Subgroup.mem_normalizer_iff.mp (inv_mem (W_normal q))) _).mp k.property⟩
  have hw : W q * h.val = k.val * W q := by dsimp only [h]; rw [inv_inv,← mul_assoc, mul_inv_cancel_left]
  refine ⟨h,?_,?_⟩
  · apply Prod.swap_injective
    rw [← iRed_W, ← iRed_nw q g k _ _ he]
    apply congrArg (iRed q)
    exact Subtype.ext (by dsimp only; rw [hw,mul_inv_cancel_right])
  · apply mul_right_cancel (b := z q (-1))
    rw [mul_assoc, ← nw_mul_W, ← mul_assoc,he,mul_assoc,← hw,← mul_assoc,nw_mul_W,
      mul_assoc,G2.z_comm,← mul_assoc]
