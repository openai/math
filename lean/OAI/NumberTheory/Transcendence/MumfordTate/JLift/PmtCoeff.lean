module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtCycle

/-! # Splitting the coefficient field -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Model

open Arith.Local Matrix

variable {p : ℕ} [Fact p.Prime] (M : Model p) {h : ℕ} [NeZero h]

lemma exists_injective_orbit : ∃ x : M.E h, Function.Injective (fun i => M.emb i x) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hh := NeZero.pos h
  have hn := one_lt_pow₀ hp hh.ne'
  have hnd : ¬ p ∣ p ^ h - 1 := by
    intro hd
    have hd' := dvd_pow_self p hh.ne'
    rw [← Nat.sub_add_cancel hn.le, Nat.dvd_add_right hd] at hd'
    exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hp) hd'
  have : NeZero (p ^ h - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qpbar p) (p ^ h - 1)
  let u : unram p := ⟨ζ, root_mem_unram hnd hζ.pow_eq_one⟩
  have he (n : ℕ) : ((arithmetic p ^ n) • u).val = ζ ^ (p ^ n) := by
    have he := ((arithmetic_spec p).pow n).root hnd hζ.pow_eq_one
    rw [inv_pow, inv_inv] at he
    exact he
  have heh : (arithmetic p ^ h) • u = u := by
    apply Subtype.ext
    rw [he, ← Nat.sub_add_cancel hn.le, pow_succ, hζ.pow_eq_one, one_mul]
  obtain ⟨x, hx⟩ := M.emb_range_zero u heh
  refine ⟨x, fun i j hij => ?_⟩
  dsimp only at hij
  rw [M.emb_apply i, M.emb_apply j, hx] at hij
  replace hij := congrArg Subtype.val hij
  rw [he, he,
    ← Nat.sub_add_cancel (show 1 ≤ p ^ i.val from pow_pos hp0 _),
    ← Nat.sub_add_cancel (show 1 ≤ p ^ j.val from pow_pos hp0 _),
    pow_succ, pow_succ] at hij
  have ha (k : ZMod h) : p ^ k.val - 1 < p ^ h - 1 := by
    have := pow_lt_pow_right₀ hp (ZMod.val_lt k)
    have := pow_pos hp0 k.val
    omega
  have ee := hζ.pow_inj (ha i) (ha j) (mul_right_cancel₀ (hζ.ne_zero (by omega)) hij)
  apply ZMod.val_injective _ ((pow_right_strictMono₀ hp).injective _)
  have := pow_pos hp0 i.val
  have := pow_pos hp0 j.val
  omega

lemma emb_injective : Function.Injective (M.emb (h := h)) := by
  obtain ⟨x, hx⟩ := M.exists_injective_orbit (h := h)
  intro i j e
  exact hx (DFunLike.congr_fun e x)

lemma fixed_arithmetic {x : unram p} (hx : arithmetic p • x = x) :
    ∃ y, algebraMap ℚ_[p] (unram p) y = x := by
  suffices x.val ∈ Set.range (algebraMap ℚ_[p] (Qpbar p)) from
    this.imp fun y hy => Subtype.ext hy
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro g
  suffices g • x = x from congrArg Subtype.val this
  refine closure_minimal (t := {g : GQp p | g • x = x}) ?_
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
    (unram_factor_dense (arithmetic_spec p) g)
  rintro _ ⟨n, i, hi, rfl⟩
  change _ • x = x
  rw [mul_smul, smul_unram_of_mem_inertia hi]
  exact (MulAction.stabilizer (GQp p) x).pow_mem
    ((MulAction.stabilizer _ _).inv_mem hx) n

def embMatrix (b : ZMod h → M.E h) : Matrix (ZMod h) (ZMod h) (unram p) :=
  of (fun i j => M.emb i (b j))

lemma exists_embMatrix : ∃ b, IsUnit (M.embMatrix (h := h) b) := by
  obtain ⟨x, hx⟩ := M.exists_injective_orbit (h := h)
  let e := (ZMod.finEquiv h).toEquiv
  let b (j : ZMod h) := x ^ (e.symm j).val
  refine ⟨b, ?_⟩
  have eq : (M.embMatrix b).submatrix e e = vandermonde (fun i => M.emb (e i) x) := by
    ext i j : 1
    change M.emb (e i) (x ^ (e.symm (e j)).val) = _
    rw [map_pow, e.symm_apply_apply]
    rfl
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← det_submatrix_equiv_self e,
    eq, det_vandermonde_ne_zero_iff]
  exact hx.comp e.injective

lemma exists_emb_basis :
    ∃ b : Module.Basis (ZMod h) ℚ_[p] (M.E h), IsUnit (M.embMatrix b) := by
  obtain ⟨b, hb⟩ := M.exists_embMatrix (h := h)
  let f := algebraMap ℚ_[p] (unram p)
  have eq (c : ZMod h → ℚ_[p]) i : M.emb i (∑ j, c j • b j) =
      (M.embMatrix b *ᵥ (fun j => f (c j))) i := by
    simp_rw [map_sum, map_smul, Algebra.smul_def, mul_comm (algebraMap ℚ_[p] (unram p) _)]
    rfl
  have li : LinearIndependent ℚ_[p] b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hzero : (fun j => f (c j)) = 0 := by
      apply mulVec_injective_of_isUnit hb
      rw [mulVec_zero]
      funext k
      rw [← eq, hc, map_zero]
      rfl
    exact (map_eq_zero f).mp (congrFun hzero i)
  suffices ht : ⊤ ≤ Submodule.span ℚ_[p] (Set.range b) from
    ⟨Module.Basis.mk li ht, by rw [Module.Basis.coe_mk]; exact hb⟩
  intro x _
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.mpr hb (fun i => M.emb i x)
  have hcfix : (arithmetic p) • c = c := by
    apply mulVec_injective_of_isUnit hb
    rw [hc]
    funext i
    obtain ⟨i, rfl⟩ : ∃ k, k+1=i := ⟨i-1, sub_add_cancel _ _⟩
    have e : ∑ j, M.emb i (b j) * c j = M.emb i x := congrFun hc i
    change ∑ j, M.emb (i+1) (b j) * ((arithmetic p) • c j) = _
    simp only [emb_add_one, ← e, Finset.smul_sum, smul_mul']
  choose y hy using fun j => fixed_arithmetic (x := c j) (congrFun hcfix j)
  have hc' : (fun j => f (y j)) = c := funext hy
  have hx : ∑ j, y j • b j = x := by
    apply (M.isometry_emb 0).injective
    rw [eq, hc', hc]
  rw [← hx]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))

instance : FiniteDimensional ℚ_[p] (M.E h) :=
  Module.Finite.of_basis (Classical.choose M.exists_emb_basis)

lemma finrank_E (h : ℕ) [NeZero h] : Module.finrank ℚ_[p] (M.E h) = h := by
  obtain ⟨b, -⟩ := M.exists_emb_basis (h := h)
  rw [Module.finrank_eq_card_basis b, ZMod.card]

omit [NeZero h] in
lemma fixed_incl_iff (g : GQp p) (x : M.E h) :
    g • M.incl h x = M.incl h x ↔ ∀ i, g • M.emb i x = M.emb i x := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.smul_apply, incl_apply, ← scalar_act, M.scalar_isometry.injective.eq_iff]

lemma exists_open_fix_incl (h : ℕ) [NeZero h] :
    ∃ G : OpenSubgroup (GQp p), ∀ (g : G) (x : M.E h),
      g.val • M.incl h x = M.incl h x := by
  obtain ⟨b, -⟩ := M.exists_emb_basis (h := h)
  let H := ⨅ i, ⨅ j, MulAction.stabilizer (GQp p) (M.emb i (b j)).val
  have hop : IsOpen (H : Set (GQp p)) := by
    simp only [H, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite
      (fun j => stabilizer_isOpen_of_isIntegral _))
  refine ⟨⟨H, hop⟩, fun g x => (M.fixed_incl_iff ..).mpr (fun i => ?_)⟩
  have he (j) : g.val • M.emb i (b j) = M.emb i (b j) :=
    Subtype.ext (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp g.2 i) j)
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_comm g.val, he]

end OAI.NumberTheory.Transcendence.FF.Model
