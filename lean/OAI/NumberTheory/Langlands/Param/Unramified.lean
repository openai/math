module

public import OAI.NumberTheory.Langlands.TensorIndBasic
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

import OAI.NumberTheory.Langlands.Transitive
import OAI.NumberTheory.Langlands.ParamRestriction

/-! # Unramified tensor induction power-trace formula -/

public section

namespace OAI.NumberTheory.Langlands.Param

section

variable {G : Type} {H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [SeparatelyContinuousMul G] {P : Param H} {f : H →ₜ* G}

set_option backward.isDefEq.respectTransparency.types false in
theorem TrivialOn.tind {S : Subgroup G} [hn : S.Normal]
    (h : P.TrivialOn (S.comap f.toMonoidHom))
    (hf : GoodInd f) (hS : S ≤ f.toMonoidHom.range) :
    (P.tind f).TrivialOn S := by
  rw [trivialOn_iff_char]
  intro g hg
  let := hf.finiteIndex
  let ι := G ⧸ f.toMonoidHom.range
  let := Fintype.ofFinite ι
  let r : ι → G := Quotient.out
  choose t ht using fun i ↦ hS (hn.conj_mem' g hg (r i))
  have hc : IndCycles f.toMonoidHom g (fun _ ↦ 1) r t := by
    refine ⟨fun _ ↦ Nat.one_pos, fun i ↦ ?_, ?_⟩
    · rw [ht, ← mul_assoc, mul_inv_cancel_left, pow_one]
    · apply Function.bijective_iff_has_inverse.mpr
      refine ⟨fun i ↦ ⟨i, 0⟩, ?_, ?_⟩
      · rintro ⟨i, n⟩
        fin_cases n
        simp [r]
        exact QuotientGroup.out_eq' _
      · intro i
        simp [r]
        exact QuotientGroup.out_eq' _
  have he i : P.char (t i) = P.dim := by
    apply h.char
    rw [Subgroup.mem_comap, ht]
    exact hn.conj_mem' g hg _
  rw [char_tind_cycles _ hf hc, dim_tind _ hf]
  have eq : Fintype.card ι = f.toMonoidHom.range.index :=
    (Nat.card_eq_fintype_card (α := ι)).symm
  simp [he, eq]

end

open WeilDegree

variable {W : Type} {W' : Type*}
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']

private theorem range_dvd (S : Subgroup (W × SU2)) {d : ℕ}
    (hd : d ≠ 0) (hi : S.index = d)
    (h : ∀ x ∈ S, (d : ℤ) ∣ deg x.1) (x : W × SU2) :
    x ∈ S ↔ (d : ℤ) ∣ deg x.1 := by
  let f : W × SU2 →* Multiplicative (ZMod d) :=
    { toFun := fun x ↦ .ofAdd (deg x.1)
      map_one' := by simp
      map_mul' := by simp }
  have : NeZero d := ⟨hd⟩
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.toAdd
    obtain ⟨w, rfl⟩ := deg_surjective (W := W) a
    exact ⟨(w, 1), ha⟩
  have he y : y ∈ f.ker ↔ (d : ℤ) ∣ deg y.1 := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have le : S ≤ f.ker := fun y hy ↦ (he y).mpr (h y hy)
  have e : f.ker.index = d := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs]
    simp [Nat.card_eq_fintype_card]
  rw [le.antisymm ?_, he]
  rw [← Subgroup.relIndex_eq_one]
  apply mul_right_cancel₀ (e.symm ▸ hd : f.ker.index ≠ 0)
  rw [Subgroup.relIndex_mul_index le, one_mul, hi, e]

theorem Unramified.tind_formula {P : Param (W' × SU2)} (h : P.Unramified)
    {f : W' × SU2 →ₜ* W × SU2} (hf : GoodInd f)
    {d : ℕ} (hi : f.toMonoidHom.range.index = d)
    (he : ∀ x, deg (f x).1 = d * deg x.1) :
    (P.tind f).Unramified ∧
    ∀ (g : W × SU2), deg g.1 = -1 → ∀ a : ℕ,
      (P.tind f).char (g ^ a) =
        P.char (((frob W')⁻¹, 1) ^ (a / d.gcd a)) ^ d.gcd a := by
  have hd : d ≠ 0 := hi ▸ hf.index_ne_zero
  have ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  have r := range_dvd _ hd hi (by rintro _ ⟨x, rfl⟩; exact ⟨_, he x⟩)
  constructor
  · apply TrivialOn.tind _ hf
    · intro x hx
      rw [r, (mem_inertia _).mp hx.1]
      exact dvd_zero _
    · refine TrivialOn.mono h ?_
      intro x hx
      refine ⟨(mem_inertia _).mpr ?_, trivial⟩
      have hz : deg (f x).1 = 0 := (mem_inertia _).mp hx.1
      rwa [he, mul_eq_zero, or_iff_right ne] at hz
  · intro g hg a
    obtain ⟨x, hx⟩ := (r (g ^ d)).mpr (by rw [Prod.pow_fst, deg_pow]; exact dvd_mul_right ..)
    have hx' : deg x.1 = -1 := by
      apply mul_left_cancel₀ ne
      change f x = _ at hx
      rw [← he, hx, Prod.pow_fst, deg_pow, hg]
    have hb (n : ℕ) (hn : g ^ n ∈ f.toMonoidHom.range) : d ∣ n := by
      rw [r, Prod.pow_fst, deg_pow, hg, mul_neg_one, dvd_neg] at hn
      exact_mod_cast hn
    rw [P.char_tind_pow_transitive hf hi.symm hx hb a]
    congr 1
    let y : W' × SU2 := ((frob W')⁻¹, 1)
    let b := a / d.gcd a
    have hu : x ^ b / y ^ b ∈ (inertia W').prod (⊤ : Subgroup SU2) := by
      refine ⟨(mem_inertia _).mpr ?_, trivial⟩
      simp [hx', y]
    simpa only [div_mul_cancel] using TrivialOn.char_mul h hu (y ^ b)

end OAI.NumberTheory.Langlands.Param
