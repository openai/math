module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Monodromy
import OAI.NumberTheory.Langlands.LAG.Torus
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Normalization of pure elements (P7 Z:joint)

One pure element suffices to put the weight cocharacter in the joint
monodromy group. Indeed in an eigenbasis for the element, the powers of
its diagonal tuple are Zariski dense in the subgroup of the torus cut
out by the multiplicative relations amongst the eigenvalues. By purity,
any such relation has total weight zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LAG Module
open scoped EndTopology

variable {Γ : Type} [Group Γ]


theorem eigenbasis {k : Type} [Field k] [IsAlgClosed k] (X : FRep k Γ)
    (g : Γ) (h : Module.End.IsSemisimple (X.ρ g)) {n : ℕ} (hn : X.dim = n) :
    ∃ (b : Basis (Fin n) k X) (a : Fin n → kˣ),
      (∀ j, X.ρ g (b j) = (a j).val • b j) ∧ (∀ j, (a j).val ∈ X.roots g) := by
  subst n
  let s := ⋃ μ, (Module.End.eigenspace (X.ρ g) μ : Set X)
  have hs : ⊤ ≤ Submodule.span k s := by simp [s, Submodule.span_iUnion, h.iSup_eigenspace_eq_top]
  let b' := Basis.ofSpan hs
  let b := b'.reindex (b'.indexEquiv (finBasis k X))
  have hb (j) : b j ∈ s := Basis.ofSpan_subset hs (by simp [b, b'])
  choose a ha using fun j => Set.mem_iUnion.mp (hb j)
  have he (j) : X.ρ g (b j) = a j • b j := End.mem_eigenspace_iff.mp (ha j)
  have hinj := ((End.isUnit_iff (X.ρ g)).mp (X.ρ.asGroupHom g).isUnit).1
  have h0 (j) : a j ≠ 0 := fun e => b.ne_zero j (hinj (by simp [he, e]))
  refine ⟨b, fun j => Units.mk0 (a j) (h0 j), he, fun j => ?_⟩
  change a j ∈ (X.ρ g).charpoly.roots
  rw [Polynomial.mem_roots (X.ρ g).charpoly_monic.ne_zero, ← End.hasEigenvalue_iff_isRoot_charpoly]
  exact (Submodule.ne_bot_iff _).mpr ⟨_, ha j, b.ne_zero j⟩

private theorem prod_zpow_eq {k J : Type} [Field k] (s : Finset J) {z : k}
    (hz : z ≠ 0) (w : J → ℤ) :
    ∏ j ∈ s, z ^ w j = z ^ ∑ j ∈ s, w j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj h => rw [Finset.prod_insert hj, Finset.sum_insert hj, h, zpow_add₀ hz]

private theorem torus {J : Type} [Fintype J] (a : J → ℂˣ) (w : J → ℤ)
    (r : ℝ) (hr : 1 < r) (hn : ∀ j, ‖(a j).val‖ = r ^ w j) (z : ℂˣ) :
    (fun j => z ^ w j) ∈ zClosure ℂ (Set.range fun n : ℕ => a ^ n) := by
  refine mem_zClosure_pow _ _ (fun k hk => Units.ext ?_)
  have h0 := congrArg (fun u : ℂˣ => ‖u.val‖) hk
  have pos : 0 < r := zero_lt_one.trans hr
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one, norm_prod, norm_zpow,
    hn, norm_one, ← zpow_mul, prod_zpow_eq _ pos.ne',
    zpow_eq_one_iff_right₀ pos.le hr.ne'] at h0
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, ← zpow_mul, prod_zpow_eq _ z.ne_zero,
    h0, zpow_zero, Units.val_one]

variable {I : Type} {X : I → FRep ℂ Γ} {w : I → ℤ} {d : I} {q : ℝ} {g : Γ}

def rootInv (hq : 0 < q) : ℂˣ :=
  (Units.mk0 (Real.sqrt q : ℂ) (by exact_mod_cast (Real.sqrt_pos.mpr hq).ne'))⁻¹

private theorem sqrt_zpow (hq : 0 ≤ q) (b : ℤ) :
    Real.sqrt q ^ b = q ^ ((b : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_intCast hq, one_div, mul_comm _ (b : ℝ)]
  rfl

theorem rootInv_zpow (hq : 0 < q) (b : ℤ) :
    (rootInv hq ^ b).val = ((q ^ (-(b : ℝ) / 2) : ℝ) : ℂ) := by
  rw [Units.val_zpow_eq_zpow_val, neg_div, Real.rpow_neg hq.le, ← sqrt_zpow hq.le]
  simp [rootInv]

namespace PureAt

theorem pos (h : PureAt X w d q g) : 0 < q := zero_lt_one.trans h.gt_one

private theorem diag (h : PureAt X w d q g) (i : I) :
    ∃ (b : Basis (Fin (X i).dim) ℂ (X i)) (a : Fin (X i).dim → ℂˣ),
      diagonal b a = tuple X g i ∧ ∀ j, ‖(a j).val‖ = Real.sqrt q ^ w i := by
  obtain ⟨b, a, ha, hr⟩ := eigenbasis _ _ (h.ss i) rfl
  refine ⟨b, a, Units.ext (b.ext fun j => ?_), fun j => ?_⟩
  · rw [diagonal_apply, ← ha]
    rfl
  · rw [h.norm _ _ (hr j), sqrt_zpow h.pos.le]

private theorem diag_lam (i : I) (b : Basis (Fin (X i).dim) ℂ (X i)) (z : ℂˣ) :
    diagonal b (fun _ => z ^ w i) = lam X w z i := by
  refine Units.ext (b.ext fun j => ?_)
  rw [diagonal_apply, lam_apply]
  rfl

theorem central [Finite I] (h : PureAt X w d q g) (z : ℂˣ) : lam X w z ∈ G X := by
  choose b a ha hn using h.diag
  let := Fintype.ofFinite I
  let J := (i : I) × Fin (X i).dim
  let f : (J → ℂˣ) →* Ambient X := MonoidHom.pi fun i =>
    (diagonal (b i)).comp (MonoidHom.pi (fun j => Pi.evalMonoidHom _ ⟨i,j⟩))
  have hf : Regular ℂ f :=
    regular_pi fun i => (regular_diagonal (b i)).comp (regular_pi fun _ => regular_apply _)
  let t (j : J) := w j.1
  let u (j : J) := a j.1 j.2
  have hu : f u = tuple X g := funext ha
  have ht : f (fun j => z ^ t j) = lam X w z := funext fun i => diag_lam i (b i) z
  have hr : 1 < Real.sqrt q := by simpa using Real.sqrt_lt_sqrt zero_le_one h.gt_one
  rw [← ht]
  refine hf.mapsTo_zClosure (u := Set.range (tuple X)) ?_
    (torus u t _ hr (fun j => hn j.1 j.2) z)
  rintro _ ⟨n, rfl⟩
  exact ⟨g ^ n, by rw [map_pow, map_pow, hu]⟩

theorem compact (h : PureAt X w d q g) :
    CompactElement (lam X w (rootInv h.pos) * tuple X g) := by
  refine CompactElement.pi fun i => ?_
  obtain ⟨b, a, ha, hn⟩ := h.diag i
  rw [Pi.mul_apply, ← diag_lam i b, ← ha, ← map_mul]
  refine CompactElement.diag b fun j => ?_
  rw [Pi.mul_apply, Units.val_mul, rootInv_zpow, norm_mul, hn, sqrt_zpow h.pos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h.pos.le _),
      ← Real.rpow_add h.pos, neg_div, neg_add_cancel, Real.rpow_zero]

end PureAt

theorem block_ext {a b : G X} (h : ∀ i, (block X i).ρ a = (block X i).ρ b) :
    a = b :=
  Subtype.ext (funext fun i => Units.ext (h i))

variable {K : Subgroup (G1 X d)}

theorem Represents.unique (hK : CompactForm K) {x y : K}
    (hx : Represents w q g x) (hy : Represents w q g y) : IsConj x y := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  obtain rfl : a = b := Subtype.ext (block_ext fun i => by rw [ha, hb])
  exact hK.isConj (hx.symm.trans hy)

namespace Centered

variable (h : Centered X w d)

private theorem formula (hq : 0 < q) (g : Γ) (i : I) :
    (block X i).ρ (h.cochar (rootInv hq) * rep X g) =
      ((q ^ (-(w i : ℝ) / 2) : ℝ) : ℂ) • (X i).ρ g := by
  rw [map_mul, h.homogeneous_block i, rootInv_zpow, smul_mul_assoc, one_mul]
  rfl

include h in
theorem exists_rep [Finite I] (hK : CompactForm K) (hg : PureAt X w d q g) :
    ∃ x : K, Represents w q g x := by
  have ha : ν X d (h.cochar (rootInv hg.pos) * rep X g) = 1 := by
    rw [map_mul, ν_cochar]
    apply Units.ext
    rw [Units.val_mul, ν_rep, hg.det, Units.val_one, ← zpow_ofNat, rootInv_zpow]
    norm_num
    rw [Real.rpow_neg_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hg.pos.ne', Complex.ofReal_one]
  let a : G1 X d := ⟨_, ha⟩
  have hc : CompactElement a :=
    .of_map (G1 X d).subtype (CoordEmbedding.subgroup_subtype (k := ℂ) _).isClosedEmbedding
      (.of_map (G X).subtype (CoordEmbedding.subgroup_subtype (k := ℂ) _).isClosedEmbedding
        hg.compact)
  obtain ⟨x, hx⟩ := hK.exists_isConj hc
  exact ⟨x, a, h.formula hg.pos g, hx⟩

variable {h}

theorem Homogeneous.char_rep (hq : 0 < q) {Y : FRep ℂ (G X)} {b : ℤ}
    (hy : h.Homogeneous b Y) {x : K} (hx : Represents w q g x) :
    Y.char x.val.val = (q ^ (-(b : ℝ) / 2) : ℝ) • Y.char (rep X g) := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨u, hu⟩ := isConj_iff.mp hx
  have he : Y.char x.val.val = Y.char a := by
    rw [← hu]
    exact Y.char_conj _ _
  have hf : a.val = h.cochar (rootInv hq) * rep X g :=
    block_ext fun i => (ha i).trans (h.formula hq g i).symm
  rw [he, hf, FRep.char, map_mul, hy, smul_mul_assoc, one_mul, map_smul, rootInv_zpow]
  rfl

end Centered
end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
