module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KStem
import Mathlib.LinearAlgebra.Matrix.PosDef
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# The kernel/projective kernel via characters
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class Matrix
open scoped ComplexConjugate

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {x y : Class G}

open scoped ComplexOrder in
lemma matrix_sat {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (hu : aᴴ * a = 1)
    (z : ℂ) (hz : conj z * z = 1) (ht : a.trace = z * n) : a = z • 1 := by
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, sub_mul, mul_sub,
    hu, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_sub, trace_smul,
    smul_eq_mul, trace_conjTranspose, trace_one, ht, Complex.star_def, map_mul,
    map_natCast, Fintype.card_fin]
  linear_combination -(n : ℂ) * hz

lemma rho_one_iff (X : URep G) (g : G) :
    X.ρ g = 1 ↔ X.char g = X.dim :=
  ⟨fun h => by simp [URep.char, h],
   fun h => by simpa using matrix_sat _ (X.unitary g).1 1 (by simp) (h.trans (one_mul _).symm)⟩

/-- Character criterion for trivial action of a subgroup. -/
def Kills (x : Class G) (N : Subgroup G) : Prop := ∀ g ∈ N, x.char g = x.dim

def inc (N : Subgroup G) : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩

lemma kills_comp (x : Class G) (f : H →ₜ* G) (N : Subgroup H) :
    Kills (x.comp f) N ↔ Kills x (N.map f) := by
  simp_rw [Kills, char_comp, dim_comp]
  exact ⟨fun h _ ⟨y,hy,e⟩ => e ▸ h y hy, fun h g hg => h _ ⟨g,hg,rfl⟩⟩

lemma kills_iff (x : Class G) (N : Subgroup G) :
    Kills x N ↔ x.comp (inc N) = x.dim • 1 := by
  have he (n : ℕ) (g : N) : (n • (1 : Class N)).char g = n := by
    change ((charHom _ ) _ ) g = _
    rw [map_nsmul, map_one]
    simp
  constructor
  · intro h; apply char_injective; funext g; rw [char_comp, he]; exact h _ g.2
  · intro h g hg
    change x.char ((inc N) ⟨g,hg⟩) = _
    rw [← char_comp, h, he]

lemma Kills.mono {N M : Subgroup G} (h : Kills x N) (hle : M ≤ N) : Kills x M :=
  fun g hg => h g (hle hg)

lemma Kills.add {N : Subgroup G} (hx : Kills x N) (hy : Kills y N) : Kills (x+y) N := by
  intro g hg
  rw [char_add, Pi.add_apply, hx _ hg, hy _ hg, dim_add, Nat.cast_add]

open scoped ComplexOrder in
lemma Part.kills {N : Subgroup G} : Part x y → Kills y N → Kills x N := by
  rintro ⟨z, rfl⟩ h g hg
  have e := congrArg Complex.re (h g hg)
  rw [char_add, Pi.add_apply, Complex.add_re, dim_add, Complex.natCast_re, Nat.cast_add] at e
  have he := Complex.re_le_norm (x.char g)
  have he' := x.norm_char_le g
  have he'' := (Complex.re_le_norm _).trans (z.norm_char_le g)
  have ht : 0 ≤ x.char g := Complex.re_eq_norm.mp (by linarith)
  apply Complex.ext
  · rw [Complex.natCast_re]; linarith
  · rw [Complex.natCast_im]
    exact ht.2.symm

lemma kills_of_parts {N : Subgroup G} (h : ∀ y : Class G, y.Simple → Part y x → Kills y N) :
    Kills x N := by
  induction x using Class.induction with
  | zero => intro g _; simp
  | step u y ih =>
    exact (h u.val u.simple (Part.left ..)).add
      (ih fun _ hv hp => h _ hv (hp.trans (Part.right ..)))

lemma kills_ad_dim {N : Subgroup G} (hx : (x.comp (inc N)).Simple) (hk : Kills (ad x) N) :
    x.dim = 1 := by
  rw [kills_iff, ad_comp] at hk
  have h := end_simple hx
  have hn (n : ℕ) : (1 : Class N).homDim (n • 1) = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, homDim_add_right, end_simple simple_one, ih]
  rw [← ad_one, hk, hn, ad, dim_mul, dim_dual] at h
  exact (mul_eq_one.mp h).1

lemma scalar_of_ad {g : G} (hd : 0 < x.dim) (h : (ad x).char g = (ad x).dim) :
    ‖x.char g / x.dim‖ = 1 ∧ x.ρ g = (x.char g / x.dim) • 1 := by
  have dn : (x.dim : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ad, dim_mul, dim_dual, char_mul, Pi.mul_apply, char_dual, char_inv, Nat.cast_mul] at h
  have he : conj (x.char g / x.dim) * (x.char g / x.dim) = 1 := by
    rw [map_div₀, map_natCast, div_mul_div_comm, h]
    exact div_self (mul_ne_zero dn dn)
  constructor
  · have hh := congrArg norm he
    rw [norm_mul, RCLike.norm_conj, norm_one] at hh
    nlinarith [norm_nonneg (x.char g / x.dim)]
  · exact matrix_sat _ (x.urep.unitary g).1 _ he (div_mul_cancel₀ _ dn).symm

lemma ad_of_scalar {g : G} {c : ℂ} (h : x.ρ g = c • 1) :
    (ad x).char g = (ad x).dim := by
  rw [ad, dim_mul, dim_dual, char_mul, Pi.mul_apply, char_dual, Nat.cast_mul]
  have e := congrArg trace ((x.ρ.map_mul g⁻¹ g).symm)
  rw [h, mul_smul_comm, mul_one, inv_mul_cancel, map_one, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] at e
  change (x.ρ g⁻¹).trace * (x.ρ g).trace = _
  rw [h, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← mul_assoc, mul_comm _ c, e]

lemma scalar_of_commute {f : H →ₜ* G} (hx : (x.comp f).Simple) {g : G}
    (hh : ∀ h, x.ρ g * x.ρ (f h) = x.ρ (f h) * x.ρ g) : ∃ c : ℂ, x.ρ g = c • 1 := by
  let e := toLpLinAlgEquiv (n := Fin x.dim) (R := ℂ) 2
  have hs := (FRep.Iso.simple (rep_comp x f)).mp hx
  obtain ⟨c,hc⟩ := hs.exists_smul_of_commutes (e (x.ρ g)) fun h => by
    change e (x.ρ g) * e (x.ρ (f h)) = e (x.ρ (f h)) * e (x.ρ g)
    rw [← map_mul, ← map_mul e, hh]
  exact ⟨c,e.injective (by rw [map_smul, map_one]; exact hc)⟩

/-- Projectively centralizing the kernel produces a line. We calculate with matrices
for this short step; the rest can use characters. -/
lemma intersection [IsTopologicalGroup G]
    (N J : Subgroup G) [N.Normal] [J.Normal] (hx : (x.comp (inc N)).Simple)
    (ha : ∀ y : Class G, y.Simple → Part y (ad x) → (y.comp (inc N)).Simple)
    (hl : ∀ y : Class G, y.dim = 1 → Kills y N)
    (hk : Kills (ad x) (N ⊓ J)) :
    Kills (ad x) J := by
  intro g hg
  let f := inc N
  have hd : 0 < x.dim := by simpa [dim_comp] using dim_pos_of_simple hx
  have hd' : (x.dim : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let w (n : N) := g * f n * g⁻¹ * (f n)⁻¹
  let c (n : N) := x.char (w n) / x.dim
  have wmem (n : N) : w n ∈ N ⊓ J := by
    have hn : f n ∈ N := n.2
    constructor
    · exact N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ hn _) (N.inv_mem hn)
    · unfold w
      rw [mul_assoc, mul_assoc, ← mul_assoc (f n)]
      exact J.mul_mem hg (Subgroup.Normal.conj_mem inferInstance _ (J.inv_mem hg) _)
  have cn (n : N) : ‖c n‖ = 1 :=
    (scalar_of_ad hd (hk _ (wmem n))).1
  have sc (n : N) : x.ρ (w n) = c n • 1 :=
    (scalar_of_ad hd (hk _ (wmem n))).2
  let χ : N →ₜ* ℂ := {
    toFun := c
    map_one' := by
      have he : w 1 = 1 := by simp [w]
      unfold c
      rw [he, char_one_group, div_self hd']
    map_mul' := by
      intro n m
      change trace (x.ρ (w (n*m))) / x.dim = _
      apply (div_eq_iff hd').mpr
      have he : w (n*m) = w n * (f n * w m * (f n)⁻¹) := by
        simp only [w, map_mul]
        group
      rw [he, map_mul, sc, map_mul, map_mul, sc, mul_smul_comm, mul_one,
        smul_mul_assoc _ (x.ρ (f n)), ← map_mul, mul_inv_cancel, map_one, smul_mul_assoc, one_mul,
        trace_smul, trace_smul, trace_one, Fintype.card_fin]
      exact (mul_assoc _ _ _).symm
    continuous_toFun := by
      have hw : Continuous w :=
        (((continuous_const.mul f.continuous).mul continuous_const).mul f.continuous.inv)
      exact (x.continuous_char.comp hw).div_const _
  }
  have se (n : N) : x.ρ (g * f n * g⁻¹) = χ n • x.ρ (f n) := by
    have he : g * f n * g⁻¹ = w n * f n := by simp [w]
    rw [he, map_mul, sc, smul_mul_assoc, one_mul]; rfl
  let l : Class N := line χ cn
  have e : l * x.comp f = x.comp f := by
    apply char_injective; funext n
    rw [char_mul, Pi.mul_apply, char_comp, char_line]
    refine Eq.trans ?_ (x.char_conj g _)
    exact (congrArg trace (se n)).trans (trace_smul _ _) |>.symm
  have ld : l.dim = 1 := dim_line ..
  have hp : Part l ((ad x).comp f) := by
    rw [ad_comp]
    exact (self_iff hx ld).mp e
  obtain ⟨y, hy, hp, hq⟩ := find_comp f (simple_of_dim_one ld) hp
  have leq : l = y.comp f := eq_simple (simple_of_dim_one ld) (ha y hy hp) hq
  rw [leq, dim_comp] at ld
  have comm (n : N) : x.ρ g * x.ρ (f n) = x.ρ (f n) * x.ρ g := by
    have he : χ n = 1 := by
      rw [show χ n = l.char n from (char_line _ cn _).symm, leq, char_comp,
        hl y ld (f n) n.2, ld, Nat.cast_one]
    rw [← map_mul, ← inv_mul_cancel_right (g * f n) g, map_mul, se, he, one_smul]
  obtain ⟨z,hz⟩ := scalar_of_commute hx comm
  exact ad_of_scalar hz

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
