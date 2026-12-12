module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell

/-!
# Injectivity in first cohomology and adic torsion-freeness

Injection of constant coefficients induces injection in H¹,
since H⁰ carries surjections to surjections. Thus classical
adic H¹ is torsion-free, for arbitrary schemes.
-/

public section
open Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Et
open Deep Deep.ATower

variable (X : Scheme.{0})
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

-- See also tower_zero_surj via lcEquiv. Here directly split the underlying
-- map of sets, allowing fewer imports.
lemma post_surjective_zero {f : A →+ B} (hf : Surjective f) :
    Surjective ((post X f).H 0) := by
  choose s h using hf
  intro x
  obtain ⟨z, rfl⟩ := (CxSh.intoRsections_bijective_H (coeff_isGE B X)).surjective x
  obtain ⟨b, -, rfl⟩ := Cx.cl_surj z
  let r : (Cx.single 0 B).E 0 → (Cx.single 0 A).E 0 :=
    fun t => Cx.single.mk 0 (s (Cx.single.val t))
  let a : (coeff A X).globalCx.E 0 :=
    CxSh.mkSection _ _ ((Sheets.map_const _ r).comp (CxSh.map_sectionEval b))
  refine ⟨(coeff A X).intoRsections.H 0 ((coeff A X).globalCx.cl a), ?_⟩
  have e : ((coeffPost X f).onSection _).f 0 a = b := by
    apply CxSh.section_ext
    intro p t
    change Cx.single.mk 0 (f (s _)) = _
    rw [h]
    rfl
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, post, ← CxSh.Hom.intoRsections,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.Hom.H_cl _ (show (coeff A X).globalCx.Cycle a from rfl), e]

lemma post_injective_one {f : A →+ B} (hf : Injective f) :
    Injective ((post X f).H 1) := by
  let g := QuotientAddGroup.mk' f.range
  have he : Exact f g := fun _ => QuotientAddGroup.eq_zero_iff _
  have hg : Surjective g := QuotientAddGroup.mk'_surjective _
  let seq := shortExact_post X hf he hg
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (seq.exact_left (show (0 : ℤ) + 1 = 1 from rfl) x).mp hx
  exact (seq.exact_right _ z).mpr (post_surjective_zero X hg z)

variable (p : ℕ) [Fact p.Prime]

instance torsionFree_one : Module.IsTorsionFree ℤ_[p] (cohomZ X p 1) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x hx
  by_cases hr : r = 0
  · exact .inl hr
  right
  obtain ⟨u, n, e⟩ : ∃ (u : ℤ_[p]ˣ) (n : ℕ), r = (u : ℤ_[p]) * (p : ℤ_[p]) ^ n :=
    ⟨_, _, PadicInt.unitCoeff_spec hr⟩
  rw [e, mul_smul, ← Units.smul_def, smul_eq_zero_iff_eq, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul] at hx
  ext m
  apply post_injective_one X (inc_injective p m n)
  let R := ZMod (p ^ (m+n))
  have h : (inc p m n).comp ((base p).map (Nat.le_add_right m n)) =
      DistribSMul.toAddMonoidHom R (p ^ n : R) := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
    rw [AddMonoidHom.comp_apply, base_map_intCast, inc_intCast, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast]
    rfl
  let z : cohom R X 1 := x (m+n)
  rw [Lim.zero_apply, map_zero, ← x.compat (Nat.le_add_right m n), tower_map, show x (m+n) = z from rfl,
    ← AddMonoidHom.comp_apply _ _ z, ← Cx.Hom.comp_H, ← post_comp, h,
    post_smul, Cx.smulMap_H_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact congrArg (fun y : cohomZ X p 1 => y (m+n)) hx

end OAI.NumberTheory.Transcendence.Et
