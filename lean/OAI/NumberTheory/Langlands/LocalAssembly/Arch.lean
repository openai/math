module

public import OAI.NumberTheory.Langlands.LocalAssembly.Arch.ArchPresentation
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-!
# Archimedean normalization and extension
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalAssembly

open Langlands

open Langlands.LocalWeil Langlands.WeilAtlas

variable {B K L : LObj} [IsArch K]

private theorem time_arch (w : LocalWeil K) :
    localTime K (classArith K w) = ntime K w := by
  have pos (z : ℂˣ) : localTime K (classArith K (ofComplex K z)) = ntime K (ofComplex K z) := by
    apply Multiplicative.toAdd.injective
    rw [ntime_ofComplex, localTime_norm, ← norm_archEmb]
    rcases absDegree_arch K with h | h
    · rw [h, archEmb_classArith_real h, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Complex.normSq_nonneg _), ← Complex.sq_norm, Real.log_inv,
        Real.log_pow, Nat.cast_one, Nat.cast_ofNat, one_mul, neg_neg]
    · rw [h, archEmb_classArith_complex h, norm_inv, Real.log_inv, mul_neg, neg_neg,
        Nat.cast_ofNat]
  induction w using arch_cases with
  | pos z => exact pos z
  | neg h z =>
    rw [map_mul, map_mul, map_mul, pos, ntime_j, classArith_j h]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [localTime_norm]

open Arch

variable [CFT.LocalFormation]

private theorem legit_arch {T : Atlas P B} {a : Arrow B K} (p : Concrete T a)
    {n : ℕ} {b : GArrow K (T.L n)} (d : Cut (T.f n) a b) (hi : High (T.L n))
    (h : ∀ z, coord p.pin b (ofComplex K z) = (z : ℂ)⁻¹) :
    p.Legit := by
  have hc : ClassCriterion K p.pin.cl := by
    refine .of_arch _ (fun hc z => (complex p.pin b d hc _).trans (h z)) ?_ ?_
    · intro hr z
      rw [positive p.pin b d hi hr _ (toGalois_ofComplex _ _), h, map_inv₀, Complex.ofReal_inv]
    · intro hr
      apply Units.ext
      apply (archEmb K).injective
      rw [negative p.pin b d hi hr _ (toGalois_j _), j_sq hr, h]
      simp
  have he : p.cl = classArith K := hc.eq_arch
  exact ⟨fun f => ⟨fun hf => hf.eq_arch.trans he.symm, fun hf => hf.symm ▸ hc⟩,
    fun w => by rw [he]; exact time_arch w⟩

theorem available_arch (T : Atlas P K) (f : Arrow K L) : Available T f := by
  obtain ⟨n, hi, b, d⟩ := ((eventually_high T).and (T.eventually_cut f)).exists
  have := (f.base.isArch_iff f.good).mp ‹IsArch K›
  obtain ⟨p, h⟩ := concrete_arch hi
  refine ⟨p, legit_arch p ⟨(T.f n).comp_id⟩ hi h,
    legit_arch _ (show Cut (T.f n) (f.comp _) b by rwa [f.comp_id]) hi ?_⟩
  intro z
  change e b ((T.rel n).ψ (p.incl (map _ _ (ofComplex L z)))) = _
  rw [e_comp (T.f n) f b d, map_ofComplex]
  change f.archTwist (coord p.pin (T.f n) (ofComplex K _)) = _
  rw [h, map_inv₀, f.coe_archTwistUnits, f.archTwist_involutive (cf f) _]

end OAI.NumberTheory.Langlands.LocalAssembly
