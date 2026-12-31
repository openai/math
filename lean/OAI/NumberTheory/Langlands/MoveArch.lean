module

public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.LocalArc
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
import OAI.NumberTheory.Langlands.SecondCountable
import OAI.NumberTheory.Langlands.LocalArc.Correct

/-!
# Local parameters: moving archimedean places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.NumberField Langlands.LocalWeil

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]

/-- Change of field at infinity. On the positive sheet the compatibility
is exact; on the negative sheet what follows is compatibility up to inner. -/
class FullLocalMoveArch : Prop where
  transport_arch {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {v : InfinitePlace F} {P : Prolong K ι v}
    {w : InfinitePlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) (z) :
    b.a.map (Q.locInf (ofComplex _ z)) =
      P.locInf (LocalWeil.map b.g b.continuous (ofComplex _ z))


private theorem half_turn {d : ℂˣ} (h : d * star d = 1) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ d * star c = c := by
  have hn : ‖(d : ℂ)‖ ^ 2 = 1 := by
    simpa [sq] using congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) h
  have hn' : ‖(d : ℂ)‖ = 1 := by nlinarith [norm_nonneg (d : ℂ)]
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (show 0 < (2:ℕ) from by decide)
  rw [← hc, norm_pow] at hn'
  have hc1 : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  refine ⟨Units.mk0 c (norm_ne_zero_iff.mp (hc1.symm ▸ one_ne_zero)), hc1, Units.ext ?_⟩
  change (d : ℂ) * (starRingEnd ℂ) c = c
  rw [← hc, sq, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
  simp

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]

private theorem arch_aux
    {Z : Type*} [Group Z] (f g : LocalWeil L →* Z)
    (hi : Function.Injective g)
    (hp : ∀ z, f (ofComplex _ z) = g (ofComplex _ z))
    (hr : ∀ x, ∃ d, f x * (g x)⁻¹ = g (ofComplex _ d)) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ ∀ x,
      f x * g (ofComplex _ c) = g (ofComplex _ c) * g x := by
  rcases absDegree_arch L with h|h
  swap
  · refine ⟨1, by simp, fun x => ?_⟩
    obtain ⟨z,rfl⟩ := surjective_ofComplex h x
    simp [hp]
  obtain ⟨d,hd⟩ := hr (j L)
  rw [mul_inv_eq_iff_eq_mul, ← map_mul] at hd
  have he : (ofComplex L d * j L)^2 = (j L)^2 := by
    apply hi
    rw [map_pow, ← hd, ← map_pow, j_sq h, hp]
  rw [sq,sq, mul_assoc, ← mul_assoc (j L), j_mul_ofComplex h,
      mul_assoc (ofComplex L (star d)), ← mul_assoc (ofComplex L d),
      ← map_mul, mul_eq_right] at he
  obtain ⟨c,hc,hcd⟩ := half_turn (injective_ofComplex L (he.trans (map_one _).symm))
  refine ⟨c,hc, fun x => ?_⟩
  have hp' z : f (ofComplex _ z) * g (ofComplex _ c) = g (ofComplex _ c) * g (ofComplex _ z) := by
    rw [hp, ← map_mul, ← map_mul, mul_comm z, map_mul, map_mul]
  have hj : f (j L) * g (ofComplex _ c) = g (ofComplex _ c) * g (j L) := by
    rw [hd, ← map_mul, mul_assoc, j_mul_ofComplex h,
        ← mul_assoc, ← map_mul, hcd, map_mul]
  exact arch_cases x hp' fun _ z => by rw [map_mul, mul_assoc, hj,
      ← mul_assoc, hp', mul_assoc, map_mul]

variable {K} {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace Prolong
variable [FullLocalBasic K] {v : InfinitePlace F} (P : Prolong K ι v)

lemma exists_locInf_ofComplex {z} (hz : z ∈ P.D) (h : ZF.gal K ι z = 1) :
    ∃ c, P.locInf (ofComplex _ c) = z := by
  obtain ⟨y,rfl⟩ := (show z ∈ Set.range P.locInf from P.range_locInf.symm ▸ hz)
  rw [gal_locInf] at h
  obtain ⟨c,rfl⟩ := (toGalois_eq_one_iff_arch _ _).mp
    (P.loc.galMap_injective_local (h.trans (map_one _).symm))
  exact ⟨c,rfl⟩

/-- Compatibility on the positive sheet determines the map up to angle conjugacy. -/
theorem locInf_unique_map
    (g : ClosureHom v.Comp L) (hg : Continuous g.base)
    (f : LocalWeil L →* ZF K ι)
    (hf : ∀ x, f x ∈ P.D)
    (hgal : ∀ x, ZF.gal K ι (f x) = P.loc.galMap (g.galMap (toGalois _ x)))
    (h : ∀ z, f (ofComplex _ z) = P.locInf (map g hg (ofComplex _ z))) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ ∀ x, f x =
      P.locInf (ofComplex _ c * map g hg x * (ofComplex _ c)⁻¹) := by
  refine Exists.elim (arch_aux f (P.locInf.comp (map g hg)).toMonoidHom
    (P.locInf_injective.comp (injective_map _ _)) h ?_) ?_
  swap
  · rintro c ⟨hc,h'⟩
    refine ⟨g.archTwistUnits c, by simp [g.norm_archTwist hg, hc], fun x => ?_⟩
    rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, map_mul, ← map_ofComplex g hg]
    exact h' x
  · intro x
    obtain ⟨z,hz⟩ := P.exists_locInf_ofComplex
      (P.D.mul_mem (hf x) (P.D.inv_mem (P.locInf_mem (map g hg x)))) (by
        rw [map_mul, hgal, map_inv, gal_locInf, toGalois_map, mul_inv_cancel])
    refine ⟨g.archTwistUnits z,?_⟩
    change _ = P.locInf (map g hg _)
    rw [map_ofComplex, g.archTwistUnits_involutive hg, hz]
    rfl

theorem locInf_unique
    (f : LocalWeil v.Comp →* ZF K ι)
    (hf : ∀ x, f x ∈ P.D)
    (hgal : ∀ x, ZF.gal K ι (f x) = P.loc.galMap (toGalois _ x))
    (h : ∀ z, f (ofComplex _ z) = P.locInf (ofComplex _ z)) :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ ∀ x, f x =
      P.locInf (ofComplex _ c * x * (ofComplex _ c)⁻¹) := by
  simpa only [map_id_apply] using
    P.locInf_unique_map (.id _) continuous_id f hf (by simpa using hgal)
      (by simpa only [map_id_apply] using h)

end Prolong

namespace LocalArc
variable {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

/-- Strict compatibility, including on the negative sheet. -/
def StrictArch : Prop :=
  ∀ x, b.a.map (Q.locInf x) = P.locInf (LocalWeil.map b.g b.continuous x)

theorem strictArch_of_complex [FullLocalMoveArch K] (h : absDegree w.Comp = 2) :
    b.StrictArch := by
  intro x
  obtain ⟨z,rfl⟩ := surjective_ofComplex h x
  exact FullLocalMoveArch.transport_arch b z

variable [FullLocalBasic K]

lemma StrictArch.mem_range {b : LocalArc P Q} (hb : b.StrictArch) (x) :
    x ∈ Set.range (LocalWeil.map b.g b.continuous) ↔ P.locInf x ∈ Set.range b.a.map := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,hb _⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ : z ∈ Set.range Q.locInf := by
      rw [Q.range_locInf]
      exact (b.map_mem_iff _).mp (hz.symm ▸ P.locInf_mem x)
    exact ⟨y,P.locInf_injective ((hb y).symm.trans hz)⟩

variable [FullLocalMoveArch K]

theorem inner_locInf :
    ∃ c : ℂˣ, ‖(c : ℂ)‖ = 1 ∧ ∀ x, b.a.map (Q.locInf x) =
      P.locInf (ofComplex _ c * LocalWeil.map b.g b.continuous x * (ofComplex _ c)⁻¹) := by
  refine P.locInf_unique_map _ _ (b.a.map.comp Q.locInf).toMonoidHom
    (fun _ => (b.map_mem_iff _).mpr (Q.locInf_mem _)) ?_ (FullLocalMoveArch.transport_arch b)
  intro x
  change ZF.gal _ _ (b.a.map (Q.locInf _)) = _
  rw [b.a.gal_map, Q.gal_locInf, ← ClosureHom.comp_galMap_apply,
      ← b.square, ClosureHom.comp_galMap_apply]

omit [FullLocal K] [FullLocalBasic K] [FullLocalMoveArch K] in
lemma map_congr {b' : LocalArc P Q} (h : b.g = b'.g) :
    LocalWeil.map b.g b.continuous = LocalWeil.map b'.g b'.continuous := by
  congr 1

/-- The conjugator can be corrected to give strict compatibility on both sheets. -/
theorem exists_strictArch :
    ∃ b' : LocalArc P Q, b'.StrictArch ∧ b'.a.f = b.a.f ∧ b'.g = b.g := by
  obtain ⟨c,-,hc⟩ := b.inner_locInf
  obtain ⟨b', hf, hg, -, h⟩ := b.exists_corrected _ (P.locInf_mem ((ofComplex _ c)⁻¹))
    (by rw [P.gal_locInf, map_inv, toGalois_ofComplex, inv_one, map_one])
  refine ⟨b',fun x => ?_,hf,hg⟩
  rw [h,hc,b'.map_congr hg]
  simp [mul_assoc]

end LocalArc
end OAI.NumberTheory.Langlands
