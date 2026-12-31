module

public import OAI.RepresentationTheory.Langlands.InductionCosetSection

/-! Coset representatives for the composition. -/

public section

namespace OAI.RepresentationTheory.Langlands.CosetSection

variable {G H K : Type*} [Group G] [Group H] [Group K] {f : H →* G} {g : K →* H}

theorem bijective_prod (s : CosetSection f) (t : CosetSection g)
    (hf : Function.Injective f) :
    Function.Bijective (fun ij : (G ⧸ f.range) × (H ⧸ g.range) =>
      ((s ij.1 * f (t ij.2) : G) : G ⧸ (f.comp g).range)) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨k, hk⟩ := (coset_eq_iff (f.comp g)).mp h
    change s i * f (t j) * f (g k) = s i' * f (t j') at hk
    rw [mul_assoc, ← map_mul] at hk
    have hi := congrArg (QuotientGroup.mk (s := f.range)) hk
    rw [coset_mul_apply, coset_mul_apply, mk_apply, mk_apply] at hi
    subst i'
    have hj := (coset_eq_iff g).mpr ⟨k, hf (mul_left_cancel hk)⟩
    rw [mk_apply, mk_apply] at hj
    rw [hj]
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨x, s.tail x⟩, (coset_eq_iff (f.comp g)).mpr ⟨t.tail (s.tail x), ?_⟩⟩
    change s ↑x * f (t _) * (f.comp g) _ = x
    rw [mul_assoc, MonoidHom.comp_apply, ← map_mul, mul_tail, mul_tail]

end OAI.RepresentationTheory.Langlands.CosetSection
