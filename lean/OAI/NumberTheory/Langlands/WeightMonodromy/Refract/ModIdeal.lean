module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Public
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Entries

/-! Representatives modulo the ideal in `two:p:tx`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open MT WChip

/-- Equivalently, representatives may equal the projection only modulo
the ideal in `two:p:tx` (choose the generator indicated). Each such
representative occurs *exactly* on projecting a possibly different lift
of the same seam entry. Thus `WindowDay.recipe` applies as-is. -/
theorem representative_ideal (p : ℕ) [Fact p.Prime] (w : Sweep) :
    ∃ a : Whole p, a ^ (p ^ (2*w.m)) = p ∧
      ∀ (C : Sample p 1) (b : Register C w) (x : AinfC p),
        Stack.teich p w.m (Ball.proj p 1 a) ∣
          (Stack.map p w.m C.embed b - proj p w.m (2*w.m) x) ↔
        ∃ x', toSeam p x' = toSeam p x ∧ represents w C x' b := by
  refine ⟨root p (2*w.m) (Tilt.pFlat p), ?_, fun C b x ↦ ?_⟩
  · rw [root_pow, show 2 * (w.m : ℤ) - ↑(2 * w.m) = 0 from by push_cast; simp,
      root_zero]
    ext
    simp
  rw [← proj_teich]
  change proj p w.m (2*w.m) (post p) ∣ _ ↔ _
  simp_rw [toSeam, Ideal.Quotient.eq, postIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b', e⟩
    obtain ⟨y, rfl⟩ := proj_surj _ _ (2*w.m) b'
    refine ⟨post p * y + x, by simp, ?_⟩
    rw [represents, map_add, map_mul, ← e, sub_add_cancel]
  · rintro ⟨x', h, e⟩
    rw [show Stack.map p w.m C.embed b = _ from e, ← map_sub]
    exact map_dvd _ h

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
