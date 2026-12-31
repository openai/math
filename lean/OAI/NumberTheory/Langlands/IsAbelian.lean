module

public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Intrinsic characterization of abelianness

In an additive category, abelianness means each morphism admits a factorization
in terms of two kernel-cokernel pairs (without reference to coordinates).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {W X Y Z : C}

/-- Short exact sequence by universal properties. -/
structure ShortA (f : Mor X Y) (g : Mor Y Z) : Prop where
  zero : f ≫ₐ g = 0
  kernel : ∀ ⦃W⦄ (k : Mor W Y), k ≫ₐ g = 0 → ∃! a, a ≫ₐ f = k
  cokernel : ∀ ⦃W⦄ (k : Mor Y W), f ≫ₐ k = 0 → ∃! a, g ≫ₐ a = k

/-- Abelianness as a property of an additive category. -/
def Ac.IsAbelian (C : Ac) : Prop :=
  ∀ ⦃X Y : C⦄ (f : Mor X Y),
    ∃ (K I Q : C) (k : Mor K X) (p : Mor X I) (i : Mor I Y) (q : Mor Y Q),
      p ≫ₐ i = f ∧ ShortA k p ∧ ShortA i q

def Mor.CancelRight (f : Mor X Y) : Prop :=
  ∀ ⦃W⦄ ⦃s t : Mor W X⦄, s ≫ₐ f = t ≫ₐ f → s = t

def Mor.CancelLeft (f : Mor X Y) : Prop :=
  ∀ ⦃W⦄ ⦃s t : Mor Y W⦄, f ≫ₐ s = f ≫ₐ t → s = t

structure KernelA (f : Mor X Y) (g : Mor Y Z) : Prop where
  zero : f ≫ₐ g = 0
  kernel : ∀ ⦃W⦄ (k : Mor W Y), k ≫ₐ g = 0 → ∃! a, a ≫ₐ f = k

structure CokernelA (f : Mor X Y) (g : Mor Y Z) : Prop where
  zero : f ≫ₐ g = 0
  cokernel : ∀ ⦃W⦄ (k : Mor Y W), f ≫ₐ k = 0 → ∃! a, g ≫ₐ a = k

variable {f : Mor X Y} {g : Mor Y Z}

theorem ShortA.ker (h : ShortA f g) : KernelA f g := ⟨h.zero, h.kernel⟩
theorem ShortA.coker (h : ShortA f g) : CokernelA f g := ⟨h.zero, h.cokernel⟩

theorem shortA_iff_and : ShortA f g ↔ KernelA f g ∧ CokernelA f g :=
  ⟨fun h => ⟨h.ker, h.coker⟩, fun ⟨h, h'⟩ => ⟨h.zero, h.kernel, h'.cokernel⟩⟩

theorem KernelA.cancel (h : KernelA f g) : f.CancelRight := fun _ s _ he =>
  (h.kernel (s ≫ₐ f) (by simp [h.zero])).unique rfl he.symm

theorem CokernelA.cancel (h : CokernelA f g) : g.CancelLeft := fun _ s _ he =>
  (h.cokernel (g ≫ₐ s) (by rw [← Mor.seq_assoc, h.zero, Mor.zero_seq])).unique rfl he.symm

theorem KernelA.of_cancel (h : f.CancelRight) (z : f ≫ₐ g = 0)
    (u : ∀ ⦃W⦄ (k : Mor W Y), k ≫ₐ g = 0 → ∃ a, a ≫ₐ f = k) :
    KernelA f g :=
  ⟨z, fun _ k hk =>
    let ⟨a, ha⟩ := u k hk
    ⟨a, ha, fun _ hb => h (hb.trans ha.symm)⟩⟩

theorem CokernelA.of_cancel (h : g.CancelLeft) (z : f ≫ₐ g = 0)
    (u : ∀ ⦃W⦄ (k : Mor Y W), f ≫ₐ k = 0 → ∃ a, g ≫ₐ a = k) :
    CokernelA f g :=
  ⟨z, fun _ k hk =>
    let ⟨a, ha⟩ := u k hk
    ⟨a, ha, fun _ hb => h (hb.trans ha.symm)⟩⟩

theorem KernelA.seq (h : KernelA f g) {i : Mor Z W} (hi : i.CancelRight) :
    KernelA f (g ≫ₐ i) where
  zero := by rw [← Mor.seq_assoc, h.zero, Mor.zero_seq]
  kernel _ k hk := h.kernel k (hi (by simp [hk]))

theorem CokernelA.seq (h : CokernelA f g) {p : Mor W X} (hp : p.CancelLeft) :
    CokernelA (p ≫ₐ f) g where
  zero := by simp [h.zero]
  cokernel _ k hk := h.cokernel k (hp (by rw [← Mor.seq_assoc, hk, Mor.seq_zero]))

namespace Ac.IsAbelian

theorem kernel (h : C.IsAbelian) (f : Mor X Y) : ∃ (K : C) (k : Mor K X), KernelA k f := by
  obtain ⟨_, _, _, k, _, _, _, rfl, h₁, h₂⟩ := h f
  exact ⟨_, k, h₁.ker.seq h₂.ker.cancel⟩

theorem cokernel (h : C.IsAbelian) (f : Mor X Y) : ∃ (Q : C) (q : Mor Y Q), CokernelA f q := by
  obtain ⟨_, _, _, _, _, _, q, rfl, h₁, h₂⟩ := h f
  exact ⟨_, q, h₂.coker.seq h₁.coker.cancel⟩

theorem normalMono (h : C.IsAbelian) (hf : f.CancelRight) :
    ∃ (Q : C) (q : Mor Y Q), ShortA f q := by
  obtain ⟨_, _, _, k, p, i, q, rfl, h₁, h₂⟩ := h f
  have c := h₂.coker.seq h₁.coker.cancel
  refine ⟨_, q, shortA_iff_and.mpr ⟨.of_cancel hf c.zero (fun _ a ha => ?_), c⟩⟩
  have hk : k = 0 := hf (by rw [← Mor.seq_assoc, h₁.zero]; simp)
  obtain ⟨s, hs⟩ := (h₁.cokernel (aid _) (by simp [hk])).exists
  have hi : s ≫ₐ p ≫ₐ i = i := h₁.coker.cancel (by rw [← Mor.seq_assoc, hs]; simp)
  obtain ⟨b, hb⟩ := (h₂.kernel a ha).exists
  exact ⟨b ≫ₐ s, by simp [hi, hb]⟩

theorem normalEpi (h : C.IsAbelian) (hf : f.CancelLeft) :
    ∃ (K : C) (k : Mor K X), ShortA k f := by
  obtain ⟨_, _, _, k, p, i, q, rfl, h₁, h₂⟩ := h f
  have c := h₁.ker.seq h₂.ker.cancel
  refine ⟨_, k, shortA_iff_and.mpr ⟨c, .of_cancel hf c.zero (fun _ a ha => ?_)⟩⟩
  have hq : q = 0 := hf (by simp [h₂.zero])
  obtain ⟨s, hs⟩ := (h₂.kernel (aid _) (by simp [hq])).exists
  have hp : (p ≫ₐ i) ≫ₐ s = p := h₂.ker.cancel (by simp [hs])
  obtain ⟨b, hb⟩ := (h₁.cokernel a ha).exists
  exact ⟨s ≫ₐ b, by rw [← Mor.seq_assoc, hp, hb]⟩

end Ac.IsAbelian

/-! Characterization when coordinates are already known. -/

variable [Abel C]

theorem Mor.cancelRight_iff : f.CancelRight ↔ f.Monic :=
  ⟨fun h => Mor.monic_of_cancel fun _ _ h' => h h', fun h _ _ _ => h.cancel.mp⟩

theorem Mor.cancelLeft_iff : f.CancelLeft ↔ f.Epic :=
  ⟨fun h => Mor.epic_of_cancel fun _ _ h' => h h', fun h _ _ _ => h.cancel.mp⟩

theorem kernelA_iff : KernelA f g ↔ ExactA f g ∧ f.Monic := by
  constructor
  · intro h
    refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, Mor.cancelRight_iff.mp h.cancel⟩
    · obtain ⟨a, ha⟩ := (h.kernel _ g.ker_incl_seq).exists
      obtain ⟨z, rfl⟩ := (g.exact_ker y).mp hy
      exact ⟨a z, by rw [← Mor.seq_apply, ha]⟩
    · rintro ⟨x, rfl⟩
      rw [← Mor.seq_apply, h.zero, Mor.zero_apply]
  · rintro ⟨h, hf⟩
    exact .of_cancel (Mor.cancelRight_iff.mpr hf) h.seq_eq_zero fun _ k hk =>
      ⟨_, h.lift_seq hf k hk⟩

theorem cokernelA_iff : CokernelA f g ↔ ExactA f g ∧ g.Epic := by
  constructor
  · intro h
    refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, Mor.cancelLeft_iff.mp h.cancel⟩
    · obtain ⟨a, ha⟩ := (h.cokernel _ f.exact_range.seq_eq_zero).exists
      exact (f.exact_range y).mp (by rw [← ha, Mor.seq_apply, hy, Mor.map_zero])
    · rintro ⟨x, rfl⟩
      rw [← Mor.seq_apply, h.zero, Mor.zero_apply]
  · rintro ⟨h, hg⟩
    exact .of_cancel (Mor.cancelLeft_iff.mpr hg) h.seq_eq_zero fun _ k hk =>
      ⟨_, h.seq_desc hg k hk⟩

theorem shortA_iff : ShortA f g ↔ ShortExactA f g := by
  rw [shortA_iff_and, kernelA_iff, cokernelA_iff]
  exact ⟨fun ⟨⟨a, b⟩, _, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨⟨b, a⟩, b, c⟩⟩

theorem Ac.isAbelian (D : Ac) [Abel D] : D.IsAbelian :=
  fun _ _ f =>
    ⟨_, _, _, _, _, _, _, f.factor_incl,
      shortA_iff.mpr f.short_factor, shortA_iff.mpr f.range.short⟩

end OAI.NumberTheory.Langlands
