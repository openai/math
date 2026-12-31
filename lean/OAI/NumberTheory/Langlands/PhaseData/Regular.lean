module

public import OAI.NumberTheory.Langlands.PhaseData.RegularDefs
public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel

/-!
# Regular label selections
-/

public section

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} {P : PhaseData G} {S T : Finset G} {r s : P.Row}
variable {f k j : ℕ} {g : G}

@[simp]
theorem mem_fiber : g ∈ P.fiber S r ↔ g ∈ S ∧ P.row g = r := by
  simp [fiber]

theorem fiber_subset (P : PhaseData G) (S : Finset G) (r : P.Row) : P.fiber S r ⊆ S :=
  fun _ hg => (mem_fiber.mp hg).1

theorem fiber_mono (r : P.Row) (h : S ⊆ T) : P.fiber S r ⊆ P.fiber T r := by
  intro g hg
  obtain ⟨hg, hr⟩ := mem_fiber.mp hg
  exact mem_fiber.mpr ⟨h hg, hr⟩

theorem fiber_row (P : PhaseData G) (hg : g ∈ S) : (P.fiber S (P.row g)).Nonempty :=
  ⟨g, mem_fiber.mpr ⟨hg, rfl⟩⟩

@[simp]
theorem mem_rows : r ∈ P.rows S ↔ (P.fiber S r).Nonempty := by
  simp [rows, Finset.Nonempty]

theorem row_mem_rows (P : PhaseData G) (hg : g ∈ S) : P.row g ∈ P.rows S :=
  mem_rows.mpr (P.fiber_row hg)

theorem sum_fiberwise [Fintype P.Row] {M : Type*} [AddCommMonoid M] (S : Finset G) (f : G → M) :
    ∑ r : P.Row, ∑ g ∈ P.fiber S r, f g = ∑ g ∈ S, f g := by
  classical
  exact Finset.sum_fiberwise S P.row f

theorem sum_card_fiber [Fintype P.Row] (S : Finset G) :
    ∑ r : P.Row, (P.fiber S r).card = S.card := by
  simpa using sum_fiberwise (P := P) S (fun _ => (1 : ℕ))

theorem sum_contact_fiber (hP : P.Valid) (S : Finset G) (g : G) :
    ∑ h ∈ P.fiber S (P.row g), P.contact g h = ∑ h ∈ S, P.contact g h :=
  Finset.sum_subset (P.fiber_subset ..) (fun _ hm h => hP.contact_off <|
    fun heq => h (mem_fiber.mpr ⟨hm, heq.symm⟩))

theorem mem_support : r ∈ P.support S ↔ ∃ g ∈ S, P.Rel r (P.row g) := Iff.rfl

theorem row_mem_support (P : PhaseData G) (hg : g ∈ S) : P.row g ∈ P.support S :=
  ⟨g, hg, .refl _⟩

theorem Rel.support (h : P.Rel r s) (hr : r ∈ P.support S) : s ∈ P.support S :=
  let ⟨g, hg, hr⟩ := hr; ⟨g, hg, h.symm.trans hr⟩

theorem mem_support_iff_fiber :
    r ∈ P.support S ↔ ∃ i : ℤ, (P.fiber S ((P.step ^ i) r)).Nonempty := by
  constructor
  · rintro ⟨g, hg, i, hr⟩
    exact ⟨i, hr.symm ▸ P.fiber_row hg⟩
  · rintro ⟨i, g, hg⟩
    obtain ⟨hg, hr⟩ := mem_fiber.mp hg
    exact ⟨g, hg, i, hr.symm⟩

theorem support_mono (P : PhaseData G) (h : S ⊆ T) : P.support S ⊆ P.support T :=
  fun _ ⟨g, hg, hr⟩ => ⟨g, h hg, hr⟩

theorem Regular.k_pos (h : P.Regular S f k) : 0 < k := by
  obtain ⟨g, hg⟩ := h.nonempty
  rw [← h.count (P.fiber_row hg)]
  exact Finset.card_pos.mpr (P.fiber_row hg)

theorem Regular.step' (h : P.Regular S f k) {i j : ℤ}
    (hr : (P.fiber S ((P.step ^ i) r)).Nonempty) :
    (P.fiber S ((P.step ^ j) r)).Nonempty ↔ ↑f ∣ j - i := by
  have := h.step hr (j - i)
  rwa [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel] at this

theorem Regular.unique_phase (h : P.Regular S f k) (hL : 0 < P.L)
    (hr : r ∈ P.support S) (a s : ℝ) :
    ∃! i : ℤ, s + i * P.L ∈ Set.Ico a (a + f * P.L) ∧
      (P.fiber S ((P.step ^ i) r)).Nonempty := by
  obtain ⟨i, hi⟩ := mem_support_iff_fiber.mp hr
  obtain ⟨m, hm, hu⟩ := existsUnique_add_zsmul_mem_Ico
    (mul_pos (Nat.cast_pos.mpr h.f_pos) hL) (s + i * P.L) a
  have hmul (n : ℤ) :
      s + ((f * n + i : ℤ) : ℝ) * P.L = s + i * P.L + n • (f * P.L : ℝ) := by
    push_cast
    rw [zsmul_eq_mul, add_mul, add_assoc, add_comm (_ * _ * _), mul_comm (f : ℝ) n, mul_assoc]
  refine ⟨f * m + i, ⟨?_, (h.step' hi).mpr (by simp)⟩, ?_⟩
  · rwa [hmul]
  · rintro j ⟨hj, hj'⟩
    obtain ⟨n, hn⟩ := (h.step' hi).mp hj'
    replace hn := sub_eq_iff_eq_add.mp hn
    subst j
    rw [hmul] at hj
    rw [hu n hj]

namespace Thins

theorem self (h : P.Regular S f k) : P.Thins S S k :=
  ⟨fun _ h => h, h.count⟩

theorem nonempty_fiber (h : P.Thins S T j) (hj : 0 < j) :
    (P.fiber T r).Nonempty ↔ (P.fiber S r).Nonempty := by
  refine ⟨(·.mono (fiber_mono r h.subset)), fun hr => Finset.card_pos.mp ?_⟩
  rwa [h.count hr]

theorem support (h : P.Thins S T j) (hj : 0 < j) : P.support T = P.support S := by
  ext r
  simp only [mem_support_iff_fiber, h.nonempty_fiber hj]

theorem regular (h : P.Thins S T j) (hs : P.Regular S f k) (hj : 0 < j) :
    P.Regular T f j where
  nonempty := by
    obtain ⟨_, hg⟩ := hs.nonempty
    exact ((h.nonempty_fiber hj).mpr (P.fiber_row hg)).mono (P.fiber_subset ..)
  f_pos := hs.f_pos
  count hr := h.count ((h.nonempty_fiber hj).mp hr)
  step := by simpa only [h.nonempty_fiber hj] using @hs.step

theorem card (h : P.Thins S T j) (hs : P.Regular S f k) :
    T.card * k = S.card * j := by
  let := Fintype.ofFinite P.Row
  rw [← sum_card_fiber (P := P), ← sum_card_fiber (P := P) S, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases hr : (P.fiber S r).Nonempty
  · rw [h.count hr, hs.count hr, mul_comm]
  have ht : ¬(P.fiber T r).Nonempty := fun he => hr (he.mono (fiber_mono r h.subset))
  simp [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.not_nonempty_iff_eq_empty.mp ht]

end Thins

end OAI.NumberTheory.Langlands.PhaseData
