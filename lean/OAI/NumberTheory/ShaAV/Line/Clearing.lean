module
public import OAI.NumberTheory.ShaAV.Line.Basic
public import OAI.NumberTheory.ShaAV.PV.Basepoint
public import OAI.NumberTheory.ShaAV.PV.Compact

/-!
# Extending sections and generating by high twists

To extend a section on the nonvanishing locus of a form, multiply by a high power and
extend by zero. Regularity is tested in local frames, using homogeneous Nullstellensatz
applied to scalar denominators. This gives generation by global sections after high twist.
-/

public section

open Filter
open scoped Topology

namespace SAV.PV

section
variable {X : Type*} [TopologicalSpace X]

lemma uniform_tail {s : Set X} (hs : IsCompact s) (P : ℕ → X → Prop)
    (h : ∀ x ∈ s, ∃ n, ∀ᶠ y in 𝓝 x, y ∈ s → ∀ m ≥ n, P m y) :
    ∀ᶠ m in atTop, ∀ x ∈ s, P m x := by
  refine hs.induction_on (p := fun t => ∀ᶠ m in atTop, ∀ x ∈ t, P m x) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ ht h => h.mono fun _ hm x hx => hm x (ht hx)
  · exact fun _ _ h₁ h₂ => (h₁.and h₂).mono fun _ hm x hx => hx.elim (hm.1 x) (hm.2 x)
  · intro x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin,
      (eventually_ge_atTop n).mono fun m hm _ hy => hy.1 hy.2 m hm⟩

lemma uniform_tail_univ [CompactSpace X] (P : ℕ → X → Prop)
    (h : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, ∀ m ≥ n, P m y) :
    ∀ᶠ m in atTop, ∀ x, P m x := by
  simpa using uniform_tail isCompact_univ P (by simpa)

end

variable {X : PV} {d : ℕ} {t : X → ℂ}

/-- Denominator clearing for scalars. -/
lemma clear_scalar (hd : 0 < d) (ht : t ∈ X.forms d) {f : X → ℂ}
    (hf : ∀ x, t x ≠ 0 → X.RegAt x f) :
    ∀ᶠ n : ℕ in atTop, t ^ n * f ∈ X.forms (d * n) := by
  let R (m : ℕ) := (X.forms m).comap (LinearMap.mulRight ℂ f)
  refine X.eventually_pow_mem R ?_ hd ht ?_
  · refine fun a b => Submodule.mul_le.mpr fun p hp q hq => ?_
    change p * q * f ∈ X.forms (a + b)
    rw [mul_right_comm]
    exact X.mul_mem hp hq
  · intro x hx
    obtain ⟨m, p, hp, hpx, hpf⟩ := hf x hx
    exact ⟨m, p, hpf, hp, hpx⟩

namespace Line

/-- A pointwise basis nonzero everywhere and regular around a prescribed point. -/
lemma exists_nz_frame (L : X.Line) (x : X) : ∃ g, L.RegAt x g ∧ ∀ y, g y ≠ 0 := by
  classical
  obtain ⟨g, hg, hx⟩ := L.exists_frame x
  refine ⟨fun y => if g y = 0 then 1 else g y,
    hg.congr ((hg.nz hx).mono fun y hy => (if_neg hy).symm), ?_⟩
  intro y
  by_cases h : g y = 0 <;> simp [h]

attribute [local instance] PV.top PV.noetherian

/-- Extend a section from a basic open, after twisting by a high power. -/
lemma clear {L : X.Line} (hd : 0 < d) (ht : t ∈ X.forms d) {f : X → ℂ}
    (hf : ∀ x, t x ≠ 0 → L.RegAt x f) :
    ∀ᶠ n : ℕ in atTop, t ^ n * f ∈ (X.hyper ^ (d * n) * L).Γ := by
  apply uniform_tail_univ (fun n x => (X.hyper ^ (d * n) * L).RegAt x (t ^ n * f))
  intro x
  obtain ⟨g, hg, hgn⟩ := L.exists_nz_frame x
  obtain ⟨e, u, hu, hux, hreg⟩ := X.mem_nhds.mp hg.eventually
  have hscalar (y) (hy : (t * u) y ≠ 0) : X.RegAt y (f / g) := by
    obtain ⟨hty, huy⟩ := mul_ne_zero_iff.mp hy
    have hgy : L.RegAt y g := hreg huy
    exact (hgy.test (hgn y)).mp (hf y hty)
  have h := clear_scalar (Nat.add_pos_left hd _) (X.mul_mem ht hu) hscalar
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, ?_⟩
  filter_upwards [hg.eventually, X.eventually_ne_zero hu hux] with y hgy huy
  intro n hn
  rw [← (X.forms_le_Γ _ (X.pow_mem hu n) y).mul_iff (pow_ne_zero n huy),
    mul_right_comm _ L _, ← pow_add, ← Nat.add_mul]
  have hid : t ^ n * f * u ^ n = ((t * u) ^ n * (f / g)) * g := by
    rw [mul_right_comm _ f _, ← mul_pow, mul_assoc _ (f / g),
      show f / g * g = f from funext fun z => div_mul_cancel₀ _ (hgn z)]
  rw [hid]
  exact (X.forms_le_Γ _ (hN n hn) y).mul hgy

/-- Global generation after a high twist. -/
lemma eventually_generated (L : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ∃ f ∈ (X.hyper ^ n * L).Γ, f x ≠ 0 := by
  apply uniform_tail_univ
  intro x
  obtain ⟨f, hf, hfx⟩ := L.exists_frame x
  obtain ⟨d, t, hd, ht, htx, hreg⟩ := X.basis_nhds hf.eventually
  have htreg : ∀ y, t y ≠ 0 → L.RegAt y f := fun _ hy => hreg hy
  obtain ⟨n, hn⟩ := (clear hd ht htreg).exists
  refine ⟨d*n, ?_⟩
  filter_upwards [(hn x).nz (mul_ne_zero (pow_ne_zero _ htx) hfx)] with y hy
  intro m hm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact ⟨_, mul_mem (pow_mem (X.var_mem_Γ _) a) hn,
    mul_ne_zero (pow_ne_zero a (X.var_lead_ne y)) hy⟩

lemma eventually_finite_generators (L : X.Line) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Finite ι) (t : ι → X → ℂ),
      (∀ i, t i ∈ (X.hyper ^ n * L).Γ) ∧ ∀ x, ∃ i, t i x ≠ 0 := by
  filter_upwards [L.eventually_generated] with n hn
  choose t ht h using hn
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => Function.support (t x))
      (fun x _ => (ht x x).nz (h x))
  refine ⟨s, inferInstance, fun i => t i, fun i => ht i, ?_⟩
  intro x
  obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hix⟩

end Line
end SAV.PV
