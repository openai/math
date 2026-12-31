module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Film
public import OAI.Combinatorics.Langlands.GapSup

/-!
# Paying ticket fees and erasing ghosts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Filter Depths
open scoped Classical Finset Ac Topology

universe u
variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {X : Aerial C} {v : Viewport U} {L : I → Type}

structure Matinee {L : I → Type} (H : ℝ)
    (g : I → ℝ) (s : ∀ i, Finset (L i)) (x : ∀ i, L i → Sb (X.bus v i)) : Prop where
  pos i : 0 < g i
  count : ∃ d, ∀ᶠ i in U.f, #(s i) * (g i / X.unit i) ≤ d
  rated : ∃ c ≥ 0, ∀ᶠ i in U.f, ∀ a ∈ s i, AtRate (v.width i * H) (g i * c) (x i a)

namespace Matinee

open Combinatorics.Langlands

variable {H : ℝ} {g : I → ℝ} {s : ∀ i, Finset (L i)} {x : ∀ i, L i → Sb (X.bus v i)}
    (m : Matinee H g s x)

include m
omit [Serre.Available] in
lemma gross :
    ∃ r, X.Rated v H r (fun i => (s i).sup (x i)) := by
  obtain ⟨d, hd⟩ := m.count
  obtain ⟨c, cp, hc⟩ := m.rated
  refine ⟨d*c, ?_⟩
  filter_upwards [hd, hc] with i di ci

  rw [← mul_div_assoc, div_le_iff₀ (X.unit_pos i)] at di
  refine (AtRate.sum _ _ _ ci).mono le_rfl ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right di cp).trans_eq (by ring)

omit [∀ i, LocalCore (C i)] in
lemma paid {δ : I → ℝ} (err : Tendsto δ U.f (𝓝 0)) (plus : ∀ i, 0 ≤ δ i)
    {u : X.Frames v}
    (ok : ∀ᶠ i in U.f, ∀ a ∈ s i,
      gap (x i a) (u i) ≤ δ i * (v.width i * g i)) :
    (X.sound v).sub (fun i => (s i).sup (x i)) ≤ (X.sound v).sub u := by
  obtain ⟨d, hd⟩ := m.count
  apply ((X.sound v).sub_le_iff ..).mpr
  intro ε he
  have t := err.mul_const d
  rw [zero_mul] at t
  filter_upwards [ok, hd, t.eventually_le_const he] with i h di ei
  rw [← mul_div_assoc, div_le_iff₀ (X.unit_pos i)] at di
  calc
    _ ≤ _ := (gap_sup_left ..).trans (Finset.sum_le_sum h)
    _ = δ i * v.width i * (#(s i) * g i) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left di (mul_nonneg (plus i) (v.width_pos i).le)).trans <| by
      apply le_trans _ (mul_le_mul_of_nonneg_right ei ((X.sound v).scale_pos i).le)
      change _ ≤ _ * (v.width i * X.unit i)
      exact le_of_eq (by ring)

lemma erase (hH : 0 ≤ H) {ok : ∀ i, L i → Prop}
    (few : Tendsto (fun i => #{a ∈ s i | ¬ok i a} * (g i / X.unit i)) U.f (𝓝 0)) :
    (X.sound v).sub (fun i => (s i).sup (x i)) =
      (X.sound v).sub (fun i => (s i).sup fun a => if ok i a then x i a else ⊥) := by
  apply le_antisymm _ ((X.sound v).sub_mono (.of_forall fun i =>
    Finset.sup_mono_fun fun a _ => by split <;> simp))
  apply ((X.sound v).sub_le_iff ..).mpr
  intro ε he
  obtain ⟨c, _, hc⟩ := m.rated
  have t := few.mul_const (c*H)
  rw [zero_mul] at t
  filter_upwards [hc, t.eventually_le_const he] with i hi ei
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (X.unit_pos i)] at ei
  refine (gap_sup ..).trans ?_
  let f := v.width i * H * (g i*c)
  apply le_trans (Finset.sum_le_sum (g := fun a => if ¬ok i a then f else 0) ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change _ ≤ ε * (v.width i * X.unit i)
    unfold f
    rw [mul_left_comm ε]
    apply le_trans _ (mul_le_mul_of_nonneg_left ei (v.width_pos i).le)
    exact le_of_eq (by ring)
  · intro a ha
    by_cases ho : ok i a
    · simp [ho, gap_self]
    · simp only [ite_eq_left ho, ite_eq_right ho]
      have bd := (hi a ha).bound
      rw [max_eq_left (mul_nonneg (v.width_pos i).le hH)] at bd
      rw [gap_eq, sup_bot_eq]
      exact (sub_le_self _ ((len _).sb_nonneg _)).trans bd

end Matinee

omit [∀ i, LocalCore (C i)] in
lemma sub_menu {ι : Type} (s : Finset ι) (x : ι → X.Frames v) {q}
    (e : ∀ t ∈ s, (X.sound v).sub (x t) ≤ q) :
    (X.sound v).sub (s.sup x) ≤ q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Sound.sub_sup]
    exact sup_le (e a (by simp)) (ih fun b hb => e b (Finset.mem_insert_of_mem hb))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
