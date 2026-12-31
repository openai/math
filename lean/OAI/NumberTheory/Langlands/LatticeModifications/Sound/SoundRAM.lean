module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.SnapSplit.Split
public import OAI.NumberTheory.Langlands.UFrame.Saturation
public import OAI.NumberTheory.Langlands.UltraDual

/-!
# Rectangle tests in microscopic windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sound


open Filter
open scoped Ac ENNReal

universe u v

variable [Serre.Available.{max u v}] {I : Type u} {U : UFrame I}
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {X Y Z : ∀ i, C i}
  (A B D : Sound U)
  (r : ∀ i, RAM (Sb (X i))ᵒᵈ (Sb (Y i))ᵒᵈ (Sb (Z i))ᵒᵈ)

def ram : RAM (Sb (A.base X))ᵒᵈ (Sb (B.base Y))ᵒᵈ (Sb (D.base Z))ᵒᵈ :=
  RAM.ultraDual _ _ _ r

abbrev Test (x : Sb (A.base X)) (y : Sb (B.base Y)) (z : Sb (D.base Z)) : Prop :=
  (A.ram B D r).rel x y z

lemma test_sub {x : ∀ i, Sb (X i)} {y : ∀ i, Sb (Y i)} {z : ∀ i, Sb (Z i)}
    (h : ∀ᶠ i in U.f, (r i).rel (x i) (y i) (z i)) :
    A.Test B D r (A.sub x) (B.sub y) (D.sub z) :=
  RAM.ultraDual_rel_ae (A.base X) (B.base Y) (D.base Z) r h

lemma test_lift {x y z} (h : A.Test B D r x y z) :
    ∃ u v w, A.sub u = x ∧ B.sub v = y ∧ D.sub w = z ∧
      ∀ i, (r i).rel (u i) (v i) (w i) :=
  RAM.ultraDual_rel_lift (A.base X) (B.base Y) (D.base Z) r h

variable [U.CI]

omit [Serre.Available.{max u v}] in
lemma epsilon_diag {E : I → Type*} [∀ i, Nonempty (E i)]
    (P : ∀ i, ℝ → E i → Prop) (hm : ∀ i ε δ w, ε ≤ δ → P i ε w → P i δ w)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in U.f, ∃ w, P i ε w) :
    ∃ w : ∀ i, E i, ∀ ε, 0 < ε → ∀ᶠ i in U.f, P i ε (w i) := by
  obtain ⟨w, hw⟩ := U.saturation_nat (P := fun i n => P i (1 / (n+1 : ℝ))) fun n => by
    filter_upwards [h (1 / (n+1 : ℝ)) (by positivity)] with i hi
    obtain ⟨w, hw⟩ := hi
    exact ⟨w, fun k hk => hm i _ _ _ (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hk.le)) hw⟩
  refine ⟨w, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  exact (hw n).mono fun i => hm i _ _ _ hn.le

lemma test_sub_iff (x : ∀ i, Sb (X i)) (y : ∀ i, Sb (Y i)) (z : ∀ i, Sb (Z i)) :
    A.Test B D r (A.sub x) (B.sub y) (D.sub z) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
        ∃ (a : Sb (X i)) (b : Sb (Y i)) (c : Sb (Z i)),
          (r i).rel a b c ∧
          gap a (x i) ≤ ε * A.scale i ∧
          gap b (y i) ≤ ε * B.scale i ∧
          gap (z i) c ≤ ε * D.scale i := by
  constructor
  · intro h ε he
    obtain ⟨a, b, c, ha, hb, hc, hr⟩ := A.test_lift B D r h
    filter_upwards [(A.sub_le_iff ..).mp ha.le ε he, (B.sub_le_iff ..).mp hb.le ε he,
      (D.sub_le_iff ..).mp hc.ge ε he] with i h1 h2 h3
    exact ⟨_, _, _, hr i, h1, h2, h3⟩
  intro h
  let P (i) (ε : ℝ) (w : Sb (X i) × Sb (Y i) × Sb (Z i)) :=
    (r i).rel w.1 w.2.1 w.2.2 ∧
    gap w.1 (x i) ≤ ε * A.scale i ∧ gap w.2.1 (y i) ≤ ε * B.scale i ∧
    gap (z i) w.2.2 ≤ ε * D.scale i
  obtain ⟨w, hw⟩ := epsilon_diag P
    (fun i _ _ _ e ⟨r0, ea, eb, ec⟩ => ⟨r0, ea.trans (mul_le_mul_of_nonneg_right e (A.scale_pos _).le),
      eb.trans (mul_le_mul_of_nonneg_right e (B.scale_pos _).le),
      ec.trans (mul_le_mul_of_nonneg_right e (D.scale_pos _).le)⟩)
    (fun ε he => (h ε he).mono fun _ ⟨a, b, c, he⟩ => ⟨(a, b, c), he⟩)
  have he := A.test_sub B D r
    (x := fun i => (w i).1) (y := fun i => (w i).2.1) (z := fun i => (w i).2.2)
    ((hw 1 zero_lt_one).mono fun _ e => e.1)
  exact (A.ram B D r).mono he
    ((A.sub_le_iff ..).mpr fun ε h => (hw ε h).mono fun _ e => e.2.1)
    ((B.sub_le_iff ..).mpr fun ε h => (hw ε h).mono fun _ e => e.2.2.1)
    ((D.sub_le_iff ..).mpr fun ε h => (hw ε h).mono fun _ e => e.2.2.2)

omit [U.CI] in
lemma often_eGap {x y : ∀ i, Sb (X i)} {ε : ℝ}
    (h : (elen _).eGap (A.sub x) (A.sub y) < ENNReal.ofReal ε) :
    ∀ᶠ i in U.f, gap (x i) (y i) ≤ ε * A.scale i := by
  filter_upwards [(A.tendsto_eGap x y).eventually (gt_mem_nhds h)] with i hi
  have hi' : ENNReal.ofReal (gap (x i) (y i) / A.scale i) < ENNReal.ofReal ε := hi
  exact (div_le_iff₀ (A.scale_pos i)).mp
    (le_of_not_gt fun e => hi'.not_ge (ENNReal.ofReal_le_ofReal e.le))

lemma test_closed {x : Sb (A.base X)} {y : Sb (B.base Y)} {z : Sb (D.base Z)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ a b c, A.Test B D r a b c ∧
      (elen _).eGap a x < ENNReal.ofReal ε ∧
      (elen _).eGap b y < ENNReal.ofReal ε ∧
      (elen _).eGap z c < ENNReal.ofReal ε) :
    A.Test B D r x y z := by
  obtain ⟨x, rfl⟩ := A.sub_surjective x
  obtain ⟨y, rfl⟩ := B.sub_surjective y
  obtain ⟨z, rfl⟩ := D.sub_surjective z
  refine (test_sub_iff ..).mpr fun ε he => ?_
  obtain ⟨_, _, _, r0, hx, hy, hz⟩ := h ε he
  obtain ⟨a, b, c, rfl, rfl, rfl, hr⟩ := test_lift _ _ _ _ r0
  filter_upwards [A.often_eGap hx, B.often_eGap hy, D.often_eGap hz] with i hx hy hz
  exact ⟨_, _, _, hr i, hx, hy, hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sound
