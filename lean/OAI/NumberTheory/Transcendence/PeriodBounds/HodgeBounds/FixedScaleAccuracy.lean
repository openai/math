module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointTest

/-!
# Macroscopic accuracy at fixed scale

*Arithmetic estimates* H, K:
* Profile uniformized for a finite packet of blocks.
* External marker from single-block estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter _root_.Topology Arena Equiv

variable [Digit]

/-- The common band fits within the total letter budget if the main register does. -/
theorem ArithmeticLayout.width_keys {ι : Type} [Fintype ι] {I : ι → Type} [∀ i, Finite (I i)]
    {K : Region} {X Y C : Type} [Alphabet X] [Alphabet Y] [Alphabet C]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
    (e : Rack I K X Y C) (i : ι) :
    width (Keys (I i) K) ≤ width X := by
  rw [width_congr e.main.toEquiv, width_prod, width_congr e.unpack.toEquiv,
    width_fiber_pi (fun i => Keys (I i) K)]
  apply le_add_of_le_of_nonneg _ (width_nonneg _)
  exact Finset.single_le_sum (fun j _ => width_nonneg (Keys (I j) K)) (Finset.mem_univ i)

variable {α ι : Type} {B : Batch α} {I : ι → Type}
    [Fintype ι] [∀ i, Finite (I i)]

variable [Facts] {k : LogScale B.U} {t : Therm}

variable {T : Type} [TopologicalSpace T] {P : ι → MarkedLines T}

theorem joint_profile (tr : B.Trace k)
    {f : ∀ i, Bank B (P i) (I i)} (hf : ∀ i, ProfileBounds k t (f i))
    {s : Set T} (hs : IsCompact s) (D : ℝ) :
    ∃ u ∈ 𝓝ˢ s,
    ∀ ε > (0 : ℝ),
    ∀ᶠ j in B.U, ∀ (K : Region)
      {X Y C : Type} [Alphabet X] [Alphabet Y] [Alphabet C]
      [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] (e : Rack I K X Y C),
      width X ≤ D * Real.log (k.height j) →
    ∀ x : ∀ i, (P i).Y,
      (∀ i, (P i).base (x i) ∈ u) → (∀ i, (P i).Admits D (k.height j) (x i)) →
    ∀ J : ℝ, 0 ≤ J → J ≤ D → (J = 0 ∨ width C = 0) →
    ∀ (G : Glow (B.arena j)) (σ : Perm X), (∀ a b, σ (a+b) = σ a + σ b) →
    |dist (e.perform G t J σ (fun i => f i j K (x i))) (G.tile X 0) -
      dist (e.bill G t J) (G.tile Y 0)| ≤ ε * √(Real.log (k.height j)) := by
  choose u hu hh using fun i => hf i hs D
  refine ⟨⋂ i, u i, iInter_mem.mpr hu, fun ε he => ?_⟩
  let c := t.width * (2 * |D| + t.width) * Fintype.card ι
  have w := t.width_nonneg
  have cp : 0 ≤ c := by unfold c; positivity
  let d := ε^2 / (c+1)
  have dp : 0 < d := by unfold d; positivity
  filter_upwards [eventually_all.mpr (fun i => hh i d dp)] with j h K X Y C _ _ _ _ _ _ e hw
    x hx ha J hJ hm hc G σ hσ
  apply le_of_sq_le_sq _ (by positivity)
  have p := e.profile G hJ hc hσ
    (fun i => h i K ((e.width_keys i).trans hw) _ (Set.mem_iInter.mp (hx i) i) (ha i))
  have sub (a b : ℝ) (h1 : 0 ≤ a) (h2 : 0 ≤ b) : |a-b|^2 ≤ |a^2-b^2| := by
    rw [sq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg h1 h2)]
    gcongr
    rw [abs_sub_le_iff]
    constructor <;> linarith
  refine (sub _ _ dist_nonneg dist_nonneg).trans (p.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (tr.log_pos j).le, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tr.log_pos j).le
  rw [show ε^2 = (c+1) * d from (mul_div_cancel₀ _ (by positivity)).symm]
  apply mul_le_mul_of_nonneg_right _ dp.le
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  unfold c
  gcongr
  exact hm.trans (le_abs_self _)

abbrev Note (B : Batch α) (I : Type) :=
  ∀ (j : α) (K : Region), B.arena j (Keys I K)

def IsExternalMark {I : Type} [Finite I] (k : LogScale B.U) (t : Therm) (m : Note B I) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in B.U, ∀ K,
    Caps t.l t.u (m j K) ∧
    dist (m j K) (podium _ t (I × Bool) K 0) ≤ ε * √(Real.log (k.height j))

theorem ArithmeticLayout.dist_echo_bill {A : Arena} {G : Glow A} {J : ℝ} (hJ : 0 ≤ J)
    {K : Region} {X Y C : Type} [Alphabet Y]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
    (e : Rack I K X Y C) {m : ∀ i, A (Keys (I i) K)}
    (hc : ∀ i, Caps t.l t.u (m i)) :
    dist (debut G t J (e.echo m)) (e.bill G t J) ≤
      (∑ i, dist (m i) (podium A t (I i × Bool) K 0)) +
      carryCost e.partition (J + t.width) := by
  have h := e.caps_echo t.le hc
  have l : -(J-t.l) ≤ t.l := by linarith
  have q := G.dist_record_shift_bilevel e.partition (h.mono l le_rfl)
    l t.le (l.trans t.le) le_rfl
  rw [show t.l + (J - t.l) = J by ring, show t.u + (J - t.l) = J + t.width by
    unfold Therm.width; ring] at q
  refine q.trans (add_le_add_left ?_ _)
  rw [partition, ← echo_step_chop]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_echo]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => dist_nonneg)

open scoped Alphabet in
theorem playing_distance {m : ∀ i, Note B (I i)}
    (hm : ∀ i, IsExternalMark k t (m i))
    {N : ℕ} (car : ∀ K : Region, (carrySet (K.chop (AllReal I) 0)).ncard ≤ 2 ^ N)
    (D : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in B.U, ∀ (K : Region)
      {X Y C : Type} [Alphabet Y] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
      (e : Rack I K X Y C),
    ∀ J : ℝ, 0 ≤ J → J ≤ D →
    ∀ (G : Glow (B.arena j)),
      dist (debut G t J (e.echo fun i => m i j K)) (e.bill G t J) ≤
        ε * √(Real.log (k.height j)) := by
  let d := ε / (Fintype.card ι + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hh : Tendsto (fun j => d * √(Real.log (k.height j))) B.U atTop :=
    (Real.tendsto_sqrt_atTop.comp k.log.grows).const_mul_atTop hd
  filter_upwards [eventually_all.mpr (fun i => hm i d hd), hh.eventually
      (eventually_ge_atTop (2*(D+t.width)*√(N*Real.log 2)))]
    with j h b K X Y C _ _ _ _ e J hJ hD G
  rw [show ε = (Fintype.card ι + 1 : ℝ) * d from (mul_div_cancel₀ _ (by positivity)).symm,
    mul_assoc, add_mul, one_mul]
  refine (e.dist_echo_bill hJ (fun i => (h i K).1)).trans (add_le_add ?_ ?_)
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => (h i K).2)
  · have hs : carrySet e.partition ⊆ carrySet (K.chop (AllReal I) 0) := by
      rintro _ ⟨⟨x,y⟩, rfl⟩
      refine ⟨(e.flat x, e.flat y), ?_⟩
      dsimp
      rw [← map_add]
      rfl
    refine (carryCost_le ((Set.ncard_le_ncard hs).trans (car K))
      (add_nonneg hJ t.width_nonneg)).trans (le_trans ?_ b)
    gcongr

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
