module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDifferences
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Vojta.Noetherian

/-!
# A variant of the Morse inequality argument

A bundle numerically equal to a very ample is Q-effective. Instead of proving
numerical invariance of ampleness we track the leading term `μ` of the Hilbert
function and the first variation in a numerically proportional direction `L`.
These are obtained from suitable hypersurface sections, reducing calculation
to degree on curves; and they also give useful upper bounds on dimensions
by iterative slicing.

See `qEff_of_numerical` below for the final deduction.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- First variation in a numerically proportional direction. -/
def Variation (π : X ⟶ Sp k) (A : X.Line) (d : ℕ) (μ : ℤ) : Prop :=
  ∀ (L : X.Line) (n : ℤ), numClass L = n • numClass A →
    Leading d (fun t => hd π (A ^ t) - hd π (A ^ t / L)) (n * μ)

structure Estimate (π : X ⟶ Sp k) (A : X.Line) (d : ℕ) (μ : ℤ) : Prop where
  pos : 0 < μ
  leading : Leading d (fun t => hd π (A ^ t)) μ
  variation {d'} : d = d'+1 → Variation π A d' μ
  bound (L : X.Line) (n : ℤ) (h : numClass L = n • numClass A) :
    hd π L ≤ μ * box d n

variable {π : X ⟶ Sp k} [IsProjective π] {A B : X.Line} {d : ℕ} {μ ν : ℤ}

lemma Estimate.split {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ)
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ)
    (hz : Estimate (i ≫ π) (i.lineMap A) d ν) :
    Estimate π A d (μ+ν) where
  pos := add_pos hy.pos hz.pos
  leading := (hy.leading.add hz.leading).congr (Eventually.of_forall fun t => by
    rw [hd_split π j i hc, map_zpow, map_zpow])
  variation := by
    intro d' e L n h
    rw [mul_add]
    refine ((hy.variation e _ _ (numClass_restrict j h)).add
      (hz.variation e _ _ (numClass_restrict i h))).congr (Eventually.of_forall fun t => ?_)
    rw [hd_split π j i hc, hd_split π j i hc]
    simp only [map_div, map_zpow]
    omega
  bound L n h := by
    rw [hd_split π j i hc, add_mul]
    exact add_le_add (hy.bound _ _ (numClass_restrict j h))
      (hz.bound _ _ (numClass_restrict i h))

variable {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw} (ha : A.IsVeryAmple π)

lemma Cut.diff (hc : Cut j B s) (ha : A.IsVeryAmple π) :
    ∀ᶠ t : ℤ in atTop, hd π (A ^ t) - hd π (A ^ t / B) =
      hd (j ≫ π) ((j.lineMap A) ^ t) := by
  simpa only [mul_one, map_zpow] using hc.eventually ha 1

lemma Cut.leading (hc : Cut j A s) (ha : A.IsVeryAmple π)
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Leading (d+1) (fun t => hd π (A ^ t)) μ := by
  refine Leading.succ.mpr (hy.leading.congr ?_)
  filter_upwards [hc.diff ha] with t ht
  rw [zpow_sub, zpow_one, ← div_eq_mul_inv, ht]

variable [IsAlgClosed k] [IsIntegral X]

lemma Estimate.zero (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 0)
    (A : X.Line) :
    Estimate π A 0 (hd π 1) := by
  obtain ⟨_, _⟩ := discrete_of_dim π hdim
  have h (L : X.Line) : hd π L = hd π 1 := by rw [hd_discrete, hd_discrete]
  refine ⟨(eff_iff_hd π).mp eff_one, Eventually.of_forall fun t => h _, by simp, ?_⟩
  intro L n _
  rw [box_zero, mul_one, h L]

include ha

lemma Cut.variation (hc : Cut j A s)
    (hdim : topologicalKrullDim X = ↑(d+1))
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Variation π A d μ := by
  intro L n h
  cases d with
  | zero =>
    have hd' : topologicalKrullDim X = 1 := by simpa using hdim
    have hdeg (M : X.Line) : ∀ᶠ t : ℤ in atTop,
        hd π (A ^ t) - hd π (A ^ t / M) = degree M := by
      filter_upwards [eventually_degree π hd' ha M⁻¹ M] with t ht
      rwa [← div_eq_mul_inv, div_mul_cancel] at ht
    have em : degree A = μ := by
      have hly := hy.leading
      rw [Leading] at hly
      obtain ⟨_, h₁, h₂, h₃⟩ := ((hdeg A).and ((hc.diff ha).and hly)).exists
      exact h₁.symm.trans (h₂.trans h₃)
    rw [← em, ← degree_eq_mul hd' h]
    exact hdeg L
  | succ d =>
    refine Leading.succ.mpr
      ((hy.variation rfl _ _ (numClass_restrict j h)).congr ?_)
    filter_upwards [hc.diff ha, hc.eventually ha L⁻¹] with t h₁ h₂
    rw [← div_eq_mul_inv, map_div, map_zpow, div_right_comm] at h₂
    rw [zpow_sub, zpow_one, ← div_eq_mul_inv]
    omega

lemma Cut.estimate (hc : Cut j A s)
    (hdim : topologicalKrullDim X = ↑(d+1))
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Estimate π A (d+1) μ := by
  have hv := hc.variation ha hdim hy
  refine ⟨hy.pos, hc.leading ha hy,
    fun e => (Nat.succ.inj e) ▸ hv, ?_⟩
  have negcase (L : X.Line) (n : ℤ) (h : numClass L = n • numClass A)
      (hn : n < 0) : hd π L ≤ μ * box (d+1) n := by
    rw [box_neg _ hn, mul_zero]
    by_contra! hh
    have he := (eff_iff_hd π).mpr hh
    refine (mul_neg_of_neg_of_pos hn hy.pos).not_ge
      ((hv _ _ h).nonneg (Eventually.of_forall fun t => sub_nonneg.mpr ?_))
    simpa only [div_mul_cancel] using hd_le_mul π he (A ^ t / L)
  intro L n h
  rcases lt_or_ge n (-1) with hn|hn
  · exact negcase L n h (by omega)
  induction n, hn using Int.leInduction generalizing L with
  | base => exact negcase _ _ h (by omega)
  | succ n hn ih =>
    have h₁ := ih (L / A) (by
      rw [numClass_div π, h, add_smul, one_smul, add_sub_cancel_right])
    have h₂ := (hc.restriction π L).2.1.trans (hy.bound _ _ (numClass_restrict j h))
    rw [box_step d (by omega), add_sub_cancel_right, mul_add]
    omega

omit ha
variable (k)

def HasEstimate (d : ℕ) (T : Scheme.{0}) : Prop :=
  ∀ (π : T ⟶ Sp k) [IsProjective π] [Smooth π], Pure π d →
    ∀ A : T.Line, A.IsVeryAmple π → ∃ μ, Estimate π A d μ

def AllEstimate (d : ℕ) : Prop :=
  ∀ (T : Scheme.{0}) [Nonempty T], HasEstimate k d T

omit [IsAlgClosed k] in
lemma allEstimate_of_connected (d : ℕ)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], HasEstimate k d T) :
    AllEstimate k d := by
  intro T _ π _ _
  have := IsProjective.isProper π
  have := isNoetherian_of_finiteType π
  refine clopen_induction (X := T) (HasEstimate k d) base ?_ π
  intro U Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp A ha
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨_, hy'⟩ := hy _ (hp.pull j) _ (ha.pull_immersion j)
  obtain ⟨_, hz'⟩ := hz _ (hp.pull i) _ (ha.pull_immersion i)
  exact ⟨_, Estimate.split j i hc hy' hz'⟩

lemma allEstimate (d : ℕ) : AllEstimate k d := by
  induction d with
  | zero =>
    refine allEstimate_of_connected k 0 ?_
    intro T _ π _ _ hp A _
    have := π.isIntegral_of_smooth
    exact ⟨_, Estimate.zero π (by rw [hp.dim]; simp) A⟩
  | succ d ih =>
    refine allEstimate_of_connected k _ ?_
    intro T _ π _ _ hp A ha
    have := π.isIntegral_of_smooth
    obtain ⟨_, _, j, _, _, _, hy, _, hc⟩ := hyperplane ha hp
    obtain ⟨_, hy'⟩ := ih _ _ hy _ (ha.pull_immersion j)
    exact ⟨_, hc.estimate ha hp.dim hy'⟩

variable {k}
include ha

/-- One-step cost of imposing a hypersurface numerically equal to `mA`. -/
lemma Estimate.loss [Smooth π] (hx : Estimate π A (d+1) μ)
    (hp : Pure π (d+1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (h : numClass B = m • numClass A)
    (L : X.Line) (n : ℤ) (hl : numClass L = n • numClass A) :
    hd π L - hd π (L / B) ≤ m * μ * box d n := by
  obtain ⟨_, _, i, _, _, _, hy, _, hc⟩ := hyperplane hb hp
  obtain ⟨v, hv⟩ := allEstimate k d _ _ hy _ (ha.pull_immersion i)
  have e : m * μ = v :=
    ((hx.variation rfl _ _ h).congr (hc.diff ha)).unique hv.leading
  rw [e]
  exact (hc.restriction π L).2.1.trans (hv.bound _ _ (numClass_restrict i hl))

/-- Morse argument: removing `k` copies of `B` from `(m+1)k A` costs too little
to kill every section. -/
lemma Estimate.morse [Smooth π] (hx : Estimate π A (d+1) μ)
    (hp : Pure π (d+1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (hm : 0 ≤ m) (h : numClass B = m • numClass A) :
    QEff (A ^ (m+1) / B) := by
  let g (a b : ℤ) := hd π (A ^ ((m+1)*a) / B ^ b)
  have hpos : ∀ᶠ a in atTop, 0 < g a a := by
    refine survives_loss g hm hx.pos hx.leading (fun _ => by simp [g]) ?_
    intro a b
    unfold g
    rw [zpow_add_one, ← div_div]
    refine hx.loss ha hp hb m h _ _ ?_
    rw [numClass_div π, numClass_zpow π, numClass_zpow π, h,
      ← mul_smul, mul_comm b, sub_smul]
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop 0).and hpos).exists
  refine ⟨a.toNat, by omega, (eff_iff_hd π).mpr ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg ha.le, div_zpow, ← zpow_mul]
  exact ha'

/-- A bundle numerically equal to a very ample is Q-effective. -/
public theorem qEff_of_numerical [Smooth π] (L : X.Line) (h : numClass L = numClass A) :
    QEff L := by
  obtain ⟨d, hp⟩ := exists_pure π
  cases d with
  | zero =>
    obtain ⟨_, _⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    have eq : hd π L = hd π 1 := by rw [hd_discrete, hd_discrete]
    exact Eff.qEff ((eff_iff_hd π).mpr (eq.symm ▸ (eff_iff_hd π).mp eff_one))
  | succ d =>
    have := IsProjective.isProper π
    obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 1).and
      ((ample_of_very ha).eventually_isVeryAmple_mul L⁻¹ π)).exists
    let m : ℤ := (n : ℤ) - 1
    have hm : 0 ≤ m := by dsimp [m]; omega
    rw [← div_eq_mul_inv, ← zpow_natCast, show (n : ℤ) = m+1 by dsimp [m]; omega] at hb
    obtain ⟨_, hx⟩ := allEstimate k _ _ _ hp _ ha
    have hq := hx.morse ha hp hb m hm (by
      rw [numClass_div π, numClass_zpow π, h, add_smul, one_smul, add_sub_cancel_right])
    rwa [div_div_cancel] at hq

end OAI.NumberTheory.Vojta.Geometry.Numerical
