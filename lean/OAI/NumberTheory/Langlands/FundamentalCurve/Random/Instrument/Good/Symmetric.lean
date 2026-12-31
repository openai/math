module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.FiniteTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The symmetric test inequality

A deterministic bound on the mass, given a degree upper bound
on any interval. It credits read bonuses at ordinary points and
allows losses at a prescribed set of points, shifting the twist.
The interval call estimate is the case without bonuses or losses.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter
open scoped BigOperators

namespace Instrument.Good

variable {T L H : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L] [Infinite T]
  {I : Instrument T L H} (good : I.Good)
variable {h k : H} {x : T} {a : L} {Y Z : T → L}
include good

variable {b : L}

/-- Raise the twist to add points in S; then descend releasing S
(inside b). -/
private theorem descend (S : Finset T) (k : H) :
    ∃ g, I.wt g = I.wt k + S.card ∧
      ∀ Z W : T → L, (∀ x, Z x ≤ b) → Z ≤ W → (∀ x ∈ S, b ≤ W x) →
      I.mass g Z ≤ I.mass k W + ∑ x ∈ S, rk (Z x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨k, by simp, fun Z W _ le _ => by simpa using good.mass_mono k le⟩
  | @insert x S hx ih =>
    obtain ⟨g, gw, ih⟩ := ih
    obtain ⟨g', e⟩ := good.exists_succ g x
    refine ⟨g', by rw [e.wt, gw, Finset.card_insert_of_notMem hx]; omega, ?_⟩
    intro Z W ub le top
    rw [good.increment e, good.release _ ub, Finset.sum_insert hx, add_comm (rk (Z x)),
      ← add_assoc]
    refine add_le_add ?_ (rk_mono (good.read_le _ _ _))
    have ub' : ∀ y, set Z x b y ≤ b := set_le (Z := fun _ => b) ub le_rfl
    apply (ih _ W ub' (set_le le (top x (by simp)))
      (fun y hy => top y (by simp [hy]))).trans_eq
    congr 1
    exact Finset.sum_congr rfl (fun y hy => by
      rw [set_other (show y ≠ x from fun e => hx (e ▸ hy))])

private def image (I : Instrument T L H) (h : H) (Y : T → L) (a : L)
    (x : T) : L :=
  I.read h Y x ⊔ a

variable {d : ℤ} {S : Finset T} {p : ℝ}

private theorem rotation (hy : ∀ x, Y x ∈ Set.Icc a b)
    (hp : (p : EReal) ≤ I.degree a)
    (large : I.wt h < d + S.card)
    (W : T → L) (hw : image I h Y a ≤ W) (top : ∀ x ∈ S, b ≤ W x)
    {G : AddSubgroup T} (t : G) (x : T) :
    I.defect h Y a + p + (I.wt h + 1 - (S.card : ℝ)) * rk a
      + ((d : ℝ) + S.card - I.wt h - 1) * rk (image I h Y a x) ≤
    I.mass (I.center d) (paste G (turn (fun y : G => W y) t)) +
      ∑ y ∈ S, gap (I.read h Y y) a := by
  let Z := image I h Y a
  obtain ⟨k, kw, kt⟩ := good.translate (I.center d) t
  obtain ⟨g, gw, f⟩ := good.descend (b := b) S k
  rw [kw, good.wt_center] at gw
  have zl : Z ≤ Y := fun y => sup_le (good.read_le _ _ _) (hy y).1
  have e : I.mass h Z = I.mass h Y := good.tighten (fun _ => le_sup_left) zl
  have er := good.read_eq zl e
  have grow := good.defect_growth (h := h) (k := g) (gw.symm ▸ large) Z x a
  rw [er, gap_eq] at grow
  change I.defect h Z a + _ * (rk (Z x) - rk a) ≤ _ at grow
  have dz := EReal.coe_le_coe_iff.mp (hp.trans (good.degree_le g a))
  have down := f Z W (fun y => (zl y).trans (hy y).2) hw top
  have rot : I.mass k W ≤ I.mass (I.center d)
      (paste G (turn (fun y : G => W y) t)) := by
    rw [kt]
    apply good.mass_mono
    intro z
    rw [turn_paste, paste]
    split
    · exact le_rfl
    · exact le_top
  simp_rw [gap_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change I.defect h Y a + _ + _ + _ * rk (Z x) ≤ _ +
    ((∑ y ∈ S, rk (Z y)) - _)
  have za : (fun y => Z y ⊓ a) = (fun _ => a) :=
    funext fun _ => inf_eq_right.mpr le_sup_right
  have ya : (fun y => Y y ⊓ a) = (fun _ => a) :=
    funext fun y => inf_eq_right.mpr (hy y).1
  rw [defect, ya]
  rw [defect, e, defect, za, gw] at grow
  rw [balance, gw] at dz
  push_cast at grow dz
  linarith only [down, rot, grow, dz]

omit good [Infinite T] in
private theorem bump_cost (S : Finset T) (G : AddSubgroup T) [Fintype G] (Z W : T → L)
    (eq : ∀ x ∉ S, W x = Z x) {M : ℝ} (nn : 0 ≤ M) :
    (𝔼 x : G, M * (rk (W x) - rk (Z x))) ≤
      S.card * (M * rk (⊤ : L)) / Fintype.card G := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let s := Finset.univ.filter fun x : G => x.val ∈ S
  have sp (x : G) (_ : x ∈ Finset.univ) (h : x ∉ s) :
      M * (rk (W x) - rk (Z x)) = 0 := by
    simp [s] at h
    simp [eq _ h]
  rw [← Finset.sum_subset (Finset.subset_univ s) sp]
  have c : s.card ≤ S.card := by
    rw [← Finset.card_image_of_injective s Subtype.val_injective]
    exact Finset.card_le_card (by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c)
    (mul_nonneg nn (rk_nonneg _)))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)) nn

variable [Fact (IsAddTorsion T)]

/-- Symmetric test bound. For a degree bound with bonus on an interval,
the constrained rank at corresponding twist (one unit slack), modulo
sections through `a`, plus the average read bonus, is bounded in terms
of the interval budget and the losses at the designated points. -/
theorem sym_test {h : H} {n : ℕ} {P : L → ℝ} {r ε : ℝ}
    (bonus : Bonus P) (mono : Monotone P)
    (hp : (p : EReal) ≤ I.degree a)
    (bound : ∀ c ∈ Set.Icc a b,
      I.degree c ≤ ↑(r + p - P c - (I.wt h + 1 - (n : ℝ)) * (rk c - rk a)))
    (he : 0 < ε) :
    ∀ᶠ s : Finset T in atTop, ∀ Y : T → L, (∀ x, Y x ∈ Set.Icc a b) →
      ∀ S : Finset T, S.card = n →
      I.defect h Y a + (𝔼 x : batch s, P (I.read h Y x)) ≤
        r + ε + ∑ x ∈ S, gap (I.read h Y x) a := by
  classical
  let w := I.wt h + 1 - (n : ℝ)
  let C := p + w * rk a
  let R := r + ε / 2 + C
  let Q (x : L) := P x + w * rk x
  have deg (x) (hx : x ∈ Set.Icc a b) : I.degree x < ↑(R - Q x) := by
    apply (bound x hx).trans_lt
    rw [EReal.coe_lt_coe_iff]
    dsimp [R, C, Q, w]
    linarith
  obtain ⟨d, large, test⟩ := ((eventually_gt_atTop (I.wt h)).and
    (good.finite_test (bonus.add (.weight _)) deg)).exists
  let M := (d : ℝ) - w
  have nn : 0 ≤ M := by
    dsimp [M, w]
    exact_mod_cast (show (0 : ℤ) ≤ d - (I.wt h + 1 - (n : ℤ)) by omega)
  let F (x : L) := Q x + -(d : ℝ) * rk x
  have small : ∀ᶠ s : Finset T in atTop,
      n * (M * rk (⊤ : L)) / Fintype.card (batch s) ≤ ε / 2 :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp batch_large)).eventually
      (ge_mem_nhds (half_pos he))
  filter_upwards [test, small] with s ts sm Y hy S card
  subst n
  let Z := image I h Y a
  let W (x) := if x ∈ S then b else Z x
  have zi (x) : Z x ∈ Set.Icc a b :=
    ⟨le_sup_right, sup_le ((good.read_le _ _ _).trans (hy x).2)
      ((hy x).1.trans (hy x).2)⟩
  have hw : Z ≤ W :=
    fun x => by by_cases xx : x ∈ S <;> simp [W, xx, (zi x).2]
  have top (x) (hx : x ∈ S) : b ≤ W x := by simp [W, hx]
  have wi (x) : W x ∈ Set.Icc a b :=
    ⟨(zi x).1.trans (hw x), by by_cases xx : x ∈ S <;> simp [W, xx, (zi x).2]⟩
  let V (x : batch s) := W x
  have err := (bump_cost S (batch s) Z W (fun x hx => by simp [W, hx]) nn).trans sm
  have val := ts V (fun _ => wi _)
  change I.quiz _ _ F V ≤ R at val
  let loss := ∑ x ∈ S, gap (I.read h Y x) a
  let A (t : batch s) := I.mass (I.center d) (paste (batch s) (turn V t))
  have core (t : batch s) :
      I.defect h Y a + C + P (I.read h Y t) ≤
        A t + F (V t) + loss + M * (rk (V t) - rk (Z t)) := by
    have pay := good.rotation (h := h) (S := S) (d := d) hy hp (by omega) W hw top t t
    change _ + _ * rk (Z t) ≤ A t + loss at pay
    have le : P (I.read h Y t) ≤ P (V t) :=
      mono ((show I.read h Y t ≤ Z t from le_sup_left).trans (hw _))
    dsimp [C, F, M, Q, w]
    linarith only [pay, le]
  have e := Finset.expect_le_expect (s := Finset.univ) (fun t _ => core t)
  simp only [Finset.expect_add_distrib, Fintype.expect_const] at e
  change (𝔼 t, A t) + (𝔼 t, F (V t)) ≤ r + ε / 2 + C at val
  change (𝔼 t, M * (rk (V t) - rk (Z t))) ≤ _ at err
  change _ ≤ _ + loss
  linarith only [val, err, e]

end Instrument.Good

theorem Instrument.Good.law {T L H : Type} [AddCommGroup T] [Infinite T]
    [CompleteLattice L] [Ranked L] [CutOK L]
    {I : Instrument T L H} (good : I.Good) (ht : IsAddTorsion T) : I.Law where
  read_bound := good.read_bound
  tighten := good.tighten
  charge := good.charge
  degree_val := good.degree_val
  degree_le := good.degree_le
  degree_tendsto := good.degree_tendsto
  interval h Y {a b} hab ha hY s hs r bound := by
    let := Fact.mk ht
    obtain ⟨p, hp⟩ : ∃ p : ℝ, I.degree a = p :=
      ⟨_, (EReal.coe_toReal (I.degree.ne_top _) ha).symm⟩
    let Z (x) := Y x ⊔ a
    have hz (x) : Z x ∈ Set.Icc a b :=
      ⟨le_sup_right, sup_le (hY x) hab⟩
    have d (c) (hc : c ∈ Set.Icc a b) :
        I.degree c ≤ ↑(r + p - 0 - (I.wt h + 1 - (s.card : ℝ)) * (rk c - rk a)) := by
      apply (bound c hc.1 hc.2).trans_eq
      rw [hp, ← EReal.coe_add]
      congr 1
      ring
    have loss (x) (hx : x ∈ s) : gap (I.read h Z x) a = 0 :=
      gap_eq_zero.mpr ((good.read_le _ _ _).trans (sup_le (hs x hx) le_rfl))
    have le : I.defect h Z a ≤ r := by
      apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨_, test⟩ := (good.sym_test (Bonus.const 0) monotone_const hp.ge d he).exists
      simpa [Finset.sum_eq_zero loss] using test Z hz s rfl
    rw [defect,
      show (fun x => Z x ⊓ a) = (fun _ => a) from funext fun x =>
        inf_eq_right.mpr (hz x).1,
      sub_le_iff_le_add] at le
    exact (good.mass_mono h (show Y ≤ Z from fun _ => le_sup_left)).trans le

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
