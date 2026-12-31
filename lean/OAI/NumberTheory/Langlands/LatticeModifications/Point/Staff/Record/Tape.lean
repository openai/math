module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Record.Tariff

/-! # Pressing redeemable notes through the pie meter -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open Garland
namespace Record
variable {s} {t : Deck s} (R : Record t)


set_option backward.isDefEq.respectTransparency.types false in
def Honors (v : PieSeason) (u : ℝ) (x : R.X.Fingers) (T : (dyes s).Plates l) : Prop :=
  R.w.Redeems R.χ R.η x fun j f d =>
    d ≤ u * (R.K * (v.B * v.B)) →
    ∀ i, (M s).Receives t.iter _ (T i) (t.D.A.depth * d)
      (R.song j) (t.D.A.depth • f)

namespace Check
variable {R} (c : Check R)

abbrev read (v : PieSeason) (u : ℝ) :=
  Read (l := l) R.chart t.iter R.K v c.rack (t.D.A.depth * u)

/-- The ink drift can only lower a price for songs scoring earlier
than the taxed target; replies at those indices then offer no positive claim. -/
def levy (α : ℝ) (j) :=
  (α * (c.A * c.tick)) * (R.merit c.i - R.merit j)

set_option backward.isDefEq.respectTransparency.types false in
def offer (α u : ℝ) (x : R.X.Fingers) (j : R.J) :=
  c.dose * (R.w.blend (fun _ => c.cut.m) u x () j + c.levy α j)

lemma levy_same (α) : c.levy α c.i = 0 := by
  simp [levy]

variable {c} {P u α : ℝ} (h : c.Good P)
include h

lemma Good.levy_bump (ha : 0 ≤ α) {j} (lt : c.i < j) :
    3 * (α * c.tick) ≤ c.levy α j := by
  apply le_trans (mul_le_mul_of_nonneg_right (h.tax.order _ _ lt)
    (mul_nonneg ha (zero_le_one.trans h.time)))
  unfold levy
  exact le_of_eq (by ring)


private abbrev receipt (R : Record t) (j : R.J) (u : ℝ) (f : (M s).Atom → ℝ) : (M s).Invoice t.b :=
  ⟨R.song j, fun i => f i / u⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma bill {x j} {f : (M s).Atom → ℝ} (cost : ∀ b, R.w.x x b j = ∑ i, R.χ b i * f i) :
    c.order.bill p R.chart α (receipt R j u f) = c.offer α u x j := by
  unfold Order.bill Marks.Command.fare offer
  rw [c.use, show c.order.portion = 1 from rfl, Chart.partialScore_one]
  congr 2
  rw [← h.blend.blend, map_sum, Bean.blend]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cost, Finset.sum_div, map_smul, tally_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma small (hr : R.Ready) (hu : 0 < u) (ha : 0 < α) {j} {f : (M s).Atom → ℝ} (nn : ∀ i, 0 ≤ f i)
    (cost : ∑ i, R.χ none i * f i ≤ R.w.K * ((α * c.tick) * u)) :
    (receipt R j u f).Small R.K (α * c.order.tax) := by
  intro i
  rw [show (receipt R j u f).price i = f i / u from rfl, ← mul_div_assoc]
  have hk := zero_le_one.trans hr.bound
  rw [div_le_iff₀ hu, ← mul_le_mul_iff_right₀ (hr.goal.positive none i)]
  calc
    _ = R.K * (R.χ none i * f i) := by ring
    _ ≤ R.K * (R.w.K * ((α * c.tick) * u)) := by
      apply mul_le_mul_of_nonneg_left _ hk
      exact (Finset.single_le_sum (f := fun i => R.χ none i * f i)

        (fun i _ => mul_nonneg (hr.goal.positive _ _).le (nn i))
        (Finset.mem_univ i)).trans cost
    _ ≤ (c.A * R.χ none i) * ((α * c.tick) * u) := by
      rw [← mul_assoc]
      have : 0 < c.tick := zero_lt_one.trans_le h.time
      exact mul_le_mul_of_nonneg_right (h.tax.fee i) (by positivity)
    _ = _ := by rw [show c.order.tax = c.A * c.tick from rfl]; ring

lemma Good.pay (hr : R.Ready)
    {v} (e : c.Enough v) (hu : 0 < u)
    (ha : α ∈ Set.Icc 1 v.B)
    {x T} (hx : R.Honors v u x T)
    (n : R.w.Node)
    (near : P * (α * c.tick) * u ≤ R.w.reach x n)
    (fee : ∀ b, R.w.x x b (R.w.F.idx n) ≤ R.w.K * ((α * c.tick) * u))
    (b : Bool) (focal : b → α = 1 ∧ R.w.F.idx n = c.i) :
    c.read v u T b (c.offer α u x (R.w.F.idx n)) := by
  have atp := zero_lt_one.trans_le ha.1
  have ht := zero_lt_one.trans_le h.time
  have hb := zero_lt_one.trans_le hr.bound
  have hw := zero_lt_one.trans_le hr.law.big
  have hp := hw.trans_le h.tax.large
  let d := u * (R.K * (α * (c.A * c.tick)))
  have d_eq : d = (R.K * c.A) * ((α * c.tick) * u) := by unfold d; ring
  obtain ⟨f,nn,cost,r⟩ := hx n d (by unfold d; positivity) (by
      rw [d_eq, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h.tax.wait (by positivity)).trans
        ((mul_assoc P (α * c.tick) u).symm.le.trans near)) (by


      intro j
      rw [d_eq]
      apply (fee j).trans
      exact mul_le_mul_of_nonneg_right
        (h.tax.large.trans (le_mul_of_one_le_left hp.le hr.bound)) (by positivity))
  have hd : d ≤ u * (R.K * (v.B * v.B)) := by
    have : 0 < v.B := zero_lt_one.trans_le e.rich
    unfold d
    gcongr
    · exact ha.2
    · exact e.tax
  let i := receipt R (R.w.F.idx n) u f
  refine ⟨α,ha, fun _ => i, ?_, fun _ => small h hr hu atp nn
    ((cost none).symm.le.trans (fee none)), ?_, ?_⟩
  · intro hb'
    obtain ⟨a,e'⟩ := focal hb'
    exact ⟨a,fun _ => congrArg R.song e'⟩
  · intro _ j
    have costi : i.cost (t.D.A.depth * u) = t.D.A.depth • f := by
      funext m
      change t.D.A.depth * u * (f m / u) = t.D.A.depth * f m
      field_simp
    rw [costi, mul_assoc]
    exact r hd j
  · rw [Fintype.sum_unique]
    exact (bill h cost).symm

end Check
end Record
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
