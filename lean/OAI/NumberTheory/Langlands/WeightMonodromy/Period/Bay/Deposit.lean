module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Alert
public import OAI.NumberTheory.Langlands.Fall
import OAI.NumberTheory.Langlands.ConeSumMap

/-!
# Depositing an arithmetic state

Add up individual contributions with a collective prefix bound,
then transport via projection and grading.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

open Langlands

variable {r : Run} {b : Bay r}
variable {X Y : Type*} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]
variable {R : b.Rays X} {S : b.Rays Y}

lemma Funded.transfer {x : X} {y : Y} (h : Funded R x) (hd : dist y 0 ≤ dist x 0)
    (hpos : ∀ θ f, pairing x (R.pos θ f) ≤ pairing y (S.pos θ f))
    (hneg : ∀ θ f, pairing x (R.neg θ f) ≤ pairing y (S.neg θ f)) :
    Funded S y where
  bound := (pow_le_pow_left₀ dist_nonneg hd _).trans h.bound
  bank_neg _ _ ht := (h.bank_neg _ _ ht).trans (hneg ..)
  fresh_neg _ _ ht := (h.fresh_neg _ _ ht).trans (hneg ..)
  fresh _ ht _ hf := (h.fresh _ ht _ hf).trans (hpos ..)
  raw _ _ he _ ht := (h.raw _ _ he _ ht).trans (hpos ..)

lemma Funded.pull [CAT0Cone X] [CAT0Cone Y] [CompleteSpace Y] {ι : Y → X}
    {x : X} (h : Funded R x) (hi : Isometry ι) (h0 : ι 0 = 0)
    (hpos : ∀ θ f, ι (S.pos θ f) = R.pos θ f)
    (hneg : ∀ θ f, ι (S.neg θ f) = R.neg θ f) :
    ∃ y, Funded S y := by
  have hc : IsComplete (Set.range ι) :=
    hi.isUniformInducing.isComplete_range
  have hg : IsGeoCone (Set.range ι) := {
    zero_mem := ⟨0,h0⟩
    add_mem := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨_,hi.coneAdd h0 a b⟩
    dilate_mem := by
      rintro t _ ⟨a,rfl⟩
      exact ⟨_,hi.dilate h0 t a⟩ }
  obtain ⟨y,hy⟩ := (hg.geoConvex.isGeoProj hc ⟨_,hg.zero_mem⟩ x).mem
  have hp := hg.projection hc
  have hd : dist y 0 ≤ dist x 0 := by
    rw [← hi.dist_eq, h0, hy]
    exact hp.radius_le _
  have hl (z : Y) : pairing x (ι z) ≤ pairing y z := by
    rw [← hi.pairing h0, hy]
    have he := geoProj_of_mem (Set.mem_range_self z : ι z ∈ Set.range ι)
    simpa only [he] using hp.pairing_le (congrArg (dist · 0) he) x
  refine ⟨y,h.transfer hd (fun θ f => ?_) (fun θ f => ?_)⟩
  · rw [← hpos]
    exact hl _
  · rw [← hneg]
    exact hl _

lemma Funded.grade [CutRepAPI] {w v : ℕ → PosReal} (d : WidthDiv UFrame.omega w v)
    {R : b.Rays (b.S.win w).Flags} {S : b.Rays (b.S.win v).Flags}
    {x} (h : Funded R x)
    (hpos : ∀ θ f, b.S.Grades d (R.pos θ f) (S.pos θ f))
    (hneg : ∀ θ f, b.S.Grades d (R.neg θ f) (S.neg θ f)) :
    Funded S (b.S.fall d x) :=
  h.transfer ((b.S.contraction_fall d).radius_le x)
    (fun θ f => ((hpos θ f).le_test x).trans (b.S.test_le_pairing_fall ..))
    (fun θ f => ((hneg θ f).le_test x).trans (b.S.test_le_pairing_fall ..))

structure Deposit (R : b.Rays X) (x : r.C.Ax → X) : Prop where
  score (z) : 2 * ∑ k, pairing z (x k) ≤ dist z 0 ^ 2 + r.c.cash
  bank_neg (θ : r.Ship) (T : Set r.C.I) (h : r.c.bank ⊆ T) :
    r.c.cash ≤ ∑ k, pairing (x k) (R.neg θ (b.coords Tᶜ))
  fresh_neg (k) (θ : r.Ship) (T : Set r.C.I) (h : T ⊆ r.c.bankᶜ) :
    0 ≤ pairing (x k) (R.neg θ (b.coords Tᶜ))
  fresh (k) (θ : r.Ship) (h : ∀ i, (θ i).j ≤ r.J i)
      (f : b.Scan) (hf : ∀ i m, r.c.Fresh (r.t i) (f i m)) :
    0 ≤ pairing (x k) (R.pos θ f)
  raw (k) (θ : r.Ship) (l : r.C.Tags) (h : ∀ i, (θ i).j = r.shift i l)
      (tag : (i : ℕ) → b.Mark i → r.C.Tags → r.First i)
      (ht : ∀ i m, ∃ j, tag i m j = 1) :
    0 ≤ pairing (x k) (R.pos θ (b.raw θ l tag ht))

lemma Deposit.funded [CAT0Cone X] [CompleteSpace X] {x} (h : Deposit R x) :
    ∃ y, Funded R y := by
  let y := coneWeightedSum Finset.univ (fun _ => 1) x
  have hy : IsConeWeightedSum Finset.univ (fun _ => 1) x y :=
    isConeWeightedSum_coneWeightedSum (fun _ _ => zero_le_one) _
  have he := hy.eq
  simp only [one_mul, pairing_self] at he
  have hd := h.score y
  simp_rw [pairing_comm y] at hd
  have hp (z) : ∑ k, pairing (x k) z ≤ pairing y z := by
    simpa only [one_mul] using hy.pairing_le z
  have hn (z) (hz : ∀ k, 0 ≤ pairing (x k) z) : 0 ≤ pairing y z :=
    (Finset.sum_nonneg fun k _ => hz k).trans (hp _)
  exact ⟨y,{
    bound := by linarith
    bank_neg := fun θ T ht => (h.bank_neg θ T ht).trans (hp _)
    fresh_neg := fun θ T ht => hn _ (fun k => h.fresh_neg k θ T ht)
    fresh := fun θ ht f hf => hn _ (fun k => h.fresh k θ ht f hf)
    raw := fun θ l he tag ht => hn _ (fun k => h.raw k θ l he tag ht)
  }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
