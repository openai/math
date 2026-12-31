module

public import OAI.NumberTheory.Langlands.Price.RCost
public import OAI.NumberTheory.Langlands.RankBand

/-!
# Summability in a band from rank losses

Cones need not lie in the band. Following the P4 presentations argument,
their mass can instead be controlled by the two adjacent rank readings
together with a telescoping degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}} (P : Price C) {p : ℝ} {X Y : C}

/-- The central half-unit band. -/
def InBand (p : ℝ) (X : C) : Prop := P.Icc (p+1/4) (p+1-1/4) X

lemma InBand.mass {P : Price C} (h : P.InBand p X) : P.mass X ≤ 4 * P.r p X := by
  simpa using P.mass_le_r_margin (δ := 1/4) (by norm_num) (by norm_num) h

lemma InBand.low {P : Price C} (h : P.InBand p X) : P.Low (p+1) X :=
  P.low_mono h.2 (by linarith)

private lemma cone_bound (l : P.Ge (p+1/4) X) (u : P.Low (p+1+1-1/4) X) :
    P.mass X ≤ 20 * (P.r p X + P.r (p+1) X) + 4 * turnIm (p+1/2) (P.Z X) := by
  obtain ⟨T, A, t⟩ : ∃ T A, P.IsCut (p+1-1/4) T X A := P.exists_cut _ _
  obtain ⟨B, M, s⟩ : ∃ B M, P.IsCut (p+1+1/4) B T M := P.exists_cut _ _
  have ha : P.InBand p A := ⟨(t.ge_of_ge l).2,t.low⟩
  have hb : P.InBand (p+1) B := ⟨P.high_ge s.high,s.low_A (t.low_A u)⟩
  have hm : P.InBand (p+1/2) M := by
    unfold InBand
    rw [show p+1/2+1/4 = p+1-1/4 by ring, show p+1/2+1-1/4 = p+1+1/4 by ring]
    exact ⟨P.high_ge (s.high_B t.high),s.low⟩
  have k := P.margin_mass_le (δ := 1/4) (p := p+1/2) (by norm_num) (by norm_num) hm
  rw [P.mass_split t,P.mass_split s,P.r_split p t,P.r_split p s,
    P.r_split (p+1) t,P.r_split (p+1) s,P.add t.ext,P.add s.ext,turnIm_add,turnIm_add]
  linarith only [ha.mass,hb.mass,k,
    (abs_le.mp (P.turnIm_le_mass_abs (p+1/2) A)).1,
    (abs_le.mp (P.turnIm_le_mass_abs (p+1/2) B)).1,
    P.r_nonneg p B,P.r_nonneg (p+1) A,P.r_nonneg p M,P.r_nonneg (p+1) M]

def potential (p : ℝ) (X : C) := 20 * P.r p X + 4 * turnIm (p+1/2) (P.Z X)

lemma potential_le (hx : P.InBand p X) : P.potential p X ≤ 36 * P.r p X := by
  unfold potential
  linarith [(abs_le.mp (P.turnIm_le_mass_abs (p+1/2) X)).2,hx.mass]

lemma cost_band (hx : P.InBand p X) (hy : P.InBand p Y) (f : X ⟶ Y) :
    P.cost f ≤ 40 * (P.r p X - P.rk p f) + (P.potential p Y - P.potential p X) := by
  obtain ⟨Z,g,t⟩ := C.cone f
  obtain ⟨_,s⟩ := C.exists_susp X
  have l : P.Ge (p+1/4) Z := P.ge_right t.ext hy.1 hx.1 (by linarith)
  have u : P.Low (p+1+1-1/4) Z :=
    P.low_ext (t.ext.rot s) (P.low_mono hy.2 (by linarith))
      (P.low_mono ((P.low_susp s).mpr hx.2) (by linarith))
  rw [P.cost_eq t]
  refine (P.cone_bound l u).trans ?_
  unfold potential
  rw [← P.rcost_eq _ t, ← P.rcost_eq _ t,
    P.rcost_rk, P.rcost_rk, add_sub_cancel_right,
    P.r_low hy.low, P.r_ge (hx.1.weaken (by linarith)),
    P.add t.ext, turnIm_add]
  linarith only [P.rk_nonneg (p-1) f, P.rk_nonneg (p+1) f]

lemma summit_band {A : ℕ → C} {f : ∀ i, A i ⟶ A (i+1)}
    (ha : ∀ i, P.InBand p (A i)) {r : ℝ} (b : ∀ i, P.r p (A i) ≤ r)
    (sm : Summable (fun i => P.r p (A i) - P.rk p (f i))) : P.DirectSummit A f := by
  refine ⟨⟨p,p+1,fun i => ⟨(ha i).1 (by linarith), (ha i).low⟩⟩, ?_⟩
  let d (i : ℕ) := P.potential p (A i)
  refine summable_of_sum_range_le
    (c := 40 * (∑' i, (P.r p (A i) - P.rk p (f i))) + (36 * r - d 0))
    (fun _ => P.cost_nonneg _) (fun n => ?_)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (40 * (P.r p (A i) - P.rk p (f i)) + (d (i+1) - d i)) :=
      Finset.sum_le_sum fun i _ => P.cost_band (ha i) (ha (i+1)) (f i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (sm.sum_le_tsum _ (fun i _ => sub_nonneg.mpr (P.rk_le_source ..))) (by norm_num))
        (sub_le_sub ((P.potential_le (ha n)).trans
          (mul_le_mul_of_nonneg_left (b n) (by norm_num))) le_rfl)

end OAI.NumberTheory.Langlands.Price
