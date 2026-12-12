module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.FormulaTests
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ProductBudget
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Reduction
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TagCalculus
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.MetricVelocity

/-!
# Exact volumes from pivoted tests

Fixed-stage reduction, for *Arithmetic estimates* §§H9,13 and *p-adic Schanuel* §8.

Tag the presentation by the flags of the test. Apply the pivot
reduction to its rows. Then the presentation generator cost
(stacked or equations) is exactly the cost from the test,
with the determinant correction from that reduction.

Also static block estimates, deck rule, evaluation and format.

Credits as in `ScalarPivot`, `TensorArrays`, etc.
Economy update: use even the more general flag calculation
from JuryTranscript here. Moves two lemmas from that file;
of course credit also as there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation PeriodBounds TensorArrays Tensor Matrix

namespace ScalarPivot

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  (k : ScalarPivot) (L : Layout ℝ X)
  {Q : Type}

lemma stamp_stitch
    (M : Matrix (Q × X) (Σ _ : k.C, X) ℂ)
    (load : k.C → Matrix X X ℂ) (B : Q → k.C → Matrix X X ℂ)
    (h : ∀ q c, M.submatrix (Prod.mk q) (Sigma.mk c) * load c = B q c) :
    M * (show Matrix (Σ _ : k.C, X) (bands (modem L) (modem L).sites k.C).port ℂ from
      Stamp.mat (k.dabs L) load) = stitch (modem L) (modem L).sites B := by
  ext ⟨q, x⟩ ⟨p, y⟩
  rw [Matrix.mul_apply]
  by_cases main : ∃ c, p = fun _ => c
  · obtain ⟨c, rfl⟩ := main
    rw [stitch_sync _ _ _ ⟨_, (modem L).zero_mem_sites⟩, Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
    · let s := k.dabs L
      change ∑ z, M _ ⟨c, z⟩ * Stamp.mat s load ⟨c, z⟩ (s.ink c y) = _
      simp_rw [Stamp.mat_ink]
      exact Matrix.ext_iff.mpr (h q c) x y
    · intro d _ ne
      apply Finset.sum_eq_zero
      intro z _
      apply mul_eq_zero_of_right
      apply Stamp.mat_zero
      exact fun ⟨_, e⟩ => ne ((k.dabs L).sector (j := c) (v := y) e)
  · push Not at main
    rw [stitch_off _ _ _ _ _ main]
    apply Finset.sum_eq_zero
    rintro ⟨c, z⟩ _
    apply mul_eq_zero_of_right
    apply Stamp.mat_zero
    exact fun ⟨_, e⟩ => main c (congrArg Prod.fst e.symm)

end ScalarPivot

lemma Test.east {J K : Type} [Field K] {M : PortLayout} {Y : Finset ℝ}
    {Q C : Type} [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
    (T : Test M Y Q C J K) {o : Wheel} (p : Port J K o.fire) (ρ : ℝ → ℂ)
    (east : o.side = .east) (nz : ∀ c, T.wave ρ o.t c ≠ 0) :
    o.vol (T.gen p _ nz) = T.reading ρ p o.price := by
  rcases o with ⟨fire, t, price, side⟩
  change side = .east at east
  subst side
  cases fire
  · rfl
  · exact (T.vol_frost p _ price nz).symm

namespace ScalarPivot

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] {k : ScalarPivot}
  (L : Layout ℝ X) {post col : k.C → Matrix X X ℂ}

abbrev quire (k : ScalarPivot) (L : Layout ℝ X) : Gen (Σ _ : k.C, X) :=
  (k.dabs L).stack (k.paper L).g

omit [Nonempty X] in
lemma FullRank.rows (h : k.FullRank post col) (u) : Surj (k.rows post col u) := by
  cases u
  · let e : k.Row false × X → k.Row true × X := fun z => (some z.1, z.2)
    exact Surj.rows h (f := e) (fun _ _ hc =>
      Prod.ext (Option.some.inj (congrArg Prod.fst hc))
        (congrArg (fun z : k.Row true × X => z.2) hc))
  · exact h

@[implicit_reducible]
def FullRank.logbook (L : Layout ℝ X) (h : k.FullRank post col) (u) : Gen (k.Row u × X) :=
  (k.quire L).push _ (h.rows u)

lemma FullRank.total_stacked (h : k.FullRank post col) (o : Wheel) :
    o.total (h.pack L).gen = o.total (h.logbook L true) :=
  o.total_reindex (h.logbook L true) k.shuffle

lemma FullRank.total_equations (h : k.FullRank post col) (o : Wheel) :
    o.total (h.pack L).cond = o.total (h.logbook L false) :=
  rfl

omit [Nonempty X] in
lemma surj_reach (k : ScalarPivot) (g : k.C → GL X ℂ) (u) : Surj (k.reach g u) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, det_reach, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => inv_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp (g _).isUnit).ne_zero)

variable {J K : Type} [Fintype J] [Field K] {f : ValuationType} {g : k.C → GL X ℂ} {u : Bool}

lemma push_reach (w : k.C → ℂ)
    (h : k.FullRank post (loads w g)) (p : Port J K f)
    (T : Test (modem L) (modem L).sites (k.Row u) k.C J K)
    (he : ∀ i c, p.evalM (T.block i c) = k.block post g u i c)
    (hw : ∀ c, w c ≠ 0) :
    (h.logbook L u).push _ (surj_reach k g u) = T.gen p w hw := by
  apply Clay.gen_eq
  change k.reach g u * (k.rows post (loads w g) u * (k.quire L).mat) = T.run p w
  rw [← Matrix.mul_assoc, Test.run]
  refine stamp_stitch k L _ (fun _ => 1) _ ?_
  intro q c
  rw [Matrix.mul_one, he]
  ext x y
  exact (k.change_holds post g u).apply w (q,x) ⟨c,y⟩

lemma FullRank.total (o : Wheel) (east : o.side = .east) {ρ : ℝ → ℂ}
    (rounds : Rounds o.fire ρ) (p : Port J K o.fire)
    (T : Test (modem L) (modem L).sites (k.Row u) k.C J K)
    (h : k.FullRank post (loads (T.wave ρ o.t) g))
    (he : ∀ i c, p.evalM (T.block i c) = k.block post g u i c) :
    o.total (h.logbook L u) / Fintype.card X =
      Fintype.card (k.Row u) * T.reading ρ p o.price -
        o.t * Real.log (o.v (k.reach g u).det) / Fintype.card X := by
  have hw : ∀ c, T.wave ρ o.t c ≠ 0 := fun _ => rounds.ne _
  have a := o.total_push (h.logbook L u) _ (surj_reach k g u)
  rw [push_reach L _ h p T he hw, Wheel.total, Fintype.card_prod] at a
  rw [eq_sub_of_add_eq a.symm, Nat.cast_mul]
  have vol : o.vol (T.gen p _ hw) = T.reading ρ p o.price := T.east p ρ east hw
  rw [vol, mul_right_comm, sub_div, mul_div_cancel_right₀ _ (by positivity)]

/-- Compare two presentations with the same equations,
anchors and loads (change the posts).
Only need to compare stacked tests, and the determinant
corrections cancel exactly. -/
lemma tally_diff
    {I : Type} [Fintype I] {post' : k.C → Matrix X X ℂ}
    (o : Wheel) (east : o.side = .east) {ρ : ℝ → ℂ}
    (rounds : Rounds o.fire ρ)
    (p : Port J K o.fire) (p' : Port I K o.fire)
    (T : Test (modem L) (modem L).sites (k.Row true) k.C J K)
    (T' : Test (modem L) (modem L).sites (k.Row true) k.C I K)
    (hw : T'.wave ρ o.t = T.wave ρ o.t)
    (h : k.FullRank post (loads (T.wave ρ o.t) g))
    (h' : k.FullRank post' (loads (T.wave ρ o.t) g))
    (he : ∀ i c, p.evalM (T.block i c) = k.block post g true i c)
    (he' : ∀ i c, p'.evalM (T'.block i c) = k.block post' g true i c) :
    o.tally (h.pack L) / Fintype.card X - o.tally (h'.pack L) / Fintype.card X =
      Fintype.card (k.Row true) * (T.reading ρ p o.price - T'.reading ρ p' o.price) := by
  rw [Wheel.tally, Wheel.tally, sub_div, sub_div]
  have ec : h.logbook L false = h'.logbook L false := rfl
  rw [h.total_equations, h'.total_equations, ec, sub_sub_sub_cancel_right,
      h.total_stacked, h'.total_stacked]
  have ht := FullRank.total L o east rounds p' T' (post := post') (g := g)
  rw [hw] at ht
  rw [h.total L o east rounds p T he, ht h' he',
      sub_sub_sub_cancel_right, mul_sub]

end ScalarPivot

/-! ### Signed entries after clearing -/

namespace ScalarPivot

variable {X : Type} [DecidableEq X] {k : ScalarPivot}

lemma Valid.transfer_clean {R S : Type} [CommRing R] [CommRing S]
    {m : k.C → Matrix X X R} {n : k.C → Matrix X X S}
    (h : k.Valid) (a : k.Allows m) (b : k.Allows n)
    (P : Matrix X X R → Matrix X X S → Prop)
    (zero : P 0 0) (one : P 1 1)
    (neg : ∀ {x y}, P x y → P (-x) (-y))
    (u q c) (hc : P (m c) (n c)) :
    P (k.clean m u q c) (k.clean n u q c) := by
  have zm {z : ℤ} (hz : |z| ≤ 1) {x y} (t : P x y) : P (z • x) (z • y) := by
    have : z = -1 ∨ z = 0 ∨ z = 1 := by rw [abs_le] at hz; omega
    rcases this with rfl|rfl|rfl
    · simpa using neg t
    · simpa using zero
    · simpa using t
  cases u with
  | false => exact zm (h.abs_eqn q c) one
  | true =>
    cases q with
    | none => exact zm (h.abs_out c) hc
    | some q =>
      simp only [ScalarPivot.clean, skin, Option.elim_some, smul_smul]
      by_cases l : k.Loose c
      · rcases l.2 q with hq|hq
        · rw [hq, zero_mul, zero_smul, zero_smul, sub_zero, sub_zero]
          exact zm (h.abs_eqn q c) one
        · have z := zm (h.abs_clear q c) hc
          simpa [hq] using z
      · rw [(a c).resolve_right l, (b c).resolve_right l, ← sub_smul, ← sub_smul]
        exact zm (h.abs_clear q c) one

/-! ### Unscored test blocks -/

variable [Fintype X]
variable {R S : Type} [CommRing R] [CommRing S]
  {m n : k.C → Matrix X X R} {g g' : k.C → GL X R}

lemma Valid.maps_block
    (h : k.Valid) (a : k.Allows m) (b : k.Allows n)
    (r s : Matrix X X R →+* Matrix X X S)
    (post : ∀ c, r (m c) = s (n c))
    (fwd : ∀ c, r (g c).val = s (g' c).val)
    (u q c) : r (k.block m g u q c) = s (k.block n g' u q c) := by
  have cl := h.transfer_clean a b (fun x y => r x = s y) (by simp) (by simp)
    (fun e => by rw [_root_.map_neg, _root_.map_neg, e]) u q c (post c)
  have rev (i) : r ((g i)⁻¹).val = s ((g' i)⁻¹).val :=
    left_inv_eq_right_inv (a := r (g i).val)
      (by rw [← _root_.map_mul, Units.inv_mul, _root_.map_one])
      (by rw [fwd, ← _root_.map_mul, Units.mul_inv, _root_.map_one])
  simp only [block, _root_.map_mul, cl, fwd, rev]

lemma Valid.over_block
    (h : k.Valid) (a : k.Allows m)
    (A : Subring (Matrix X X R))
    (post : ∀ c, m c ∈ A)
    (gates : ∀ c, (g c).val ∈ A ∧ ((g c)⁻¹).val ∈ A)
    (u q c) : k.block m g u q c ∈ A := by
  have cl := h.transfer_clean a a (fun x _ => x ∈ A) A.zero_mem A.one_mem
    (fun e => A.neg_mem e) u q c (post c)
  exact A.mul_mem (A.mul_mem (gates _).2 cl) (gates _).1

variable {J K : Type} [Field K] [Fintype J]
  {f : ValuationType} {m : k.C → Matrix X X (Puiseux J K)}
  {g : k.C → Air J K X}

lemma Kit.floats_block [CompleteSpace f.Top]
    {m' : k.C → Matrix X X ℂ} {g' : k.C → GL X ℂ}
    (h : k.Kit m g) (a : k.Allows m') {p : Port J K f}
    (post : ∀ c, p.Clear (m c) ∧ p.evalM (m c) = m' c)
    (gates : ∀ c, p.Traces (g c) (g' c))
    (u q c) :
    p.Clear (k.block m g u q c) ∧
      p.evalM (k.block m g u q c) = k.block m' g' u q c := by
  have cl := h.valid.transfer_clean h.allows a (fun x y => p.Clear x ∧ p.evalM x = y)
    ⟨.zero, p.evalM_zero⟩ ⟨.one, p.evalM_one⟩
    (fun e => ⟨e.1.neg, by rw [Port.evalM_neg, e.2]⟩) u q c (post c)
  have fwd := (gates c).1.1
  have rev := (gates (k.mark u q)).1.2
  have mul := rev.mul cl.1
  refine ⟨mul.mul fwd, ?_⟩
  unfold block
  rw [Port.evalM_mul mul.abs fwd.abs, Port.evalM_mul rev.abs cl.1.abs,
      cl.2, ← (gates _).2.2, ← (gates _).2.1]

open Puiseux GrowthBudget

lemma Kit.full_block [NumberField K] {e : J → ℕ+} {s : GrowthBudget K e}
    (h : k.Kit m g) {d b : ℕ}
    (post : ∀ c, (s.dilate b).Full (m c))
    (gates : ∀ c, (s.dilate d).Carries (g c))
    (u q c) :
    (s.dilate (d + b + d)).Full (k.block m g u q c) := by
  have neg : (0 : GrowthBudget K e).Full (-1 : Matrix X X (Puiseux J K)) := by
    -- Compare Quote.neg
    let r : K →+* Puiseux J K := HahnSeries.C
    rw [← (show r.mapMatrix (-1 : Matrix X X K) = -1 by
      rw [_root_.map_neg, _root_.map_one])]
    refine full_C (s := 0) (A := (-1 : Matrix X X K)) (fun v σ => ?_)
    change opNorm v (σ.mapMatrix _) ≤ _
    rw [_root_.map_neg, _root_.map_one, opNorm_neg]
    exact opNorm_one_le _ |>.trans (Real.one_le_exp (b_nonneg ..))
  have cl := h.valid.transfer_clean h.allows h.allows (fun x _ => (s.dilate b).Full x)
    (full_zero _) (full_one _) (fun e => by simpa using neg.mul e)
    u q c (post c)
  rw [dilate_add, dilate_add]
  exact ((gates _).2.mul cl).mul (gates _).1

end ScalarPivot

/-! ### Format -/

variable {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}

lemma LatticeExpression.two_le_fee (N : ℕ) : 2*N ≤ LatticeExpression.fee N := Nat.le_add_left ..

lemma LatticeExpression.le_fee (N : ℕ) : N ≤ LatticeExpression.fee N := le_trans (by omega) (LatticeExpression.two_le_fee N)

lemma EvaluationScale.Stage.testFormat
    {N : ℕ} {b : Cable X} {d : EvaluationScale ι}
    (s : d.Stage N b)
    {i : ι} {l : Level} (h : d.Matches i l)
    (dim : (d.step i)^2 * Real.log (Fintype.card (X i)) ≤ N * (d.R / d.k)^2)
    {Q C : Type} [Fintype C]
    (T : Test (b.modem d.step i) (b.modem d.step i).sites Q C J K)
    (cardJ : Fintype.card J ≤ N)
    (cols : Fintype.card C ≤ N)
    {P : ℝ} (hi : LatticeExpression.fee N ≤ P)
    (scores : ∀ c, |T.score c| ≤ P * d.R) :
    T.Format l P := by
  have hs : 0 ≤ d.step i := h.lam ▸ l.lam_pos.le
  have le : (N : ℝ) ≤ P := le_trans (Nat.cast_le.mpr (LatticeExpression.le_fee N)) hi
  have rad : (b.modem d.step i).rad ≤ l.lam * l.k * P := by
    rw [h.lam, h.k, mul_assoc, mul_comm d.k P]
    exact (s.rad_le i hs).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right le d.hk.le) hs)
  exact {
    one := le_trans (by
      exact_mod_cast (show 1 ≤ LatticeExpression.fee N from
        le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))) hi
    vars := le_trans (Nat.cast_le.mpr cardJ) le
    cols := le_trans (Nat.cast_le.mpr cols) le
    flags := le_trans (Nat.cast_le.mpr ((s.sites_card_le i).trans (Nat.le_add_right ..))) hi
    rad := rad
    flag_rad := (PortLayout.rad_le_iff ..).mp rad
    dim := by
      rw [h.lam, h.R, h.k, mul_comm _ P]
      exact dim.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))
    scores := by rw [h.R, mul_comm d.R]; exact scores
  }

end OAI.NumberTheory.Transcendence.VolumeComparison
