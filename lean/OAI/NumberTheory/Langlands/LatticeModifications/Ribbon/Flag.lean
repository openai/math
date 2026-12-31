module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.TrimFee

/-!
# From charges to edge wages

Weak stage line with fee `a`. Taking a cut `b ≤ a` could lose the
mass on the region of strict inequality; this file provides the
tail estimate for this argument (via `WageAPI`). One need not
restrict to the particular fee difference: only a positive row
locus containing this region with bounded inclination.
 -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open AG AG.VDivR Pillar Wall Wall.Bunker Wall.Bunker.Estate

variable {R : Wall.Roster} {S : Wall.Shape R} {B : Bunker S} {i : B.I}

/-- Rational dominating fee with same positive locus. -/
private lemma like {g : B.Fee i} (h : Effective g) :
    ∃ d, Eff d ∧ B.fee i g ≤ B.fee i d ∧
      ∀ x, B.fee i g x = 0 → B.fee i d x = 0 := by
  induction h with
  | eff hg => exact ⟨_, hg, le_rfl, fun _ => id⟩
  | @add a b ha hb ia ib =>
    obtain ⟨c, hc, hca, c0⟩ := ia
    obtain ⟨d, hd, hdb, d0⟩ := ib
    refine ⟨_, hc.add hd, ?_, ?_⟩
    · rw [map_add, map_add]
      exact add_le_add hca hdb
    · intro x
      simp only [map_add, Pi.add_apply]
      intro h
      obtain ⟨a0, b0⟩ := (add_eq_zero_iff_of_nonneg (nonneg_fee ha x)
        (nonneg_fee hb x)).mp h
      rw [c0 x a0, d0 x b0, add_zero]
  | @smul a r _ hr ia =>
    rcases hr.eq_or_lt with rfl|hr
    · rw [zero_smul]
      exact ⟨_, eff_zero, le_rfl, fun _ => id⟩
    obtain ⟨d, hd, hda, d0⟩ := ia
    obtain ⟨q, hq⟩ := exists_rat_gt r
    refine ⟨q • d, hd.smul (Rat.cast_nonneg.mp ((hr.trans hq).le)), ?_, ?_⟩
    · rw [map_smul, map_rat_smul]
      intro x
      rw [Pi.smul_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
      exact mul_le_mul_of_nonneg hq.le (hda x) hr.le (nonneg_fee hd.effective x)
    · rw [map_smul, map_rat_smul]
      intro x
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      intro h
      rw [d0 x ((mul_eq_zero.mp h).resolve_left hr.ne'), smul_zero]

/-- Exact meet of rational effective fees after refinement. -/
private lemma meet (p : B.Policy) {d e : B.Fee i} (hd : Eff d) (he : Eff e) :
    ∃ j, B.Below i j ∧ ∃ g, ∀ x, B.fee j g x = min (B.fee i d x) (B.fee i e x) := by
  obtain ⟨j, f, hf, c, l, r, _, hl, hr, hd', he', h⟩ := p.split i hd he
  refine ⟨j, ⟨f, hf⟩, c, fun x => ?_⟩
  have dis : Disjoint (supp l) (supp r) := Set.disjoint_left.mpr fun y yl yr => by
    obtain ⟨z, rfl⟩ := (p.day j).sees hl yl
    exact Set.disjoint_left.mp h (show z ∈ (B.M j).supp l from yl) yr
  rw [← fee_move hf, ← fee_move hf, hd', he', map_add, map_add]
  have either : B.fee j l x = 0 ∨ B.fee j r x = 0 := (x.gauge j).apart hl hr dis
  rw [Pi.add_apply, Pi.add_apply]
  rcases either with h|h
  · rw [h, add_zero, min_eq_left (le_add_of_nonneg_right (nonneg_fee hr.effective x))]
  · rw [h, add_zero, min_eq_right (le_add_of_nonneg_right (nonneg_fee hl.effective x))]

/-- Flat fee covering the part where `g ≥ δ`. -/
private lemma flat (p : B.Policy) {g : B.Fee i} (h : Effective g) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ j, B.Below i j ∧ ∃ d, 0 ≤ B.fee j d ∧ B.fee j d ≤ 1 ∧
      (∀ x, 0 < B.fee j d x ↔ 0 < B.fee i g x) ∧
      ∀ x, δ ≤ B.fee i g x → B.fee j d x = 1 := by
  let r := B.depth i / δ
  have b := p.positive i
  have hr : 0 < r := div_pos b hδ
  obtain ⟨d, hd, hdd, h0⟩ := like (h.smul hr.le)
  obtain ⟨j, hj, e, he⟩ := meet p hd (eff_scalar _)
  refine ⟨j, hj, (B.depth i)⁻¹ • e, ?_⟩
  rw [map_smul]
  rw [fee_scalar] at he
  rw [map_smul] at hdd h0
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x h => ?_⟩
  all_goals rw [Pi.smul_apply, smul_eq_mul, he]
  · exact mul_nonneg (inv_nonneg.mpr b.le) (le_min (nonneg_fee hd.effective x) b.le)
  · exact (inv_mul_le_one₀ b).mpr (min_le_right ..)
  · rw [mul_pos_iff_of_pos_left (inv_pos.mpr b), lt_min_iff, and_iff_left b]
    constructor
    · intro h'
      refine (nonneg_fee h x).lt_of_ne ?_
      intro heq
      refine h'.ne' (h0 x ?_)
      change (0 : ℝ) = _ at heq
      rw [Pi.smul_apply, ← heq, smul_zero]
    · exact fun h' => (mul_pos hr h').trans_le (hdd x)
  · rw [min_eq_right, inv_mul_cancel₀ b.ne']
    calc
      B.depth i = r * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ r * B.fee i g x := mul_le_mul_of_nonneg_left h hr.le
      _ ≤ _ := hdd x

private lemma overhead_like (p : B.Policy) {d e : B.Fee i}
    (h : ∀ y, 0 < B.fee i d y ↔ 0 < B.fee i e y) (D : B.Ledger) (L) :
    overhead D i 0 d L = overhead D i 0 e L := by
  unfold overhead
  refine Finset.sum_congr (Finset.filter_congr ?_) (fun _ _ => rfl)
  intro r _
  obtain ⟨y, hy⟩ := p.realize i ((D.crop i).row r)
  rw [map_zero]
  simpa only [hy, mul_pos_iff_of_pos_left (p.positive i)] using h y

public lemma edge {σ : Type} [Finite σ]
    {E : B.Estate σ} {D : B.Ledger} (s : E.Sound) (p : D.Paid)
    {x : σ → ℝ} (w : E.wide x)
    {a b g : B.Fee i} {r : ℝ} (hg : Effective g) {c : ℝ}
    (incline : a - b = c • g) (inc : 0 ≤ c)
    (weak : E.H i x a ∈ (B.M i).special.gd.weak)
    (rev : overhead D i 0 g (E.H i x a) = (E.orchard D).gross x - r) :
    B.fee i b ≤ B.fee i a ∧ Edge (E.orchard D) x (B.fee i a) (B.fee i b) r := by
  refine ⟨?_, ?_⟩
  · rw [s.fee_le, incline]
    exact hg.smul inc
  intro δ hδ
  have m : 0 < c + 1 := add_pos_of_nonneg_of_pos inc zero_lt_one
  obtain ⟨j, ⟨f, hf⟩, d, lo, hi, pos, flat⟩ := flat s.toPolicy hg (div_pos hδ m)
  refine ⟨B.fee j d, ?_, ?_⟩
  · have alike : ∀ y, 0 < B.fee j d y ↔ 0 < B.fee j (f.fee g) y := by
      rwa [fee_move hf]
    rw [← rev, ← overhead_move p s.toPolicy hf, map_zero, s.pull_H hf,
      ← overhead_like s.toPolicy alike, ← fee_move hf a]
    refine s.tail p w ?_ lo hi
    rw [← s.pull_H hf]
    exact GD.weak_pull _ weak
  · intro y strict
    refine flat y ((div_le_iff₀' m).mpr ?_)
    calc
      _ ≤ B.fee i a y - B.fee i b y := (lt_sub_iff_add_lt'.mpr strict).le
      _ = c * B.fee i g y := by
        change (B.fee i a - B.fee i b) y = _
        rw [← map_sub, incline, map_smul]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (nonneg_fee hg y)


@[expose] public section

variable {σ : Type}

/-- Loaded distribution concentrated at `0,n`.
In the peak application this is precisely the burst predicate,
to be tested on `{0 < value}` for loose, or `{value < n}` for tight. -/
structure Sector (E : B.Estate σ) (D : B.Ledger) (x : σ → ℝ)
    (e : B.Fee i) (n : ℝ) (exc : ℝ → ℝ) : Prop where
  pos : 0 < n
  lo : Effective e
  hi : Effective (n • scalar _ - e)
  test (z : ℝ) (f : ℝ → ℝ) :
    ∑ k, (f (((D.crop i).row k).eval e) - f 0) *
      (D.crop i).load (E.H i x (z • e)) k =
    (f n - f 0) * exc z

namespace Sector

variable {E : B.Estate σ} {D : B.Ledger} {x : σ → ℝ} {e : B.Fee i} {n : ℝ}
  {exc : ℝ → ℝ} {a b : B.Fee i}
  (s : E.Sound) (p : D.Paid) (w : E.wide x)
  (h : Sector E D x e n exc) {z u : ℝ}
  (ha : a = z • e + u • scalar _)
  (weak : E.H i x a ∈ (B.M i).special.gd.weak)

include h ha

lemma overhead_lo : overhead D i 0 e (E.H i x a) = exc z := by
  rw [ha, H_shift, overhead, Finset.sum_filter]
  simpa [ite_mul,h.pos] using h.test z fun y => if 0 < y then 1 else 0

include s p

lemma overhead_hi :
    overhead D i 0 (n • scalar _ - e) (E.H i x a) =
      (E.orchard D).gross x - exc z := by
  rw [ha, H_shift, overhead, Finset.sum_filter, s.gross_H p i x (z • e),
    Farm.Crop.gross]
  have t := h.test z fun y => if y < n then 1 else 0
  simp [h.pos, sub_mul, ite_mul, Finset.sum_sub_distrib] at t
  simpa [sub_eq_add_neg] using sub_eq_iff_eq_add'.mp t

variable [Finite σ]
include w weak

lemma loose {t : ℝ} (hb : b = t • e + u • scalar _) (tz : t ≤ z) :
    B.fee i b ≤ B.fee i a ∧
      Edge (E.orchard D) x (B.fee i a) (B.fee i b) ((E.orchard D).gross x - exc z) := by
  refine edge s p w h.lo ?_ (sub_nonneg.mpr tz) weak ?_
  · rw [ha, hb, add_sub_add_right_eq_sub, sub_smul]
  · rw [h.overhead_lo ha, sub_sub_cancel]

lemma tight {t v : ℝ} (hb : b = t • e + v • scalar _) (zt : z ≤ t) (uv : u - v = (t-z)*n) :
    B.fee i b ≤ B.fee i a ∧
      Edge (E.orchard D) x (B.fee i a) (B.fee i b) (exc z) := by
  refine edge s p w h.hi ?_ (sub_nonneg.mpr zt) weak (h.overhead_hi s p ha)
  rw [ha, hb, smul_sub, ← mul_smul, ← uv, sub_smul, sub_smul]
  abel

end Sector

end

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
