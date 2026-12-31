module

public import OAI.NumberTheory.Langlands.Search.Bridge
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Paying from a prism

Read the specialized image from the bottom `s = α*a` of the window.
Summing increments against the v strip gives the integral lower bound.
-/

namespace OAI.NumberTheory.Langlands.Search

open Set MeasureTheory

private lemma lower {a b : ℝ} (h : a ≤ b) {f : ℝ → ℝ} (hf : Antitone f) (g : ℝ → ℝ)
    (inc : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (d - c) * f d ≤ g d - g c) :
    ∫ s in a..b, f s ≤ g b - g a := by
  have approx (n : ℕ) (c d : ℝ) (ac : a ≤ c) (cd : c ≤ d) (db : d ≤ b) :
      2^n * ((∫ s in c..d, f s) - (g d - g c)) ≤ (d-c) * (f c - f d) := by
    induction n generalizing c d with
    | zero =>
      have i := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => f c)
        cd hf.intervalIntegrable
        intervalIntegrable_const (fun x hx => hf hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at i
      rw [pow_zero]
      linarith [inc _ _ ac cd db]
    | succ n ih =>
      let m := (c + d)/2
      have x : c ≤ m := by dsimp [m]; linarith
      have y : m ≤ d := by dsimp [m]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b:=m) hf.intervalIntegrable
        hf.intervalIntegrable, pow_succ]
      have p := ih c m ac x (y.trans db)
      have q := ih m d (ac.trans x) y db
      dsimp [m] at *
      linarith only [p,q]
  by_contra! m
  obtain ⟨n,e⟩ := pow_unbounded_of_one_lt
    ((b-a) * (f a - f b) / ((∫ s in a..b, f s) - (g b - g a))) (show (1:ℝ)<2 by norm_num)
  exact (approx n a b le_rfl h le_rfl).not_gt ((div_lt_iff₀ (sub_pos.mpr m)).mp e)

variable {S X : Type} [CompleteLattice S] [Ranked S]
    [Lattice X] [Ranked X] [BT X] {o : X} {R : Prism S o}
    {a b α err : ℝ} {F G : Score S} {x y : X}

private lemma gain (p : 0 < α) (hy : R.Sends (G.scale α) y) (ab : a ≤ b) (v : S) :
    α * (∫ s in a..b, rk (v ⊓ G.ge s)) ≤
      rk (R.strip (α*a) (α*b) v ⊓ (y ⊔ shift o (α*a))) - rk (shift o (α*a)) := by
  let D (t : ℝ) := R.strip (α*a) (α*t) v ⊓ (y ⊔ shift o (α*a))
  have ha : D a = shift o (α*a) := by simp [D]
  have m : Monotone (α * ·) := fun _ _ h => mul_le_mul_of_nonneg_left h p.le
  rw [← intervalIntegral.integral_const_mul]
  suffices (∫ s in a..b, α * rk (v ⊓ G.ge s)) ≤ rk (D b) - rk (D a) by
    simpa [ha] using this
  refine lower ab (fun _ _ h => m (rk_mono (inf_le_inf le_rfl (G.ge_antitone h))))
    (fun t => rk (D t)) ?_
  intro c d ac cd db
  have i : R.strip (α*a) (α*d) (v ⊓ G.ge d) ≤ D d := by
    refine le_inf (R.strip_mono _ _ inf_le_left) ?_
    simpa only [Score.ge_scale _ p, mul_div_cancel_left₀ _ p.ne'] using
      (R.strip_mono (α*a) (α*d) (inf_le_right (a:=v))).trans (hy.strip_le _ _)
  have j : D d ⊓ shift o (α*c) = D c := by
    unfold D
    rw [inf_right_comm, R.inf_strip_right (m ac) (m cd)]
  have e := gap_mono_left i (shift o (α*c))
  rw [gap, gap, j, R.inf_strip_right (m ac) (m cd),
    R.rk_strip (m (ac.trans cd)), R.rk_strip (m ac)] at e
  linarith only [e]

private lemma pay [RankCC X] (p : 0 < α) (hx : R.Sends (F.scale α) x)
    (hy : R.Sends (G.scale α) y) (hg : gap y x ≤ α * err) :
    PaidBy (prismBonus R) α err F G := by
  intro u v a b ab
  have h : α * a ≤ α * b := by gcongr
  let s := R.strip (α*a) (α*b)
  let l := shift o (α*a)
  let z := s v ⊓ (y ⊔ l)
  let w := z ⊓ (x ⊔ l)
  have i : rk z - rk w ≤ α * err := by
    refine (gap_mono_left inf_le_right _).trans ?_
    have t := gap_sup_add_gap_inf y l x l
    rw [gap_self, add_zero] at t
    exact ((le_add_of_nonneg_right (gap_nonneg ..)).trans t).trans hg
  have j : w ≤ s (F.ge a) := by
    have k : w ≤ (x ⊔ l) ⊓ shift o (α*b) :=
      le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans (R.strip_le h v)))
    refine (k.trans (hx.clip_le h)).trans (R.strip_mono _ _ ?_)
    refine (Score.gt_le_ge ..).trans ?_
    rw [Score.ge_scale _ p, mul_div_cancel_left₀ _ p.ne']
  have t : rk w - rk (s u ⊓ s v) ≤ (α*b - α*a) * gap (F.ge a) u := by
    calc
      _ ≤ gap w (s u) :=
        sub_le_sub le_rfl (rk_mono (le_inf inf_le_right
          (inf_le_left.trans (inf_le_left.trans inf_le_left))))
      _ ≤ gap (s (F.ge a)) (s u) := gap_mono_left j _
      _ ≤ rk (s (F.ge a)) - rk (s (F.ge a ⊓ u)) :=
        sub_le_sub le_rfl (rk_mono (le_inf (R.strip_mono _ _ inf_le_left)
          (R.strip_mono _ _ inf_le_right)))
      _ = _ := by
        simp only [s, R.rk_strip h, gap]
        ring
  rw [prismBonus, R.rk_strip h, charge]
  linarith only [t, i, gain p hy ab v]

public theorem bridgeResults : BridgeResults := by
  constructor
  intro S X _ _ _ _ _ _ _ o R F G α err x y _ _
  exact pay

end OAI.NumberTheory.Langlands.Search
