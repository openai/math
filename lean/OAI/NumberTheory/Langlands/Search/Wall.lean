module

public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PairInd

/-!
# Approximating a ramp via approximate levels

Construct proxies with convex price control by midpoint mixing along
dyadic meshes. The price bound on levels is affine.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Wall

def mix (f g : Score L) := f.scale (1/2) + g.scale (1/2)

lemma mix_range {f g : Score L} (hf : f.InRange 0 1) (hg : g.InRange 0 1) :
    (mix f g).InRange 0 1 := by
  have k : (0:ℝ) ≤ 1/2 := by norm_num
  have h := (hf.scale k).add (hg.scale k)
  norm_num at h
  exact h

lemma d2_mix {f g p q : Score L} (hf : f.L2) (hg : g.L2) (hp : p.L2) (hq : q.L2)
    {c : ℝ} (h : f.d2 p ≤ c) (i : g.d2 q ≤ c) :
    (mix f g).d2 (mix p q) ≤ c := by
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have b : (1:ℝ)/2 ≤ 1 := by norm_num
  have z := dist_interp_interp_le (⟨f,hf⟩ : Score2 L) ⟨g,hg⟩ ⟨p,hp⟩ ⟨q,hq⟩ a b
  rw [Score2.interp_eq _ _ a b, Score2.interp_eq _ _ a b,
    show (1:ℝ)-1/2 = 1/2 by norm_num] at z
  exact z.trans (by rw [Score2.dist_eq,Score2.dist_eq]; dsimp; linarith)

lemma d2_ind (x y : L) : (Score.ind x).d2 (.ind y) = Real.sqrt (rdist x y) := by
  rw [← Real.sqrt_sq ((Score.ind x).d2_nonneg (.ind y)),
    Score.d2_sq (Score.inRange_ind _).l2 (Score.inRange_ind _).l2]
  simp only [rdist, gap, Score.ind_pair_ind, inf_idem, inf_comm y]
  congr 1
  ring

structure Step (a b q : ℝ) (x : ℝ → ℝ) : Prop where
  left {t : ℝ} : t ≤ a → x t = 0
  right {t : ℝ} : b ≤ t → x t = 1
  bound {t : ℝ} : a ≤ t → t ≤ b → |(t-a) - (b-a) * x t| ≤ q

lemma Step.mix {a b q : ℝ} (h : a < b) {x y} (hx : Step a ((a+b)/2) q x)
    (hy : Step ((a+b)/2) b q y) :
    Step a b q (fun t => 1/2 * x t + 1/2 * y t) := by
  constructor
  · intro t ht; rw [hx.left ht,hy.left (by linarith)]; ring
  · intro t ht; rw [hx.right (by linarith),hy.right ht]; ring
  · intro t ht ht'
    rcases le_total t ((a+b)/2) with h | h
    · rw [hy.left h]
      apply le_trans _ (hx.bound ht h)
      exact le_of_eq (by congr 1; ring)
    · rw [hx.right h]
      apply le_trans _ (hy.bound h ht')
      exact le_of_eq (by congr 1; ring)

open Real

variable {P : ℝ → Score L → Prop} {F : Score L} {ε : ℝ}

lemma cascade (h : ∀ s t f g, (f.InRange 0 1) → (g.InRange 0 1) →
    P s f → P t g → P ((s+t)/2) (mix f g))
    (init : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ U, rdist (F.ge t) U ≤ ε ∧ P t (.ind U))
    (q : ℝ) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (hq : b-a ≤ q * 2^n) :
    ∃ f g : Score L, f.InRange 0 1 ∧ g.InRange 0 1 ∧ P ((a+b)/2) g ∧
      f.d2 g ≤ √ε ∧ ∃ x, F.grid.Realizes f x ∧ Step a b q x := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨U,hU,hP⟩ := init ((a+b)/2) ⟨by linarith,by linarith⟩
    let hR := F.grid.realizes_ind (F.realizes.event_ge ((a+b)/2))
    rw [F.realizes.cut_ge] at hR
    refine ⟨_,_,Score.inRange_ind _,Score.inRange_ind _,hP,?_,_,hR,?_⟩
    · rw [d2_ind]
      exact sqrt_le_sqrt hU
    simp only [pow_zero,mul_one] at hq
    constructor
    · intro t ht; rw [Set.indicator_of_notMem]; simp; linarith
    · intro t ht; rw [Set.indicator_of_mem]; simp; linarith
    · intro t ht ht'
      rw [Set.indicator]
      split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  | succ n ih =>
    rw [pow_succ] at hq
    obtain ⟨f,g,hf,hg,p,r,x,rx,hx⟩ := ih (b := (a+b)/2) ha
      (by linarith) (by linarith) (by linarith)
    obtain ⟨f',g',hf',hg',p',r',x',rx',hx'⟩ := ih (a := (a+b)/2)
      (by linarith) hb (by linarith) (by linarith)
    have e := h _ _ g g' hg hg' p p'
    rw [show ((a+(a+b)/2)/2+((a+b)/2+b)/2)/2 = (a+b)/2 by ring] at e
    have d : (0:ℝ) ≤ 1/2 := by norm_num
    exact ⟨_,_,mix_range hf hf',mix_range hg hg',e,
      d2_mix hf.l2 hf'.l2 hg.l2 hg'.l2 r r',
      _,(rx.scale d).add (rx'.scale d),Step.mix hab hx hx'⟩

open MeasureTheory

/-- Mix level proxies. P parametrizes an affine price condition, e.g. cost
at most (1-t) times an area. The excess in approximation can be arbitrarily small. -/
public theorem approximate (hF : F.InRange 0 1)
    (mix_price : ∀ s t (f g : Score L), f.InRange 0 1 → g.InRange 0 1 →
      P s f → P t g → P ((s+t)/2) (f.scale (1/2) + g.scale (1/2)))
    (init : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ U, rdist (F.ge t) U ≤ ε ∧ P t (.ind U))
    {r : ℝ} (hr : √ε < r) :
    ∃ g, (Score.InRange g 0 1) ∧ P (1/2) g ∧ F.d2 g < r := by
  let d := √(rk (⊤ : L))
  have hd : 0 ≤ d := sqrt_nonneg _
  let q := (r-√ε)/(d+1)
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have key : d*q < r-√ε :=
    lt_of_lt_of_eq (mul_lt_mul_of_pos_right (show d < d+1 by linarith) hq)
      (mul_div_cancel₀ _ (by linarith))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/q) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨f,g,hf,hg,p,e,x,rx,hx⟩ := cascade mix_price init q n
    (le_refl _) (le_refl _) zero_lt_one
    (by simpa using (div_le_iff₀' hq).mp hn.le)
  rw [zero_add] at p
  refine ⟨g,hg,p,(Score.d2_triangle hF.l2 hf.l2 hg.l2).trans_lt ?_⟩
  suffices F.d2 f ≤ d*q by linarith
  rw [F.realizes.d2 rx]
  have hb := ((F.grid.realizes_constant _).le_iff F.realizes).mp hF.1
  have ht := (F.realizes.le_iff (F.grid.realizes_constant _)).mp hF.2
  refine le_trans (sqrt_le_sqrt (integral_mono_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (integrable_const (q^2)) ?_)) ?_
  · filter_upwards [hb,ht] with t hb ht
    have : |t-x t| ≤ q := by simpa using hx.bound hb ht
    exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  · rw [integral_const,F.grid.total,smul_eq_mul,sqrt_mul' _ (sq_nonneg _),sqrt_sq hq.le]

end OAI.NumberTheory.Langlands.Search.Wall
