module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Chart
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Far deposit for deep sweeps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

abbrev words (a : Pad ℝ) [NeZero a.radix] : Alphabet := .ofFinite a.Word

def bank (M : Mission) (r : ℝ) := (M.r+1:ℝ)*r + 1

lemma bank_pos (M : Mission) {r : ℝ} (hr : 1 ≤ r) : 0 < bank M r := by
  unfold bank; positivity

private structure Fit (a : Pad ℝ) (W : Box ℝ) (r : ℝ) : Prop extends a.Valid where
  lo : a.size ≤ W.m
  hi : W.m ≤ r * a.size

private lemma fit_fee {a : Pad ℝ} {W : Box ℝ} {r : ℝ} (h : Fit a W r) :
    temp a^2 * W.m ∈ Set.Icc 1 r := by
  rw [fee h.toValid]
  exact ⟨(one_le_div (size_pos h.toValid)).mpr h.lo,
    (div_le_iff₀ (size_pos h.toValid)).mpr h.hi⟩

variable [Scope] {M : Mission} {L : ∀ [Tick], Stage M}
  {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} {r : ℝ}

private lemma stake [∀ [Tick], NeZero a.radix] {W : ∀ [Tick], Box ℝ}
    (hr : 1 ≤ r) (v : Often (Fit a W r)) (h : Often (∀ x, a.shift x ∈ W.pts)) :
    Stake M (temp a) W (V := words a) a.shift 1 (bank M r) where
  shifts := h
  pos := one_pos
  cash := bank_pos M hr
  prize := by
    pulse [v] with g
    change 1 ≤ temp a^2 * log (Nat.card a.Word)
    rw [log_word,fee g.toValid,div_self (size_pos g.toValid).ne']
  budget := by
    pulse [v] with g
    have f := g.toValid
    have t := mul_le_mul_of_nonneg_left (fit_fee g).2
      (show 0 ≤ (M.r:ℝ)+1 by positivity)
    have u : temp a^2 * log (Nat.card (words a)) = 1 := by
      change _ * log (Nat.card a.Word) = _
      rw [log_word,fee f,div_self (size_pos f).ne']
    unfold bank
    linarith only [t,u]

private lemma midnight (c : Chart T a) (w : World L (exp (3*rise a)))
    (deep : ∃ K : ℕ, Often (L.DeepKit K (rise a)))
    (f : Far uf (fun i => @T ⟨i⟩) (fun i => @a ⟨i⟩) (M.value M.d) r) :
    ∃ (S cost : ∀ [Tick], ℝ) (W : ∀ [Tick], Box ℝ), Often (Fit a W r) ∧
      Often (∀ x, a.shift x ∈ W.pts) ∧
      Midnight L (rise a) T S a.depth cost (temp a) W := by
  obtain ⟨s₀,c₀,w₀,big,room,err,loss,h⟩ := f
  let s : ∀ [Tick], ℝ := s₀ Tick.val
  let t : ∀ [Tick], ℝ := c₀ Tick.val
  let W : ∀ [Tick], Box ℝ := w₀ Tick.val
  let S : ∀ [Tick], ℝ := min s (rise a)
  have tall : glim S ≤ glim (rise a) := by pulse; exact min_le_right ..
  have far : Huge (glim S) ∧ glim T ≺ₙ glim S := by
    have e : glim S = min (glim s) (glim (rise a)) := by pulse; rfl
    rcases le_total (glim s) (glim (rise a)) with g | g
    · rw [e,min_eq_left g]; exact ⟨big,room⟩
    · rw [e,min_eq_right g]; exact ⟨c.tall,c.plenty⟩
  have v : Often (Fit a W r) := by
    filter_upwards [c.valid,h] with i g b
    exact ⟨g,b.2.1,b.2.2.1⟩
  have wm : Huge (glim W.m) := by
    have pos : 0 < glim a.g := by pulse [c.valid]; exact digit_pos
    refine (c.tall.mono (c.tiny.lt pos.le).le).mono ?_
    pulse [v] with g; exact (digit_le g.toValid).trans g.lo
  have m : Limited (glim (temp a^2 * W.m)) :=
    LeO.trans (leO_of_abs_le (by
      pulse [v] with g
      rw [abs_of_pos (one_pos.trans_le (fit_fee g).1)]
      exact (fit_fee g).2.trans (le_abs_self _))) (limited_std r)
  have id (x : ∀ [Tick], ℝ) :
      glim (temp a^2 * x) = glim (temp a^2 * W.m) * (glim x / glim W.m) := by
    rw [glim_mul,glim_mul]; have := wm.pos; field_simp
  have en : Negligible (glim T).exp (glim (temp a^2 * W.err)) := by
    rw [id]
    exact m.moderate.mul_negligible err
  refine ⟨S,t,W,v,h.mono (fun _ b => b.2.2.2.2.1), ⟨w,c.big,far.1,far.2,wm,?_,m,?_,?_,
    en.infinitesimal, ?_,?_⟩, deep,tall,c.horizonErr,en,c.lower,c.upper⟩
  · have ok : Often (W.Valid ∧ 4*W.m ≤ a.depth) := h.mono fun _ b => ⟨b.1,b.2.2.2.1⟩
    pulse [ok,wm.pos,c.tall.pos,c.upper.lt (ex_pos _).le] with b p q u
    refine ⟨b.1, by linarith [b.2], u.le.trans (exp_le_exp.mpr (by linarith)), ?_⟩
    unfold temp; positivity
  · have e : glim (temp a^2 * a.depth) = glim (a.depth / a.size) := by
      pulse [c.valid] with h; exact fee h _
    rw [e]; exact c.deep.depth
  · refine (c.horizonErr.mono (leO_of_abs_le ?_)).infinitesimal
    pulse [far.1.pos,c.tall.pos,tall] with p q v
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    gcongr
  · rw [id]; exact m.mul_infinitesimal loss.div_infinitesimal
  · filter_upwards [h] with i b
    intro p g
    obtain ⟨a,d⟩ := mem_band.mp g
    exact b.2.2.2.2.2 _ (mem_band.mpr ⟨a,d.trans (min_le_left ..)⟩)

lemma Chart.fund [DeepFarAPI] [∀ [Tick], NeZero a.radix]
    (c : Chart T a) (w : World L (exp (3*rise a))) (hr : 1 ≤ r)
    (deep : ∃ K : ℕ, Often (L.DeepKit K (rise a)))
    (f : Far uf (fun i => @T ⟨i⟩) (fun i => @a ⟨i⟩) (M.value M.d) r) :
    ∃ (n : ∀ [Tick], ℕ) (_ : ∀ [Tick], NeZero n),
      Often (a.depth ≤ log n ∧ log n ≤ a.depth + 1) ∧
      ∀ {A : ∀ [Tick], Alphabet}
        (p : ∀ [Tick], Port ((words a).prod (torus M.r n)) A),
        Deposit L T (temp a) p a.shift 1 (bank M r) := by
  obtain ⟨_,_,_,v,h,g⟩ := midnight c w deep f
  obtain ⟨_,_,q,d⟩ := DeepFarAPI.deep g
  refine ⟨_,_,q,fun p => d (stake hr v h) ?_ p⟩
  pulse [c.valid] with u
  refine ⟨(log_word a).le.trans (size_le u), fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (u.shift v).trans (exp_le_one_iff.mpr (neg_nonpos.mpr u.margin.le))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
