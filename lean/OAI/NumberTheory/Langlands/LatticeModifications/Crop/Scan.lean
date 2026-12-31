module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Woven
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Movie
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Brace
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Sweeping from a woven show
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open Set ArithmeticIntersections.Reel BLine Rates FB
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {P : Pool} {A : Row (FB C)}

structure SweepQuote (q : Quote) (w m α ε : ℝ) : Prop where
  billed : 0 < m
  positive : 0 < α
  mass : 2 * α * m ≤ q.p
  width : 8 * (1 + q.c) ≤ w
  error : 2 * (q.r * q.e) ≤ min ε (1/2) * α * m

/-- Output cost at a generic cut, in a narrow window. -/
def fee (m : ℝ) {H} (b : Sb (win H A.obj)) (c : Cut A) (s : ℝ) :=
  gap (genTail H s c) b / A.dim / m

structure SweepCert (v : Season Ω (system C) P) (α ε H : ℝ) (f : P.X → ℝ)
    (cost : P.Token → ℝ → ℝ) (w : P.X → ℝ) : Prop where
  hit {x k} : P.admits x k → |w x + f x - scan H α (cost k)| ≤ ε*H
  same {x y} : P.same x y → w y = w x
  move {t x y} : Move P t x y → |w x + f x - (w y + f y)| ≤ ε*H*t
  movie {U x} : IsOpen U → (∀ V, IsOpen V → V ⊆ U →
    ∃ T : Theater Ω (system C), T.U = V ∧ T.Pass ∧ v.arc T x) →
    WPSHOn U (fun z => -w (x z))

variable {w m α ε H : ℝ} {q : Quote} {v : Season Ω (system C) P} {f : P.X → ℝ}
    {d : P.Token → Cut A} {z : Pad (system C)}
    {u : P.X → Playbill (system C (A * z.row))}

private def curtain (P : Pool) (z : Pad (system C)) (b : Sb (win H A.obj)) :=
  (system C).mul (shift (slot A b) H) (z.point P H)

private def raw (q : Quote) (m : ℝ) (b : Sb (win H A.obj))
    (z : Pad (system C)) (u : P.X → Playbill (system C (A * z.row))) (x : P.X) :=
  priceAt (shift (curtain P z b) (-(q.c*H))) q.r (q.r*(q.b*H)) m (u x)

private def correctedPrice (q : Quote) (m : ℝ) (b : Sb (win H A.obj))
    (P : Pool) (z : Pad (system C)) :=
  priceAt (shift (curtain P z b) (-(2*(q.c*H)))) q.r (q.r*(q.b*H)) m

omit [GenericKit] [LengthComplete C] in
private lemma curtain_level (hH : 0 < H) (b : Sb (win H A.obj))
    {s t} (hle : t+s ≤ w*H) :
    shift (seat A z P H) (-(w*H)) ≤ shift (shift (curtain P z b) (-t)) (-s) := by
  rw [shift_shift]
  apply shift_mono _ (by linarith only [hle])
  apply (system C).mul_mono _ le_rfl
  simpa using shift_mono (slot_ge A hH.le b) (le_refl H)

omit [GenericKit] [LengthComplete C] in
private lemma reprice (hP : ∀ x, P.H x = H) (b : Sb (win H A.obj)) (x) (s) :
    raw q m b z u x s = correctedPrice q m b P z (lowered q f u x) (s+f x) := by
  simp only [raw,correctedPrice,priceAt,lowered,Playbill.cost,Playbill.lower,hP]
  rw [gap_shift_left,neg_neg,shift_shift,shift_shift,shift_shift]
  ring_nf

private lemma target_price (b : Sb (win H A.obj)) (k) (s) :
    correctedPrice q m b P z (aim A w q d z H k) s = ideal A (4*(w*H)) m (d k) b s := by
  simp only [correctedPrice,priceAt,aim,Playbill.cost,plated,ideal,curtain]
  rw [add_sub_cancel_right,gap_shift_left,neg_neg,shift_shift,shift_shift]
  rw [← LMS.shift_mul,shift_shift,LMS.gap_mul_left]
  ring_nf

omit [GenericKit] [LengthComplete C] in
private lemma price_close (s : SweepQuote q w m α ε) (hr : 0 < q.r)
    (hH : 0 < H) (b : Sb (win H A.obj)) {X Y} {t} (ht : 0 ≤ t)
    (h : Close (w*H) q.r (q.e*t) (seat A z P H) X Y)
    {i} (hi : 2*(q.c*H)+i ≤ w*H) :
    |correctedPrice q m b P z X i - correctedPrice q m b P z Y i| ≤
      min ε (1/2) * t * α := by
  unfold correctedPrice priceAt
  rw [← sub_div,abs_div,abs_of_pos s.billed,div_le_iff₀ s.billed,sub_sub_sub_cancel_right]
  refine (h.cost hr.le (curtain_level hH b hi)).trans ?_
  linear_combination t * s.error

lemma Woven.sweep [CompleteSpace Ω]
    (h : Woven v w A q f d) (s : SweepQuote q w m α ε)
    (hH : 0 < H) (hP : ∀ x, P.H x = H) (b : Sb (win H A.obj)) :
    ∃ w, SweepCert v α ε H f (fun k => fee m b (d k)) w := by
  obtain ⟨z,u,h⟩ := h
  have wide := mul_le_mul_of_nonneg_right s.width hH.le
  have cap := mul_nonneg h.cap hH.le
  have hw : H ≤ 4*(w*H) := by linarith only [wide,cap,hH]
  have covers : ∀ x k, P.admits x k →
      CoversScan H α (w*H/2) (f x) (min ε (1/2)*H*α)
        (ideal A (4*(w*H)) m (d k) b) (raw q m b z u x) := by
    intro x k hk
    have corr := h.correction ⟨_,hk⟩
    rw [hP] at corr
    refine ⟨brace A hH.le hw _ _ s.billed s.positive ((h.sold hk).symm ▸ s.mass), ?_, ?_, ?_⟩
    · linarith only [wide,cap,hH,corr]
    · rw [mul_div_cancel_right₀ _ s.positive.ne']
      linear_combination H * min_le_right ε (1/2)
    · intro i hi
      have a := h.hit hk
      rw [hP] at a
      rw [reprice (f := f) hP,← target_price (q := q) (z := z)]
      exact price_close s h.toGood.pos hH b hH.le a
        (by linarith only [wide,cap,hH,(le_abs_self _).trans corr,hi.2])
  refine ⟨fun x => scanOn (-(w*H/2)) (w*H/2) α (raw q m b z u x),?_,?_,?_,?_⟩
  · intro x k hk
    have eq : EqOn (ideal A (4*(w*H)) m (d k) b) (fee m b (d k)) (Icc 0 H) :=
      fun _ hi => ideal_eq A hH.le hw (d k) b hi.2
    rw [← ScanCost.scan_congr eq]
    refine (covers _ _ hk).abs_le.trans ?_
    rw [mul_div_cancel_right₀ _ s.positive.ne']
    exact mul_le_mul_of_nonneg_right (min_le_left ..) hH.le
  · intro x y e
    rw [raw,h.same e]; rfl
  · intro t x y e
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩,_⟩ := e.level
    have ht := mul_nonneg hH.le e.nn
    refine ((covers _ _ hk).lip (covers _ _ hl) (k := min ε (1/2)*(H*t)*α) ?_).trans ?_
    · intro i hi
      rw [reprice (f := f) hP,reprice (f := f) hP,sub_add_cancel,sub_add_cancel]
      have a := h.move e
      rw [hP] at a
      exact price_close s h.toGood.pos hH b ht a (by linarith only [wide,cap,hH,hi.2])
    · rw [mul_div_cancel_right₀ _ s.positive.ne',mul_assoc ε]
      exact mul_le_mul_of_nonneg_right (min_le_left ..) ht
  · intro U x hU play
    unfold raw
    refine movie hU (by linarith only [hw,hH]) s.billed s.positive ?_
    intro V hv sub
    obtain ⟨T,rfl,p,a⟩ := play V hv sub
    refine ⟨T,rfl,p,fun i hi => ⟨_,_,h.performs a p i hi,?_⟩⟩
    rw [hP]
    exact curtain_level hH b (by linarith only [wide,cap,hH])

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
