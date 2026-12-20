/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Stencil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

namespace StencilCover

/-- Interval induction on a finite set of cuts. -/
private theorem cuts (P : ℝ → ℝ → Prop) (self : ∀ x, P x x)
    (trans : ∀ x y z, P x y → P y z → P x z)
    (s : Finset ℝ) {l r : ℝ} (lr : l ≤ r)
    (step : ∀ x y, l ≤ x → x < y → y ≤ r →
      (∀ z ∈ s, z ≤ x ∨ y ≤ z) → P x y) :
    P l r := by
  induction s using Finset.induction_on generalizing l r with
  | empty =>
    rcases lr.eq_or_lt with rfl|h
    · exact self _
    · exact step l r le_rfl h le_rfl (by simp)
  | @insert a s _ ih =>
    have aux (b c : ℝ) (lb : l ≤ b) (bc : b ≤ c) (cr : c ≤ r)
        (h : a ≤ b ∨ c ≤ a) : P b c := by
      refine ih bc fun x y bx xy yc safe =>
        step x y (lb.trans bx) xy (yc.trans cr) ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact h.imp (·.trans bx) (yc.trans ·)
      · exact safe z hz
    by_cases h : a ≤ l ∨ r ≤ a
    · exact aux l r le_rfl lr le_rfl h
    · push Not at h
      exact trans l a r
        (aux l a le_rfl h.1.le h.2.le (.inr le_rfl))
        (aux a r h.1.le h.2.le le_rfl (.inl le_rfl))


private def cap (F : ℝ → ℝ) (a b x : ℝ) := F (min b (max a x))

private theorem cap_step (F : ℝ → ℝ) {x y q a b : ℝ} (xq : x < q) (qy : q < y)
    (_ab : a ≤ b) (ha : a ≤ x ∨ y ≤ a) (hb : b ≤ x ∨ y ≤ b) :
    cap F a b y - cap F a b x = if a ≤ q ∧ q ≤ b then F y - F x else 0 := by
  unfold cap
  split
  · rw [show min b (max a y) = y by cash, show min b (max a x) = x by cash]
  · rename_i h
    have : q < a ∨ b < q := by simpa only [not_and_or,not_le] using h
    rw [show min b (max a y) = min b (max a x) by cash, sub_self]

private theorem cap_full (F : ℝ → ℝ) {l r a b : ℝ} (la : l ≤ a) (ab : a ≤ b) (br : b ≤ r) :
    cap F a b r - cap F a b l = F b - F a := by
  rw [cap, cap, show min b (max a r) = b by cash, show min b (max a l) = a by cash]


/-- Integrate bounds on pointwise coverage against monotone increments.
Closed intervals; lower bound uses an inner core. -/
private theorem finite {ι : Type} (S : Finset ι) (a b w : ι → ℝ) (F : ℝ → ℝ)
    (l c d r lo hi : ℝ) (lc : l ≤ c) (cd : c ≤ d) (dr : d ≤ r)
    (ok : ∀ i ∈ S, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ r ∧ 0 ≤ w i)
    (mono : ∀ x y, l ≤ x → x ≤ y → y ≤ r → F x ≤ F y)
    (low : ∀ q, c < q → q < d → lo ≤ ∑ i ∈ S with a i ≤ q ∧ q ≤ b i, w i)
    (high : ∀ q, l < q → q < r → (∑ i ∈ S with a i ≤ q ∧ q ≤ b i, w i) ≤ hi) :
    lo * (F d - F c) ≤ ∑ i ∈ S, w i * (F (b i) - F (a i)) ∧
    (∑ i ∈ S, w i * (F (b i) - F (a i))) ≤ hi * (F r - F l) := by
  let G (t : ℝ) := ∑ i ∈ S, w i * cap F (a i) (b i) t
  have gap (x y : ℝ) :
      G y - G x = ∑ i ∈ S, w i * (cap F (a i) (b i) y - cap F (a i) (b i) x) := by
    simp only [G, mul_sub, Finset.sum_sub_distrib]
  have full : G r - G l = ∑ i ∈ S, w i * (F (b i) - F (a i)) := by
    rw [gap]
    refine Finset.sum_congr rfl fun i h => ?_
    obtain ⟨la,ab,br,_⟩ := ok i h
    rw [cap_full F la ab br]
  rw [← full, ← cap_full F lc cd dr]
  refine cuts (fun x y =>
      lo * (cap F c d y - cap F c d x) ≤ G y - G x ∧
      G y - G x ≤ hi * (F y - F x)) (by simp) ?_
    (insert c (insert d (S.image a ∪ S.image b))) (by cash) ?_
  · intro x y z h k
    constructor <;> cash
  intro x y lx xy yr safe
  obtain ⟨q,xq,qy⟩ := exists_between xy
  have pos := sub_nonneg.mpr (mono x y lx xy.le yr)
  have step : G y - G x = (∑ i ∈ S with a i ≤ q ∧ q ≤ b i, w i) * (F y - F x) := by
    rw [gap, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i h => ?_
    rw [cap_step F xq qy (ok i h).2.1
      (safe (a i) (by simp; exact .inr (.inr (.inl ⟨i,h,rfl⟩))))
      (safe (b i) (by simp; exact .inr (.inr (.inr ⟨i,h,rfl⟩))))]
    split <;> simp
  have sc := safe c (by simp)
  have sd := safe d (by simp)
  rw [step, cap_step F xq qy cd sc sd]
  refine ⟨?_, mul_le_mul_of_nonneg_right (high q (by cash) (by cash)) pos⟩
  split
  · exact mul_le_mul_of_nonneg_right (low q (by cash) (by cash)) pos
  · rw [mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i h => (ok i (Finset.mem_filter.mp h).1).2.2.2) pos

abbrev fiber {I : NSA.Obj} (S : HFinset I) (a b : I → ℝˢ) (q : ℝˢ) : HFinset I :=
  HFinset.filter (opack fun i => truthData (a i ≤ q ∧ q ≤ b i)) S

theorem packed {A B : NSA.Obj} (f : A → B) (h : ∀ i, opack f i = f i) :
    IsInternal f := ⟨_,(funext h).symm⟩

theorem integrate {I : NSA.Obj.{0}} (S : HFinset I) (a b w : I → ℝˢ) (F : ℝˢ → ℝˢ)
    (l c d r lo hi : ℝˢ) (lc : l ≤ c) (cd : c ≤ d) (dr : d ≤ r)
    (ok : ∀ i ∈ S, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ r ∧ 0 ≤ w i)
    (mono : ∀ x y, l ≤ x → x ≤ y → y ≤ r → F x ≤ F y)
    (low : ∀ q, c < q → q < d → lo ≤ hsumOn (fiber S a b q) w)
    (high : ∀ q, l < q → q < r → hsumOn (fiber S a b q) w ≤ hi)
    (la : IsInternal a := by apply packed; standardize; exact fun _ => rfl) (lb : IsInternal b := by apply packed; standardize; exact fun _ => rfl)
    (lw : IsInternal w := by apply packed; standardize; exact fun _ => rfl) (lF : IsInternal F := by apply packed; standardize; exact fun _ => rfl) :
    let v := hsumOn S (fun i => w i * (F (b i) - F (a i)))
    lo * (F d - F c) ≤ v ∧ v ≤ hi * (F r - F l) := by
  obtain ⟨a,rfl⟩ := la
  obtain ⟨b,rfl⟩ := lb
  obtain ⟨w,rfl⟩ := lw
  obtain ⟨F,rfl⟩ := lF
  standardize with lc cd dr ok mono low high
  simp only [FMeasure.eval_count] at low high ⊢
  refine finite S a b w F l c d r lo hi lc cd dr ok mono ?_ ?_
  · intro q h k; convert low q h k
  · intro q h k; convert high q h k

end StencilCover
end OAI.NumberTheory.RankCircuits.Square
