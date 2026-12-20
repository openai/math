module

public import OAI.NumberTheory.RankCircuits.Freeze.Reef
public import OAI.NumberTheory.RankCircuits.Freeze.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Reef

private theorem expand (X : V.Pt) (T : V.Aut) (k : ℕ) :
    ∃ Z : V.Pt, Z.tr - X.tr ≤ k * (T X).owe X 0 ∧ ∀ i ≤ k, (T^i) X ≤ Z := by
  induction k with
  | zero => exact ⟨X,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨Z,p,h⟩ := ih
    refine ⟨X ⊔ T Z, ?_, ?_⟩
    · have le : T X ≤ T Z := by simpa using h 0 (Nat.zero_le k)
      have r := X.owe_antitone _ _ le 0
      have e := X.owe_neg (T X) 0
      rw [neg_zero,T.tr] at e
      rw [Pt.owe_eq] at r
      rw [Nat.cast_succ,add_mul]
      simp at r
      linarith
    · rintro (_|i) h'
      · simp
      rw [pow_succ',Obj.Iso.mul_apply]
      exact le_sup_of_le_right ((T.le_iff ..).mpr (h i (by omega)))

private theorem erode (X : V.Pt) (T : V.Aut) :
    ∃ W : V.Pt, X.owe W 0 = (T X).owe X 0 ∧ ∀ i ≤ 1, (T^i) W ≤ X := by
  let Y := T⁻¹ X
  refine ⟨X ⊓ Y, ?_, ?_⟩
  · have e : X.owe (X ⊓ Y) 0 = X.owe Y 0 := by flat X Y; cash
    simpa [Y] using e.trans (T.owe X Y 0).symm
  · intro i h
    interval_cases i
    · simp
    · simp [T.map_inf,Y]

variable (R : Reef E V) (X : V.Pt) {k : ℕ} {a b c d u v : Wave E} {δ : g.R}

private theorem arm (ha : Buoy a)
    {W Z : V.Pt} (h : (R.act a) W ≤ Z) :
    R.thru a W Z = 0 := by
  rw [R.cost ha, Pt.owe_eq_zero, Pt.shift_zero]
  exact h

private theorem flank (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d)
    (h : R.Calm X δ) {W Z : V.Pt}
    (hw : ∀ i ≤ 1, ((R.act b)^i) W ≤ X) (hz : ∀ i ≤ k, ((R.act a)^i) X ≤ Z)
    (m : Recto k) {x} (hx : Light x) :
    R.thru (foam x * paper k a b c d (std m)) W Z ≤
      δ + (k * R.splash X c + R.splash X d) := by
  rcases m with ⟨⟨⟨i,hi⟩, ⟨j,hj⟩⟩, ⟨⟨r,hr⟩, ⟨s,hs⟩⟩⟩
  rw [paper_eq]
  change R.thru (foam x * ((a^i * b^j) * (c^r * d^s))) W Z ≤ _
  let m := c^r * d^s
  let e := foam x * m
  rw [show foam x * ((a^i * b^j) * m) = a^i * (e * b^j) by unfold e; ac_rfl]
  have mB : Buoy m := (hc.pow _).mul (hd.pow _)
  have eT : Thin e := (Thin.salt hx).mul mB.thin
  have aB := ha.pow i
  have bB := hb.pow j
  apply (R.comp aB.thin (eT.mul bB.thin) W X Z).trans
  rw [R.arm aB (by rw [R.pow ha]; exact hz i (by omega)), add_zero]
  apply (R.comp eT bB.thin W X X).trans
  rw [R.arm bB (by rw [R.pow hb]; exact hw j (by omega)), zero_add]
  apply (R.comp (.salt hx) mB.thin X X X).trans
  rw [add_comm, R.thru_self X mB]
  refine add_le_add (h x hx) ((R.splash_mul X (hc.pow r) (hd.pow s)).trans ?_)
  apply add_le_add ((R.splash_pow X hc r).trans _) ((R.splash_pow X hd s).trans _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hr) (R.splash_nonneg ..)
  · exact mul_le_of_le_one_left (R.splash_nonneg ..) (by exact_mod_cast Nat.le_of_lt_succ hs)

private theorem side (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d)
    (h : R.Calm X δ) {Z : V.Pt} (hz : ∀ i ≤ k, ((R.act a)^i) X ≤ Z)
    {f : Recto k → (field E).K} (hf : ∀ i, Light (f i))
    (bf : Buoy (ink (fun i => paper k a b c d (std i)) f)) :
    (R.act (ink (fun i => paper k a b c d (std i)) f) X).owe Z 0 ≤
      R.splash X b + Fintype.card (Recto k) *
        (δ + (k * R.splash X c + R.splash X d)) := by
  obtain ⟨W,p,hw⟩ := erode X (R.act b)
  rw [← R.cost bf, ← mul_one (ink _ _)]
  apply (R.comp bf.thin .one X W Z).trans
  rw [R.cost .one,R.one,Obj.Iso.one_apply,p,splash_eq]
  refine add_le_add le_rfl ((R.thru_sum W (fun i => (Thin.salt (hf i)).mul
    (paper_buoy ha hb hc hd i).thin) _ Z).trans ?_)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => R.flank X ha hb hc hd h hw hz i (hf i))

private theorem spray_bound (u v : Wave E) (Z : V.Pt) :
    R.spray X u v ≤ Z.tr-X.tr +
      ((R.act u X).owe Z 0 + (R.act v X).owe Z 0) := by
  have t := Pt.owe_triangle (R.act u X) Z (R.act v X) 0 0
  have e := Z.owe_neg (R.act v X) 0
  rw [Obj.Iso.tr,neg_zero] at e
  rw [zero_add] at t
  unfold spray; linarith

theorem cut_bound (ha : Buoy a) (hb : Buoy b) (hc : Buoy c) (hd : Buoy d)
    (h : R.Calm X δ) (hu : Buoy u) (hv : Buoy v) (cut : Cut k a b c d u v) :
    R.spray X u v ≤ k * R.splash X a + 2 *
      (R.splash X b + Fintype.card (Recto k) *
        (δ + (k * R.splash X c + R.splash X d))) := by
  obtain ⟨f,g,hf,hg,bf,bg,e⟩ := cut.dealt.print hu hv
    (fun i => (paper_buoy ha hb hc hd i).thin)
  obtain ⟨Z,p,hz⟩ := expand X (R.act a) k
  rw [← R.splash_eq] at p
  rw [R.replace X hu hv bf bg e,two_mul]
  exact (R.spray_bound X _ _ Z).trans (add_le_add p (add_le_add
    (R.side X ha hb hc hd h hz hg bg)
    (R.side X ha hb hc hd h hz hf bf)))

theorem cut_bound_unary (ha : Buoy a) (hb : Buoy b)
    (h : R.Calm X δ) (hu : Buoy u) (hv : Buoy v) (cut : Cut k a b 1 1 u v) :
    R.spray X u v ≤ k * R.splash X a + 2 *
      (R.splash X b + Fintype.card (Recto k) * δ) := by
  simpa [splash_one] using R.cut_bound X ha hb .one .one h hu hv cut

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
