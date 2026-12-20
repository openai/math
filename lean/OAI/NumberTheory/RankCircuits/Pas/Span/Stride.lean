/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.VF.Arrival

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq Square Igneous VF

variable {H T : Slot}

@[trop_unfold] def Barlet (T H : Slot) :=
  T.RadSub H ∧ lowWidth / 2 ≤ T.ell ∧ T.ell ≤ 2 * lowWidth

/-- Reciprocal fraction. -/
@[trop_unfold] def spanFrac (T H : Slot) := T.nu / H.nu


variable {G : Scale}

/-- Elementary maximum device. -/
private lemma stride {f : ℝˢ → G.R} (lf : Legal f)
    {a b w : ℝˢ} (w0 : 0 < w) (aw : a+w ≤ b) (ab : f a ≤ f b)
    {n : ℕˢ} [Testable (HFin n)] (n0 : 0 < n) (far : b-a ≤ n*w) :
    ∃ l r : ℝˢ, a ≤ l ∧ r ≤ b ∧ w ≤ r-l ∧ r-l ≤ 2*w ∧ f l ≤ f r := by
  let g (i : HFin n) := max (a+w) (b - hval i * w)
  obtain ⟨i0,e0⟩ : ∃ i, g i = b := by
    unfold g; standardize with n0 aw
    exact ⟨⟨0,n0⟩, by simp [aw]⟩
  have : Nonempty (HFin n) := ⟨i0⟩
  obtain ⟨i,m⟩ := (show Legal (fun i => f (g i)) by unfold g; legal).exists_max
  have ar : a+w ≤ g i := le_max_left ..
  have rb : g i ≤ b := by
    unfold g; standardize with aw w0; exact max_le aw (sub_le_self _ (by positivity))
  by_cases c : g i ≤ a+2*w
  · exact ⟨a,g i,le_rfl,rb,by linarith,by linarith,ab.trans (e0 ▸ m i0)⟩
  obtain ⟨j,e⟩ : ∃ j, g j = g i - w := by
    push Not at c; unfold g at c ⊢
    standardize with c w0 far
    push_cast at c
    rcases lt_max_iff.mp c with h|h; · linarith
    rw [max_eq_right (by linarith : a+w ≤ b-↑i.val*w)]
    have ll : i.val+1 < n := by
      have : (i.val:ℝ)+1 < n := lt_of_mul_lt_mul_right (by linarith) w0.le
      exact_mod_cast this
    exact ⟨⟨_,ll⟩, by simp; rw [max_eq_right (by linarith)]; ring⟩
  exact ⟨g j,g i,by linarith,rb,by linarith,by linarith,m j⟩


private lemma strideBar {f : ℝˢ → G.R} (lf : Legal f)
    (hs : H.Good gS) (ab : f H.a ≤ f H.b) :
    ∃ T, Barlet T H ∧ f T.a ≤ f T.b := by
  have bw := H.rel_width
  have wp : 0 < H.a * lowWidth := by trop only
  obtain ⟨l,r,al,rb,x,y,m⟩ := stride lf wp (by trop) ab
    (show 0 < horizonN from horizonN_gt 0) (by change _ ≤ horizonH * _; trop)
  have lt : l < r := sub_pos.mp (wp.trans_le x)
  have c : H.Cell l r := ⟨al,lt.le,rb⟩
  refine ⟨_,⟨Slot.RadSub.trim H l r, ?_⟩,by rwa [(c.trim lt).1,(c.trim lt).2]⟩
  have h := (H.trim l r).rel_width
  rw [(c.trim lt).1,(c.trim lt).2] at h
  constructor
  · apply le_of_mul_le_mul_right _ (H.a_pos.trans_le (al.trans lt.le))
    calc
      _ ≤ lowWidth / 2 * (2 * H.a) := mul_le_mul_of_nonneg_left (rb.trans H.b_le) (by trop only)
      _ = H.a * lowWidth := by ring
      _ ≤ _ := (x.trans h.2).trans (mul_comm ..).le
  · exact le_of_mul_le_mul_left
      (((mul_le_mul_of_nonneg_right al (Slot.ell_pos _).le).trans h.1).trans
      (y.trans (mul_left_comm ..).le)) H.a_pos

lemma seek_bar {f : ℝˢ → G.R} (lf : Legal f) (hs : H.Good gS) :
    ∃ T, Barlet T H ∧ G.res (spanFrac T H) * (f H.b - f H.a) ≤ f T.b - f T.a := by
  have n := H.nu_pos
  have m x : G.Mod (H.nuOn H.a x / H.nu) := by trop only [n]
  let g x := f x - G.res' _ (m x) * (f H.b - f H.a)
  obtain ⟨T,b,h⟩ := strideBar (f:=g) (by unfold g; legal) hs (by
    unfold g Scale.res'
    rw [H.nuOn_self,zero_div,H.nuOn_full,div_self n.ne',Scale.res_zero,Scale.res_one]
    exact le_of_eq (by ring))
  refine ⟨T,b,?_⟩
  unfold g Scale.res' at h
  have e : spanFrac T H = H.nuOn H.a T.b / H.nu - H.nuOn H.a T.a / H.nu := by
    rw [spanFrac,← b.1.nuOn,← H.nuOn_add H.a T.a T.b]
    ring
  rw [e,Scale.res_sub (m _) (m _)]
  linarith only [h]

lemma Barlet.reprint {H' : Slot} (b : Barlet T H) (i : H.I = H'.I) :
    ∃ T', Barlet T' H' ∧ T.I = T'.I := by
  have le := ((Slot.le_def ..).mp b.1.le).1
  rw [i] at le
  let K := Slot.mk T.I H'.t H'.t_pos T.b_le
  have j : K.I = T.I := Slot.I_mk ..
  have t : K.t = H'.t := Slot.t_mk ..
  rw [← j,HB.subset] at le
  exact ⟨K, ⟨⟨le.1,le.2,t⟩,
    (show K.ell = T.ell from congrArg HB.ell j) ▸ b.2⟩, j.symm⟩


lemma spanFrac_eq {T' H' : Slot} (b : T.RadSub H) (b' : T'.RadSub H')
    (i : H.I = H'.I) (t : T.I = T'.I) :
    spanFrac T H = spanFrac T' H' := by
  simp only [spanFrac,Slot.nu,Slot.a,Slot.b,i,t,b.t,b'.t]
  rw [mul_div_mul_left _ _ H.t_pos.ne',mul_div_mul_left _ _ H'.t_pos.ne']
