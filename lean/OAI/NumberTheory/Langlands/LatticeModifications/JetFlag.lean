module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shaft
public import OAI.NumberTheory.Langlands.LatticeModifications.SnapSplit.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Icc
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal

/-!
# Jet flags: aperture windows and splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Crystal


variable {C₁ C₂ C₃ : Ac}
  [Abel C₁] [Abel C₂] [Abel C₃] {X : C₁} {Y : C₂} {Z : C₃}
  {a : Shutter X} {b : Shutter Y} {c : Shutter Z}
variable [EMeasured C₁] [EMeasured C₂] [EMeasured C₃]
  {d : ℕ}

/-- Graded jet flag, with all apertures and all window widths. -/
structure JetFlag (a : Shutter X) (d : ℕ) where
  u : ℝ
  shaft : ℝ → Shaft a
  mono {p p'} : p ≤ p' → ∀ h, (shaft p).win h ≤ (shaft p').win h
  rate {p : ℝ} : 0 < p → (shaft p).rate = u * (p ^ d / d.factorial)
  zero : 0 < d → (shaft 0).rate = 0

namespace JetFlag

variable (j : JetFlag a d)

/-- All nonnegative apertures; at d=0 only positive-aperture formula is prescribed. -/
abbrev cut (p h) := (j.shaft p).win h

lemma mono_cut {p p' h h'} (hp : p ≤ p') (hh : h ≤ h') : j.cut p h ≤ j.cut p' h' :=
  (j.mono hp _).trans ((j.shaft _).mono hh)

abbrev Tray (L h) := RankIcc (bot_le (a := j.cut L h))

def cup (L h p : ℝ) : j.Tray L h :=
  ⟨j.cut (min p L) h, bot_le, j.mono (min_le_right ..) h⟩

lemma rate' (hd : 0 < d) {p} (hp : 0 ≤ p) :
    (j.shaft p).rate = j.u * (p ^ d / d.factorial) := by
  rcases hp.eq_or_lt with rfl|hp
  · simp [j.zero hd, zero_pow hd.ne']
  · exact j.rate hp

def width (hd : 0 < d) (hu : 0 < j.u) {L h} (hL : 0 < L) (hh : 0 < h) :
    JetWidth d L h (j.Tray L h) where
  d_pos := hd
  L_pos := hL
  h_pos := hh
  u := j.u
  u_pos := hu
  J := j.cup L h
  mono _ _ e := j.mono (min_le_min e le_rfl) _
  top := RankIcc.ext (by simp [cup])
  lower_eq := RankIcc.ext (by
    rw [rankIcc_lower_bot]
    exact (j.shaft _).killed _)
  clip_eq {B t} hB hBL ht hth := by
    rw [rankIcc_clip, ← j.rate' hd hB]
    simpa [cup, min_eq_left hBL] using (j.shaft B).clip_eq ht hth

end JetFlag

namespace SnapSplit

variable (s : SnapSplit a b c) (x : JetFlag a d) (y : JetFlag b d) (z : JetFlag c d)

/-- Rectangle tests on jets. Separate cost (jet aperture) addition and
height (window width) addition. For height no cost addition is needed. -/
structure Jets : Prop where
  cost {p q r} : 0 ≤ p → 0 ≤ q → r ≤ p + q → ∀ h,
    s.Sees (x.cut p h) (y.cut q h) (z.cut r h)
  height {H K} : 0 ≤ H → 0 ≤ K → ∀ {L}, 0 < L →
    s.Sees (x.cut L H) (y.cut L K) (z.cut L (H+K))

lemma pull_inter {x : JetFlag a d} {L M h : ℝ} {u}
    (hh : 0 ≤ h) (xu : x.cut L M ≤ u) (ux : u ≤ x.cut L (h+M)) :
    (a.op M).pull ((a.op M).push u.val) ⊓ (x.cut L (h+M)).val = u.val := by
  have hf := congrArg Snapshot.val
    ((x.shaft L).film (le_add_of_nonneg_left (a := M) hh))
  rw [Snapshot.val_film] at hf
  rw [Mor.pull_push, sup_inf_assoc_of_le _ (Snapshot.val_le.mpr ux), inf_comm, hf,
    sup_eq_left.mpr (Snapshot.val_le.mpr xu)]

namespace Jets

variable {s x y z} (J : s.Jets x y z)
    {L h : ℝ}

lemma endpoint (hL : 0 < L) (hh : 0 ≤ h) (J : s.Jets x y z) :
    s.Sees (x.cut L h) ⊥ (z.cut L h) ∧
    s.Sees ⊥ (y.cut L h) (z.cut L h) := by
  have x0 : x.cut L 0 = ⊥ := by simpa using (x.shaft L).killed 0
  have y0 : y.cut L 0 = ⊥ := by simpa using (y.shaft L).killed 0
  exact ⟨by simpa [y0] using J.height hh le_rfl hL, by simpa [x0] using J.height le_rfl hh hL⟩

/-- Restrict rectangle tests to jets. -/
def tray (hL : 0 < L) (hh : 0 ≤ h) (J : s.Jets x y z) :
    RAM (x.Tray L h)ᵒᵈ (y.Tray L h)ᵒᵈ (z.Tray L h)ᵒᵈ :=
  s.ram.restrict
    ⟨fun u => (OrderDual.ofDual u).val.val, fun _ _ => rfl⟩
    ⟨fun u => (OrderDual.ofDual u).val.val, fun _ _ => rfl⟩
    ⟨fun u => (OrderDual.ofDual u).val.val, fun _ _ => rfl⟩
    (J.endpoint hL hh).1 (J.endpoint hL hh).2 (s.ram.top _ _)

include J

lemma partner (hd : 0 < d) (hx : 0 < x.u) (hy : 0 < y.u) (hz : 0 < z.u)
    (hL : 0 < L) (hh : 0 < h) :
    Partner (x.width hd hx hL hh) (y.width hd hy hL hh) (z.width hd hz hL hh)
      (J.tray hL hh.le) where
  cost {A B C} hA hB hC := by
    have hle : min C L ≤ min A L + min B L := by
      grind
    exact J.cost (le_min hA hL.le) (le_min hB hL.le) hle h
  shift {u v w m n} h0 hm hn := by
    change s.Sees (lower m u).val (lower n v).val (lower (m+n) w).val
    simp only [rankIcc_lower_bot]
    exact s.sees_lower hm hn h0

/-- Shift jet-window origins independently (sum at output).
For the backwards implication, balance first recovers enlarged inputs,
which we intersect with their windows. -/
lemma shift_iff {M N} (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 < L) (hh : 0 ≤ h)
    {u v w}
    (xu : x.cut L M ≤ u) (ux : u ≤ x.cut L (h+M))
    (yv : y.cut L N ≤ v) (vy : v ≤ y.cut L (h+N))
    (wz : w ≤ z.cut L (h+(M+N))) :
    s.Sees u v w ↔ s.Sees (lower M u) (lower N v) (lower (M+N) w) := by
  refine ⟨s.sees_lower hM hN, fun hs => ?_⟩
  unfold Sees at hs
  rw [Snapshot.val_lower, Snapshot.val_lower, Snapshot.val_lower, ← s.balance hM hN] at hs

  have left : s.Sees (x.cut L (h+M)) v w :=
    s.sees_mono (J.height (add_nonneg hh hM) hN hL) le_rfl yv (by rwa [add_assoc])
  have right : s.Sees u (y.cut L (h+N)) w :=
    s.sees_mono (J.height hM (add_nonneg hh hN) hL) xu le_rfl (by rwa [add_left_comm M])

  have partial_goal :
      s.Test u.val ((b.op N).pull ((b.op N).push v.val)) w.val := by
    rw [← pull_inter hh xu ux]
    exact s.ram.sup_left hs (s.ram.right left ((b.op N).gc.le_u_l v.val))
  unfold Sees
  rw [← pull_inter hh yv vy]
  exact s.ram.sup_right partial_goal right

end Jets
end SnapSplit

end OAI.NumberTheory.Langlands.LatticeModifications
