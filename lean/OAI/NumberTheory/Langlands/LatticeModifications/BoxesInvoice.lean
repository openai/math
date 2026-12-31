module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetFlag
public import OAI.NumberTheory.Langlands.Compat

/-!
# Jet invoices

A raw bill f covering width h: it must load the floor window
(of width cash) into the target floor. Gives maps on jets sitting
at aperture L through h. Interacts with splits via invoice compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


section one

variable {C : Ac} [Abel C] [EMeasured C] {X Y : C}
  {a : Shutter X} {b : Shutter Y}

namespace Snapshot

def pre (q : Snapshot a) (f : Mor X Y) (y : Snapshot b) : Snapshot a :=
  ⟨q.val ⊓ f.pull y.val, ((elen C).sb_mono inf_le_left).trans_lt q.lt⟩

lemma pre_le (q : Snapshot a) (f : Mor X Y) (y : Snapshot b) :
    q.pre f y ≤ q := val_le.mp inf_le_left

lemma gap_pre {q x : Snapshot a} (hx : x ≤ q)
    (f : Mor X Y) (y : Snapshot b) :
    gap x (q.pre f y) = gap (push b f x) y := by
  rw [gap_val, gap_val, val_push, (elen C).eGap_gc]
  congr 1
  suffices x.val.incl.pull (q.pre f y).val = x.val.incl.pull (f.pull y.val) by
    rw [Length.eGap, Length.eGap, Length.rk_eq_quot_ker, Length.rk_eq_quot_ker]
    simp only [Mor.ker_seq, Sb.ker_proj, this]
  rw [pre]
  dsimp
  have h : x.val.incl.pull q.val = ⊤ := top_le_iff.mp
    (Mor.push_le_iff.mp (by simpa using val_le.mpr hx))
  rw [Mor.pull_inf, h, top_inf_eq]

end Snapshot

open Snapshot

variable {d : ℕ}

/-- A bill loading the base for instruments at aperture L. -/
structure Invoice (x : JetFlag a d) (b : Shutter Y) (L : ℝ) where
  cash : ℝ
  cash_nonneg : 0 ≤ cash
  floor : Snapshot b
  bill : Mor X Y
  prices (u : Snapshot a) (t : ℝ) :
    push b bill (lower t u) = lower t (push b bill u)
  load : Snapshot.push b bill (x.cut L cash) ≤ floor

namespace Invoice

variable {d : ℕ} {x : JetFlag a d} {L h : ℝ} (i : Invoice x b L)

abbrev total (h) := x.cut L (h+i.cash)

def lift (u : x.Tray L h) : Snapshot a :=
  (i.total h).pre (a.op i.cash) u.val

/-- Push to the billed register. -/
def post (u : x.Tray L h) : Snapshot b :=
  push b i.bill (i.lift u) ⊔ i.floor

def fetch (h : ℝ) (v : Snapshot b) : Snapshot a :=
  (i.total h).pre i.bill v

lemma lower_total (hh : 0 ≤ h) :
    lower i.cash (i.total h) = x.cut L h :=
  (x.shaft L).lowers i.cash_nonneg hh

def read (hh : 0 ≤ h) (v : Snapshot b) : x.Tray L h :=
  ⟨lower i.cash (i.fetch h v), bot_le,
    (lower_mono _ (pre_le ..)).trans_eq (i.lower_total hh)⟩

lemma le_fetch (hh : 0 ≤ h) {v : Snapshot b} (hv : i.floor ≤ v) :
    x.cut L i.cash ≤ i.fetch h v :=
  val_le.mp (le_inf (val_le.mpr (x.mono_cut le_rfl (le_add_of_nonneg_left hh)))
    (i.bill.gc _ _ |>.mp (val_le.mpr (i.load.trans hv))))

lemma le_lift (hh : 0 ≤ h) (u : x.Tray L h) :
    x.cut L i.cash ≤ i.lift u :=
  val_le.mp (le_inf (val_le.mpr (x.mono_cut le_rfl (le_add_of_nonneg_left hh)))
    (Mor.push_le_iff.mp (by
      rw [← val_lower, (x.shaft L).killed, val_bot]
      exact bot_le)))

lemma lift_le (u : x.Tray L h) : i.lift u ≤ i.total h := pre_le ..

lemma fetch_le (v : Snapshot b) : i.fetch h v ≤ i.total h := pre_le ..

lemma lower_lift (hh : 0 ≤ h) (u : x.Tray L h) :
    lower i.cash (i.lift u) = u.val := by
  apply Snapshot.ext
  change (a.op i.cash).push ((i.total h).val ⊓ (a.op i.cash).pull _) = _
  rw [Mor.push_inf_pull, ← val_lower, i.lower_total hh]
  exact inf_eq_right.mpr u.upper

lemma lift_read (hh : 0 ≤ h) {v : Snapshot b} (hv : i.floor ≤ v) :
    i.lift (i.read hh v) = i.fetch h v := by
  apply Snapshot.ext
  exact (inf_comm ..).trans
    (SnapSplit.pull_inter hh (i.le_fetch hh hv) (i.fetch_le v))

lemma gap_lift (hh : 0 ≤ h) (u u' : x.Tray L h) :
    gap (i.lift u) (i.lift u') = gap u u' := by
  refine (gap_pre (i.lift_le u) _ u'.val).trans ?_
  rw [rankIcc_gap, ← i.lower_lift hh u]
  rfl

lemma gap_read (hh : 0 ≤ h) {v : Snapshot b} (hv : i.floor ≤ v)
    (u : x.Tray L h) : gap u (i.read hh v) = gap (i.post u) v := by
  rw [← i.gap_lift hh, i.lift_read hh hv, fetch, gap_pre (i.lift_le u), gap_eq, gap_eq, post,
    sup_assoc, sup_eq_right.mpr hv]

lemma le_read (hh : 0 ≤ h) {v : Snapshot b} (hv : i.floor ≤ v)
    {u : x.Tray L h} : u ≤ i.read hh v ↔ i.post u ≤ v := by
  rw [← gap_nonpos, i.gap_read hh hv, gap_nonpos]

lemma floor_le (u : x.Tray L h) : i.floor ≤ i.post u := le_sup_right

lemma gap_read_le (hh : 0 ≤ h) {v w : Snapshot b} (hv : i.floor ≤ v)
    (hw : i.floor ≤ w) : gap (i.read hh v) (i.read hh w) ≤ gap v w := by
  rw [i.gap_read hh hw]
  exact gap_mono_left ((i.le_read hh hv).mp le_rfl) _

lemma gap_post_le (hh : 0 ≤ h) (u u' : x.Tray L h) :
    gap (i.post u) (i.post u') ≤ gap u u' := by
  rw [← i.gap_read hh (i.floor_le u')]
  exact gap_anti_right ((i.le_read hh (i.floor_le u')).mpr le_rfl) _

lemma post_bot (hh : 0 ≤ h) : i.post (⊥ : x.Tray L h) = i.floor :=
  le_antisymm ((i.le_read hh le_rfl).mp bot_le) (i.floor_le _)

lemma post_mono (hh : 0 ≤ h) : Monotone (i.post (h := h)) :=
  fun _ u e => (i.le_read hh (i.floor_le u)).mp (e.trans ((i.le_read hh (i.floor_le u)).mpr le_rfl))

lemma read_mono (hh : 0 ≤ h) {v w : Snapshot b} (hv : i.floor ≤ v) (e : v ≤ w) :
    i.read hh v ≤ i.read hh w :=
  (i.le_read hh (hv.trans e)).mpr (le_trans ((i.le_read hh hv).mp le_rfl) e)

lemma post_sup (hh : 0 ≤ h) (u u' : x.Tray L h) :
    i.post (u ⊔ u') = i.post u ⊔ i.post u' := by
  refine le_antisymm ?_ (sup_le (i.post_mono hh le_sup_left) (i.post_mono hh le_sup_right))
  rw [← i.le_read hh ((i.floor_le u).trans le_sup_left), sup_le_iff,
      i.le_read hh ((i.floor_le u).trans le_sup_left), i.le_read hh ((i.floor_le u).trans le_sup_left)]
  exact ⟨le_sup_left, le_sup_right⟩

lemma post_lift (hh : 0 ≤ h) (u : x.Tray L h) {q : Snapshot a}
    (hq : q ≤ i.total h) (hu : lower i.cash q = u.val) :
    i.post u = push b i.bill q ⊔ i.floor := by
  have hl : i.lift u = q ⊔ x.cut L i.cash := by
    apply Snapshot.ext
    have hf := congrArg Snapshot.val
      ((x.shaft L).film (le_add_of_nonneg_left (a := i.cash) hh))
    rw [val_film] at hf
    simp only [lift, pre, val_sup]
    rw [← hu, val_lower, Mor.pull_push, inf_comm,
      sup_inf_assoc_of_le _ (val_le.mpr hq), inf_comm, hf]
  rw [post, hl]
  apply Snapshot.ext
  simp only [val_sup, val_push, Mor.push_sup, sup_assoc]
  erw [sup_eq_right.mpr (val_le.mpr i.load)]

lemma post_lower (hh : 0 ≤ h) (u : x.Tray L h) (t : ℝ) :
    i.post (lower t u) = lower t (i.post u) ⊔ i.floor := by
  have e : lower i.cash (lower t (i.lift u)) = (lower t u).val := by
    rw [rankIcc_lower_bot]
    rcases le_total t 0 with ht|ht
    · rw [lower_nonpos ht, lower_nonpos ht, i.lower_lift hh]
    · rw [← lower_add i.cash_nonneg ht, add_comm, lower_add ht i.cash_nonneg, i.lower_lift hh]
  rw [i.post_lift hh _ ((lower_le ..).trans (i.lift_le u)) e, i.prices, post, lower_sup,
    sup_assoc, sup_eq_right.mpr (lower_le ..)]

lemma post_cup (hh : 0 ≤ h) {p : ℝ} (hp : p ≤ L) :
    i.post (x.cup L h p) = push b i.bill (x.cut p (h+i.cash)) ⊔ i.floor := by
  apply i.post_lift hh _ ((x.mono hp _) : x.cut p (h+i.cash) ≤ i.total h)
  simpa [JetFlag.cup, min_eq_left hp] using (x.shaft p).lowers i.cash_nonneg hh

lemma post_inf_read (hh : 0 ≤ h) (u : x.Tray L h) {v : Snapshot b} (hv : i.floor ≤ v) :
    i.post (u ⊓ i.read hh v) = i.post u ⊓ v := by
  have e : i.post (u ⊓ i.read hh v) ≤ i.post u :=
    i.post_mono hh inf_le_left
  have w := i.gap_post_le hh u (u ⊓ i.read hh v)
  rw [gap, inf_eq_right.mpr e, gap, inf_eq_right.mpr inf_le_left, ← gap, i.gap_read hh hv,
    gap] at w
  have l := le_inf e ((i.le_read hh hv).mp inf_le_right)
  refine le_antisymm l (gap_nonpos.mp ?_)
  rw [gap, inf_eq_right.mpr l]
  exact sub_nonpos.mpr ((sub_le_sub_iff_left _).mp w)

lemma post_reflect (hh : 0 ≤ h) {u : x.Tray L h}
    (full : gap u ⊥ ≤ gap (i.post u) i.floor)
    {p q : x.Tray L h} (hp : p ≤ u) (hq : q ≤ u) (e : i.post p ≤ i.post q) : p ≤ q := by
  have g : gap u ⊥ ≤ gap u (p ⊔ q) + gap q ⊥ := by
    rw [← i.post_bot hh] at full
    refine full.trans ((gap_triangle _ (i.post (p ⊔ q)) _).trans
      (add_le_add (i.gap_post_le hh _ _) ?_))
    rw [i.post_sup hh, sup_eq_right.mpr e]
    exact i.gap_post_le hh _ _
  apply gap_nonpos.mp
  rw [gap_eq]
  rw [gap, inf_bot_eq, gap, inf_eq_right.mpr (sup_le hp hq), gap, inf_bot_eq] at g
  linarith

/-- If posting preserves rank through aperture A, the corresponding
cap commutes with lowering on pulled-back subobjects. -/
lemma lower_inf_read (hh : 0 ≤ h) {u : x.Tray L h}
    (full : gap u ⊥ ≤ gap (i.post u) i.floor)
    {v : Snapshot b} (hv : i.floor ≤ v) (cover : v ≤ i.post u)
    (t : ℝ) :
    lower t (u ⊓ i.read hh v) = u ⊓ lower t (i.read hh v) := by
  have e : lower t (u ⊓ i.read hh v) ≤ u := (lower_le ..).trans inf_le_left
  refine le_antisymm (le_inf e (lower_mono _ inf_le_right)) ?_
  have f : i.post (u ⊓ lower t (i.read hh v)) ≤ i.post (lower t (u ⊓ i.read hh v)) :=
    (i.post_mono hh inf_le_right).trans (by
      rw [i.post_lower hh, i.post_lower hh, i.post_inf_read hh _ hv, inf_eq_right.mpr cover]
      exact sup_le_sup (lower_mono _ ((i.le_read hh hv).mp le_rfl)) le_rfl)
  exact i.post_reflect hh full inf_le_left e f

end Invoice
end one

namespace Invoice


variable {C₁ C₂ C₃ : Ac}
  [Abel C₁] [Abel C₂] [Abel C₃] {X : C₁} {Y : C₂} {Z : C₃}
  {a : Shutter X} {b : Shutter Y} {c : Shutter Z}
variable [EMeasured C₁] [EMeasured C₂] [EMeasured C₃]
  {X' : C₁} {Y' : C₂} {Z' : C₃}
  {a' : Shutter X'} {b' : Shutter Y'} {c' : Shutter Z'}
  {d : ℕ} {x : JetFlag a d} {y : JetFlag b d} {z : JetFlag c d} {L h : ℝ}

/-- Multiplicative system of bills. -/
structure Together (s : SnapSplit a b c) (r : SnapSplit a' b' c')
    (i : Invoice x a' L) (j : Invoice y b' L) (k : Invoice z c' L) : Prop where
  cash : k.cash = i.cash + j.cash
  compat : r.ram.Compat s.ram i.bill.pull j.bill.pull k.bill.push

variable {s : SnapSplit a b c} {r : SnapSplit a' b' c'}
    {i : Invoice x a' L} {j : Invoice y b' L} {k : Invoice z c' L}

lemma Together.match_post (H : Together s r i j k) (J : s.Jets x y z) (hL : 0 < L) (hh : 0 ≤ h)
    {v w} (hv : i.floor ≤ v) (hw : j.floor ≤ w) (hfee : r.Sees v w k.floor)
    (u : z.Tray L h) :
    (J.tray hL hh).rel (i.read hh v) (j.read hh w) u ↔ r.Sees v w (k.post u) := by
  have hu : k.lift u ≤ z.cut L (h + (i.cash + j.cash)) :=
    (congrArg (fun a => z.cut L (h+a)) H.cash) ▸ k.lift_le u
  have e : (J.tray hL hh).rel (i.read hh v) (j.read hh w) u ↔
      s.Sees (i.fetch h v) (j.fetch h w) (k.lift u) := by
    rw [J.shift_iff i.cash_nonneg j.cash_nonneg hL hh (i.le_fetch hh hv) (i.fetch_le v)
      (j.le_fetch hh hw) (j.fetch_le w) hu, ← H.cash, k.lower_lift hh]
    rfl
  rw [e]
  have nat : s.Test (i.bill.pull v.val) (j.bill.pull w.val) (k.lift u).val ↔
      r.Sees v w (k.post u) :=
    (H.compat ..).trans
      ⟨fun h0 => r.ram.inf h0 hfee, fun h0 => r.ram.out h0 inf_le_left⟩
  rw [← nat]
  have left : s.Sees (i.total h) (j.fetch h w) (k.lift u) :=
    s.sees_mono (J.height (add_nonneg hh i.cash_nonneg) j.cash_nonneg hL)
      le_rfl (j.le_fetch hh hw) (by rw [add_assoc]; exact hu)
  have right : s.Sees (i.fetch h v) (j.total h) (k.lift u) :=
    s.sees_mono (J.height i.cash_nonneg (add_nonneg hh j.cash_nonneg) hL)
      (i.le_fetch hh hv) le_rfl (by rw [add_left_comm]; exact hu)
  have hx : (i.fetch h v).val ≤ i.bill.pull v.val := inf_le_right
  have hy : (j.fetch h w).val ≤ j.bill.pull w.val := inf_le_right
  exact ⟨fun h0 => s.ram.mono h0 hx hy le_rfl, fun h0 =>
    s.ram.sup_left left (s.ram.sup_right (s.ram.left right hx) h0)⟩

lemma Together.pull (H : Together s r i j k) (J : s.Jets x y z) (hL : 0 < L) (hh : 0 ≤ h)
    {v w u} (hv : i.floor ≤ v) (hw : j.floor ≤ w) (hu : k.floor ≤ u) (hr : r.Sees v w u) :
    (J.tray hL hh).rel (i.read hh v) (j.read hh w) (k.read hh u) :=
  (H.match_post J hL hh hv hw (r.sees_mono hr le_rfl le_rfl hu) _).mpr
    (r.sees_mono hr le_rfl le_rfl ((k.le_read hh hu).mp le_rfl))

end Invoice

end OAI.NumberTheory.Langlands.LatticeModifications
