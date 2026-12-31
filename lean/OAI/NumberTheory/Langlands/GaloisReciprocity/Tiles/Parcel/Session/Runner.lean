module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Cast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Cover

/-!
# Trajectories: funding and sizes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers]
open Scene Site Receiver Roster Packet CastMembers

section
omit [Site] [Receiver] [Roster] [Packet] [CastMembers]
variable {y : ∀ [Tick], ℝ}

omit [Scene] in
lemma ink_limited : Limited (ink y) ↔ Limited (glim y) := by
  constructor <;> intro h <;> pace [h,ink_gap y,large]

omit [Scene] in
lemma ink_tiny : Infinitesimal (ink y) ↔ Infinitesimal (glim y) := by
  constructor <;> intro h <;> pace [h,ink_gap y,large]

lemma ink_negl : Negligible (glim k) (ink y) ↔ Negligible (glim k) (glim y) := by
  constructor <;> intro h <;> pace [h,ink_gap y,hk,kb,large]

end

abbrev stride [Tick] := Fin A.h
abbrev pass [Tick] (c : Band) (i : Segment) := (scan i c).scan

lemma gain_word : 0 ≤ glim A.gain := show 0 ≤ (glim ↑gain : HR) from by pace []

variable {b : ∀ [Tick], Band} (hb : FieldOK b)
include hb

lemma ticket_start : Often (Ticket K (1+K) (A.start b)) := by
  pulse [awake,hb.fits,cap_ok] with w g c
  exact (ticket (w.good.budgetCall g) g.toGood c).run _

lemma ticket_plain : Often (Ticket K (1+K) (A.plain b)) := by
  pulse [awake,hb.fits,cap_ok] with w g c
  exact (ticket (w.good.budgetPlain g) g.toGood c).run _

lemma fund_start : Funded K (A.start b) := ⟨_,by pace [],ticket_start hb⟩
lemma fund_plain : Funded K (A.plain b) := ⟨_,by pace [],ticket_plain hb⟩

lemma start_limited : Limited (gap (A.start b) 0) :=
  ink_limited.mpr (ticket_limited (ticket_start hb) (by pace []))

lemma final_tiny : Infinitesimal (gap (A.path b (Fin.last _)) 0) := by
  refine ink_tiny.mpr (chill.mono (leO_of_abs_le ?_))
  pulse [awake,hb.fits] with w g
  rw [abs_of_nonneg dist_nonneg]
  exact (w.final_bound g).trans (le_abs_self _)

variable (i : ∀ [Tick], Segment)

lemma hop_limited (j : ∀ [Tick], Fin (A.h+1)) :
    Limited (gap (hop (A.bare b i.castSucc) (A.click b i) j) 0) := by
  have f : Limited (glim (K * √(F / log J) + (K * √(F / log J) + dist (A.plain b) 0))) := by
    rw [glim_add,glim_add]
    exact chill.limited.add (chill.limited.add (ticket_limited (ticket_plain hb) (by pace [])))
  refine ink_limited.mpr (f.mono (leO_of_abs_le ?_))
  pulse [awake,hb.fits] with w g
  rw [abs_of_nonneg dist_nonneg]
  refine (w.bounded g i j).trans (le_trans ?_ (le_abs_self _))
  exact add_le_add le_rfl ((dist_triangle ..).trans
    (add_le_add ((dist_comm ..).trans_le (w.close g)) le_rfl))

lemma fund_bead : Funded K (A.bead b i) :=
  (fund_button hb .low (packet.pick i)).scale gain_word g_mod

lemma fund_click (j : ∀ [Tick], stride) : Funded K (A.click b i j) :=
  (fund_bead hb i).run (A.digitPort i j)

lemma fund_coin (a : ∀ [Tick], Tone D) : Funded K (A.coin b a) :=
  (fund_pad hb .low a).scale gain_word g_mod

lemma fund_lift (d : ∀ [Tick], V → ZMod (packet.ℓ i)) (a : ∀ [Tick], Tone D)
    (j : ∀ [Tick], stride) : Funded K (A.lift b d a j) :=
  ((fund_note hb .low a .whole).run (A.liftPort d j)).scale gain_word g_mod

lemma fund_pass (j : ∀ [Tick], stride) : Funded K (pass b i j) := by
  refine Funded.scale ?_ gain_word g_mod
  refine ⟨1+K,by pace [],?_⟩
  pulse [scan_ok i hb,hb.good,cap_ok] with g h c
  exact (ticket g h c).run (A.pickup j)

omit hb [Site] [Receiver] [Roster] [Packet] [CastMembers] in
private lemma size {C : ∀ [Tick], Alphabet}
    {y : ∀ [Tick], (L.slot .low b).Flag C} (c : ℝ)
    (q : Often (Ticket K (gain*c) y)) :
    gap y 0 ≼ₙ (glim ↑gain : HR) := by
  have h : 0 ≤ glim (dist y 0) := by pulse; exact dist_nonneg
  unfold gap
  have z : Huge (glim ↑gain : HR) := by unfold gain; pace [rough]
  pace [ticket_bound q,h,ink_gap (dist y 0),large,z]

lemma bead_size : gap (A.bead b i) 0 ≼ₙ (glim ↑gain : HR) :=
  size fare ((ticket_button hb .low (packet.pick i)).imp fun g =>
    g.scale (Nat.cast_nonneg _))

lemma coin_size (a : ∀ [Tick], Tone D) :
    gap (A.coin b a) 0 ≼ₙ (glim ↑gain : HR) :=
  size (4*(1+K)) ((ticket_note hb .low a .whole).imp fun g =>
    (g.run P.port).scale (Nat.cast_nonneg _))

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
