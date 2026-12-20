/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Thru

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (b : Bank k I)
variable [Soundness]

/-- New local cut after tightening. -/
def response (i : I) (L H : b.State) (Z : k.space.Sub) :=
  (k.enter (b.s i)).pass (b.run H Z) (L i).1

/-- Bid on the response. -/
def counter (i : I) (L H : b.State) (Z : k.space.Sub) :=
  k.bid (b.s i) (b.response i L H Z) (k.share (b.s i) Z (L i).2 (H i).2)

/-- Rebate while tightening. -/
def returnFee (i : I) (L H : b.State) (Z : k.space.Sub) :=
  k.rebate (b.s i) (b.run H Z) (L i).1

section
omit [Soundness]

@[legal] theorem legal_response : Legal b.response := by unfold response; legal
@[legal] theorem legal_counter : Legal b.counter := by unfold counter; legal
@[legal] theorem legal_returnFee : Legal b.returnFee := by unfold returnFee; legal

theorem return_nonneg (i L H Z) : 0 ≤ b.returnFee i L H Z := k.rebate_nonneg ..

end

variable {b} {i : I} {L H : b.State} {C : ℝˢ} {Z : k.space.Sub}

omit [Soundness] in
private theorem single {i : I} (a d : I → z.G.R) (h : ∀ j, j ≠ i → a j ≤ d j) :
    ∑ j, a j - ∑ j, d j ≤ a i - d i := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun j hj =>
    sub_nonpos.mpr (h j (Finset.ne_of_mem_erase hj)))

omit [Soundness] in
private theorem tolls (e : b.Change i L H) (Z) :
    ∑ j, b.toll (b.mask L) (b.run L Z) j - ∑ j, b.toll (b.mask H) (b.run H Z) j ≤
    b.toll (b.mask L) (b.run L Z) i - b.toll (b.mask H) (b.run H Z) i := by
  apply single; intro j ne
  unfold toll mask
  rw [e.same ne]
  exact Sub.leak_mono_left (k.project_mono (b.run_mono e.le le_rfl)) _

omit [Soundness] in
private theorem charges (e : b.Change i L H) (Z) :
    ∑ j, b.charge (b.mask L) Z j - ∑ j, b.charge (b.mask H) Z j =
    b.charge (b.mask L) Z i - b.charge (b.mask H) Z i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro j _ ne
  unfold charge mask; rw [e.same ne,sub_self]

/-- Effect of tightening card i on the potential. -/
theorem Change.counter (e : b.Change i L H) (r : k.Regular C Z)
    (l : b.Tuned L) (h : b.Tuned H) :
    ((k.body (b.s i) 0).d (L i).1 - b.counter i L H Z + b.returnFee i L H Z).val
    ≤ₐ[k.T.v] (b.pot L 0 Z - b.pot H 0 Z).val := by
  have gain := entry_gain (b.good i) (h.safe r) (l i).paid.safe (b.sub H Z) (e.le i).2
  dsimp only at gain
  rw [e.stop] at gain
  unfold pot income pay Bank.counter returnFee response
  have tim := tolls e Z
  have exp := congrArg (fun x => k.corr.c * x) (charges e Z)
  unfold toll at tim ⊢
  unfold charge at exp ⊢
  unfold mask at tim exp ⊢
  xrtrop -triggers (tier := 0) only [gain,tim,exp,(l i).bid]

theorem Change.safe (_e : b.Change i L H) (r : k.Regular C Z)
    (l : b.Tuned L) (h : b.Tuned H) :
    z.r.Mod ((k.skin (b.s i)).d (b.response i L H Z)) :=
  (k.enter_safe (b.good i) (h.safe r) (l i).paid.safe).2

theorem Change.counter_le (e : b.Change i L H) (r : k.Regular C Z)
    (l : b.Tuned L) (h : b.Tuned H) :
    b.counter i L H Z ≤ₐ[k.T.v] (k.body (b.s i) 0).d (b.response i L H Z) :=
  bid_upper (e.safe r l h) (share_still r.fixed (l i).quiet (h i).quiet)

theorem Change.value (e : b.Change i L H) (r : k.Regular C Z)
    (l : b.Tuned L) (h : b.Tuned H) (c) :
    ((k.body (b.s i) 0).d (L i).1 - (k.body (b.s i) 0).d (b.response i L H Z) -
      c * ((b.response i L H Z).dim - (L i).1.dim) + b.returnFee i L H Z).val
    ≤ₐ[k.T.v] (b.pot L c Z - b.pot H c Z).val := by
  have d := (k.enter (b.s i)).dim_stop_pass (b.run H Z) (L i).1
  rw [e.stop] at d
  have len : (b.response i L H Z).dim - (L i).1.dim =
      (b.run H Z).dim - (b.run L Z).dim := by unfold response; cash only [d]
  rw [len,b.pot_tilt L 0 c,b.pot_tilt H 0 c]
  xrtrop -triggers (tier := 0) only [e.counter r l h,e.counter_le r l h]

theorem pot_loss (r : k.Regular C Z) (l : b.Tuned L) (h : b.Tuned H) (le : L ≤ H) :
    k.f.Mod (max ((b.pot H 0 Z).val - (b.pot L 0 Z).val) 0) := by
  apply tunnel Finset.univ l h le (by simp)
    (fun J => k.f.Mod (max ((b.pot H 0 Z).val - (b.pot J 0 Z).val) 0)) (by xtrop only [])
  intro i _ A B a d e ih
  xrtrop only [ih,e.value r a d 0,(a i).paid,
    k.body_cap (b.good i) (b.response i A B Z),b.return_nonneg i A B Z]

variable {S : Finset I}

omit [Soundness] in
theorem pot_lower (r : k.Regular C Z) (b : Bank k I) :
    -(C * (k.debt Z).val) ≤ₐ[k.W.v] b.pot ⊤ 0 Z := by
  rw [pot_top]
  xrtrop -triggers only [r.baseline]

theorem pot_upper (r : k.Regular C Z) (h : b.Apart S) :
    b.pot (b.mute S) 0 Z ≤ₐ[k.W.v] (b.slope S C * (k.debt Z + b.total)).val := by
  have tuned := b.tuned_mute S
  have t := income_upper r h k.short_W (tuned.safe r)
  unfold pot debt
  rw [mask_mute,k.c_eq]
  xrtrop only [t,tuned.delta Z,b.slope_ok r.nonneg r.small S]

theorem pot_clean (r : k.Clean C Z) (s : b.Apart S) (off : b.Off S L) (l : b.Tuned L) :
    k.f.Mod (b.pot L 0 Z) := by
  xrtrop only [r.mod_debt,r.small,
    b.pot_lower r.toRegular, pot_loss r.toRegular l b.tuned_top le_top,
    pot_upper r.toRegular s,pot_loss r.toRegular (b.tuned_mute S) l off.lower,
    b.slope_ok r.nonneg r.small S,b.mod_total]

theorem Change.affordable (e : b.Change i L H) (r : k.Clean C Z)
    (s : b.Apart S) (off : b.Off S L) (l : b.Tuned L) (h : b.Tuned H) :
    k.f.Mod (b.counter i L H Z) ∧ k.Paid (b.s i) (b.response i L H Z) := by
  xrtrop only [e.counter r.toRegular l h, e.counter_le r.toRegular l h,
    (l i).paid,b.return_nonneg i L H Z,
    pot_clean r s off l, pot_clean r s (off.mono e.le) h,
    k.body_cap (b.good i) (b.response i L H Z)]

omit [Soundness] in
theorem Off.put (off : b.Off S L) (hi : i ∈ S) (g) : b.Off S (b.put i g L) := by
  intro j hj
  have ne : j ≠ i := by rintro rfl; contradiction
  rw [b.put_elsewhere ne,off hj]

/-- Through representation in any active slot with gate open. -/
theorem depict (r : k.Clean C Z) (s : b.Apart S) (off : b.Off S H) (h : b.Tuned H)
    (hi : i ∈ S) (top : H i = ⊤) :
    k.Depicts (b.s i) Z (b.see H Z i) := by
  let L := b.put i ⊥ H
  have low : L i = ⊥ := b.put_here ..
  have e : b.Change i L H := b.change_put bot_le
  have l : b.Tuned L := h.put (g := ⊥) (sound_bot (b.good i))
  have eq : b.response i L H Z = b.see H Z i := by
    rw [response, low]
    exact sup_bot_eq _
  rw [← eq]
  apply depicts_bid (b.good i) r.fixed (e.safe r.toRegular l h)
  have t := (e.affordable r s (off.put hi _) l h).1
  have cost : k.share (b.s i) Z (L i).2 (H i).2 = k.scan (b.s i) Z := by
    rw [low,top,share]
    change ⊥ ⊔ (_ ⊓ ⊤) = _
    simp
  rw [counter,cost] at t
  exact t

end OAI.NumberTheory.RankCircuits.SQ.Setup.Bank
