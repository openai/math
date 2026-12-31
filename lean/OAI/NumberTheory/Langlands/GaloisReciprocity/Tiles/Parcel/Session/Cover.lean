module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Roster
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Costs and audits for blankets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster]
open Scene Site Receiver Roster

abbrev fare := 1 + Climate.clipConst
variable {b : ∀ [Tick], Band} (hb : FieldOK b) (s : ∀ [Tick], Side)
include hb

omit [Site] [Receiver] [Roster] in
lemma ticket_mask (A : ∀ [Tick], Alphabet) (low : Often (temp N ^ 2 * bits A ≤ 1)) :
    Often (Ticket K fare ((L.slot s b).play (L.C.thermal A (temp N)))) := by
  pulse [hb.good,world.climate,low] with g h e
  refine (Coupon.climate _ h (book_ge K L.toMill g) cap_ge _).mono ?_
  apply add_le_add le_rfl
  apply mul_le_of_le_one_right Climate.clipConst_nonneg
  change dist (L.C.thermal _ _) 0 ^ 2 ≤ 1
  rw [← Climate.tag_refl, ← h.tag_zero (.refl _), h.dist_tag, sub_zero, mul_pow, sq_abs,
    ← bits, sq_sqrt (bits_nonneg A)]
  exact e

lemma ticket_button (j : ∀ [Tick], Fin P.count) : Often (Ticket K fare (P.button s b j)) :=
  ticket_mask hb s (P.Letter j) (prize_energy.imp fun h => h j)

lemma fund_button (j : ∀ [Tick], Fin P.count) : Funded K (P.button s b j) :=
  ⟨_,by pace [],ticket_button hb s j⟩

lemma fund_pad (a : ∀ [Tick], Tone D) : Funded K (P.pad a s b) :=
  (fund_note hb s a .whole).run P.port

lemma fund_monitor (a : ∀ [Tick], Tone D) (j : ∀ [Tick], Fin (P.count+1)) :
    Funded K (P.monitor a s b j) := by
  obtain ⟨c,m,g⟩ := fund_pad hb s a
  refine ⟨c+fare,by pace [m],?_⟩
  have l := ticket_mask hb s P.Mask mask_energy
  pulse [g,l] with g l
  suffices h : ∀ i, Ticket K (c+fare) (P.monitor a s b i) from h j
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [Panel.monitor_zero]
    exact (g.run _).add (l.run _)
  | succ i ih =>
    rw [Panel.monitor_step]
    exact ((ih.add (ih.run (pull (P.gate i)))).scale (s := 1/2) (by norm_num)).mono
      (by linarith)

omit hb

/-- Pair audited at the indicated step. -/
def bud [Tick] (a : Tone D) (s : Side) (b : Band) (i : Fin P.count) :=
  P.monitor a s b i.castSucc

def bud' [Tick] (a : Tone D) (s : Side) (b : Band) (i : Fin P.count) :=
  rename (P.gate i) (bud a s b i)

def Audit (u : ∀ [Tick], Lane) (a : ∀ [Tick], Tone D) : Prop :=
  ∀ i : ∀ [Tick], Fin P.count, Often (Check u (bud a u.s u.b i) (bud' a u.s u.b i))

include hb in
lemma funded_pair (a : ∀ [Tick], Tone D) (i : ∀ [Tick], Fin P.count) :
    Funded K (bud a s b i) ∧ Funded K (bud' a s b i) := by
  have h := fund_monitor hb s a i.castSucc
  exact ⟨h,h.run (pull (P.gate i))⟩

variable (j : ∀ [Tick], Row)

lemma Route.audit {p : ∀ [Tick], Nat.Primes} (r : Route p)
    (a : ∀ [Tick], Tone D) : Audit (boat .aux j j p).lane.flip a := by
  intro i
  have g := funded_pair (hi_ok .aux j) .high a i
  exact check_vast (s := .high) (t := .low) (b := hi .aux j) (c := lo j) (p := p)
    (r.back ..) g.1 g.2

open Finset

/-- An auxiliary shot from this row, for any fixed tone, with audits. -/
lemma audition (a : ∀ [Tick], Tone D) :
    ∃ (p : ∀ [Tick], Nat.Primes)
      (t : ∀ [Tick], Bool → Tone D) (f : ∀ [Tick], (boat .aux j j p).Tile → Bool),
      Station p ∧ Amity (boat .aux j j p) (fun _ => a) t f ∧ Audit (boat .aux j j p).lane a := by
  let list : ∀ [Tick], Fin P.count → Finset Nat.Primes := fun i =>
    blacklist atlas .high (hi .aux j) (bud a .low (lo j) i) (bud' a .low (lo j) i)
  have m : Moderate fuel (glim ↑(Fintype.card (Fin P.count))) := by
    simp only [Fintype.card_fin]
    exact (between.trans credit).subpower.moderate.trans count_mod
  have n : Pan.Null (univ.biUnion list) := by
    refine Pan.null_biUnion (f := list) m (fun i => ?_)
    have g := funded_pair (lo_ok j) .low a i
    exact null_blacklist world.works ((lo_ok _).bench .low) ((hi_ok ..).bench .high)
      (legal .aux j j) (fast .aux j j).left g.1 g.2
  obtain ⟨p,t,f,s,n,h⟩ := auxiliary j a n
  refine ⟨p,t,f,s,h,fun i => (n.and s.route).imp fun ⟨n,r⟩ => ?_⟩
  exact clean (s := .low) (t := .high) (b := lo j) (c := hi .aux j) r
    (fun h => n (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
