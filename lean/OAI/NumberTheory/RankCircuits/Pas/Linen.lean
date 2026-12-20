/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Loft
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Parcel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S : NSA.Obj.{0}} [HIdx S]

local notation "ρ" => G.res (Q 1000000)

/-- Basic spectator parking assumptions on a flag. -/
structure Linen (b : Board S V) (Y : V.Flag) : Prop extends Loft Y where
  fueled : b.Fueled
  log : PackLog ρ S
  seat : ∀ ⦃P⦄, LoadsMat P → Bye Y (b.seat P)


variable {b : Board S V} {Y : V.Flag}

lemma Linen.wrapped (h : Linen b Y) :
    Wrapped ρ b Y.unitPt where
  log := h.log
  covers := h.fueled.toCovers.slim
  bound := ⟨_, by rtrop only [h.le], h.box.unitPt (by trop only [h.le])⟩
  quiet _ hp := h.seat (by trop only [hp])

lemma Linen.shift (h : Linen b Y) {m : ℕˢ} {x : HP S (HFin m)}
    (hv : Vol m) {k} (hk : LoadsRaw k) (hf : hpFree x k) :
    Mist ρ (b.shift x k • Y) Y := by
  apply Bye.mist h.toLoft
  rw [h.fueled.shift_seat_of_free hv hk hf]
  exact h.seat (hv.shift x hk)

end OAI.NumberTheory.RankCircuits.Pas
