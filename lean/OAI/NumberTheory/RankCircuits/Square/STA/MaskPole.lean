/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Booking
public import OAI.NumberTheory.RankCircuits.Square.STA.Transfer
public import OAI.NumberTheory.RankCircuits.Square.WC.BudgetShrink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

variable {A : z.branch}

/-- Branch flies compatibly with modes at all retained primes. -/
def Route (s : Slot) (M N : Swatch) (A : z.branch) : Prop :=
  ∀ p, z.Has p → z.FliesB s p (M p) (N p) A

variable {z}

theorem Route.twist (h : z.Route s M N A) (p e) :
    z.Route s (M.twist p e) (N.twist p e) A := by
  intro q hq
  rw [Swatch.twist_at,Swatch.twist_at]; split
  · exact z.twist_flies (h q hq) e
  · exact h q hq

theorem OkB.route_sep (h : z.OkB A) (s : Slot) : z.Route s .sep .sep A :=
  fun p _ => z.flies_sep (h.okLocal p) le_rfl (by simp [Mode.IsSep]) le_rfl s

theorem OkB.route_sep_from (h : z.OkB A) (s : Slot) : z.Route s .canon .sep A :=
  fun p hp => z.flies_from_sub (OkB.route_sep (z:=z) h s p hp) (z.under_sep s p hp)


variable (z)

/-- Target mode loosened by the local prime factors of the common booking multiplier. -/
def advance (M : Swatch) : Swatch where
  atP p := (M p).twist (-z.booking)

theorem worn_advance (hm : z.Worn M) : z.Worn (z.advance M) :=
  fun p hp => (hm p hp).twist (by trop)

/-- Volume effect of all twists at once. -/
theorem index_advance (hs : z.Live s) (hm : z.Worn M) :
    ((z.index s (z.advance M) - z.index s M : z.G.R) : ℝˢ) =ₐ[z.G.v] s.nu * z.credit := by
  rw [Params.credit_eq,index,index,← Scale.sumOn_sub (G := z.G) z.primes]
  · unfold hsumOn
    rw [← heval_mul]
    · have u (p) (hp : z.Has p) :
          s.nu * z.fare p z.booking =ₐ[z.G.v]
            ((z.cost s p ((z.advance M) p) - z.cost s p (M p) : z.G.R) : ℝˢ) := by
        change _ =ₐ[_] ((z.cost _ _ ((M p).twist (-z.booking)) - _ : z.G.R) : ℝˢ)
        rw [z.cost_twist hs hp (hm p hp) (by trop)]
        rw [show z.fare p (-z.booking) * s.nu = -(s.nu * z.fare p z.booking) from by
          standardize; push_cast; ring]
        rtrop
      exact (Scale.sumOn_approx z.primes (by legal) u).symm
    · legal
  all_goals legal

variable {z}

namespace Ticket

variable {i : ℕˢ} (a : z.Ticket s x i) (b : z.Ticket s y i)

/-- Volume at the common loosened target. -/
private theorem advance_vol :
    (b.deck (z.advance (z.untwist i .canon))).vol =ₐ[z.r.v]
      b.rent + y*s.nu + z.credit*s.nu := by
  have hm := z.worn_canon.untwist b.seat
  have e := b.shift (z.worn_advance hm) hm
  rw [← base,← b.rent_add] at e
  rw [mul_comm z.credit]
  rtrop [z.gaps,b.wide,b.live,z.index_advance b.live hm]

/-- Straight bound on the booked branch. Cost includes target width correction. -/
private theorem booked_pole (hd : z.Dyad s) (ha : z.OkB A) (hc : z.CheapB A)
    (hw : x + z.htB A + z.credit ≤ₐ[z.sharp.v] y) :
    (a.deck (z.untwist i .canon)).Budget z.r (b.deck (z.untwist i .canon))
      ((z.ver s z.bank).comp (z.br s A)) (y*s.nu + z.K0*s.self - b.base) := by
  have cv : z.CheapB (z.vert z.bank) := by simpa using z.bank_cheap
  have cb : z.CheapB (z.booked A) := by
    change z.CheapB (z.vert z.bank * A)
    trop
  rw [ver, ← z.br_mul a.live cv hc]
  change (a.deck _).Budget _ _ (z.br s (z.booked A)) _
  have h : ((a.deck (z.untwist i .canon)).pole (b.deck (z.untwist i .canon))
      (z.br s (z.booked A)) + b.base : z.G.R) ≤ₐ[z.h.v] z.height (z.MM s x y (z.booked A)) := by
    rw [← a.pull_MM b cb]
    exact a.straight.pole_le b.straight _ _
  constructor
  · exact le_rfl
  rtrop [z.ht_MM a.live a.wide b.wide hd ha hw]


/-- Transfer the booked bound back, using the volume difference. -/
theorem dyad_pole (hd : z.Dyad s) (ha : z.OkB A) (hc : z.CheapB A)
    (hw : x + z.htB A ≤ₐ[z.sharp.v] y) :
    (a.deck (z.untwist i .canon)).Budget z.r
      (b.deck (z.advance (z.untwist i .canon))) (z.br s A) (z.tax s) := by
  have c : z.Ticket s (y + z.credit) i := ⟨a.live, by trop [b.wide],a.seat⟩
  have hm := z.worn_canon.untwist b.seat
  have g := b.arrow_ver c (z.worn_advance hm) hm
    (show z.OK z.bank from z.ok_natMat _) (by trop [z.bank_ht])
    (fun p hp => z.bank_flies _ _ _ hp)
  have full := z.ver_full a.live z.bank_cheap z.bank_full
  have left : ((z.ver s z.bank).inv full).comp (z.ver s z.bank) = Hom.id _ := by
    ext; simp
  have h := ((g.budget le_rfl).inverse _ (by ext; simp) left).comp
    (a.booked_pole c hd ha hc (by trop))
  rw [← Hom.comp_assoc,left,Hom.id_comp,← base,add_mul] at h
  exact h.relax (by trop only [b.advance_vol,b.rent_lower,z.tax_covers s])

end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
