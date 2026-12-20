/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Stock
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Roll
import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

theorem energy_move (x : C.Loop) {e u} (a : C.Works u) (b : Blue e) (F) :
    R.energy x e ((C.play S.s u).move F) = R.energy x e F := by
  unfold energy
  rw [fee_move S.live a (C.quiet_probe _ _ b)]

theorem move_sqDist (g : S.V.Aut) (X Y) :
    sqDist (g.move X) (g.move Y) = sqDist X Y := by simp [sqDist,dot]

namespace Stock
open StdFinite

variable {I : Type} [Fintype I] {x : C.Loop} {c : ℝˢ} {u : C.Line}
  {R} {z : I → Ink} {w r : I → C.G.R} {t : I → I → C.G.R} {m n : C.G.R}
  {F P : I → S.V.Flag} (h : R.Stock z w r t m n)

include h
theorem literal (a : C.Works u) (cap : R.Cap c)
    (box : ∀ i, (F i).box c) (pay : ∀ i, R.Ready x (P i))
    (move : ∀ i, (flash S x (z i)).move ((C.play S.s u).move (F i)) = P i) :
    ∃ X e, R.Receipt x w (fun i => R.charge (z i)) (fun i j => R.charge (z i - z j))
      (cashMass w) (cashBid R z w) c u F P X e := by
  have := h.nonempty
  obtain ⟨p⟩ := R.packet
  let g := C.play S.s u
  obtain ⟨Z,D⟩ := p.wins (k:=kite R z w) (z:=fun i => z (back i)) (F:=fun i => g.move (F (back i)))
    (x:=x) h.good (fun _ => h.marks _)
    (fun _ => rfl) (fun _ _ => rfl) (legal_fin _) (legal_fin _) cap
    (fun _ => Flag.Within.move g (box _))
    (fun i => by unfold g; rw [move]; exact pay _)

  obtain ⟨X,rfl⟩ : ∃ X, g.move X = Z := ⟨g.symm.move Z,by simp⟩
  obtain ⟨e,b,l⟩ := p.redeem x (g.move X)
  rw [energy_move R x a b] at l

  refine ⟨X,e,?_,b,?_,?_⟩
  · simpa using D.fits.move g.symm
  · have q := D.main
    simp only [Kite.radius,Kite.bridge,Kite.mix,Kite.bank,mass_eq,bid_eq] at q
    simp only [kite,StdFinite.sum,g,back_std,move_sqDist,move] at q
    refine AlmostLE.trans (.of_le ?_) q
    exact sub_le_sub (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left l h.paid.1)) le_rfl) le_rfl
  · intro Y y
    simpa only [Kite.target,kite,StdFinite.sum,g,back_std,move_sqDist] using
      D.prox _ (Flag.Within.move g y)
