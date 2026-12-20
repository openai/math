/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Brake
public import OAI.NumberTheory.RankCircuits.Assembly.Ledger

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq SQ

namespace Cab

variable {F : Cab z} {G : Gear z.rankR} {ε : ℝˢ}

/-- Solo recourse at storage. For the registrar movement `B`, play
a different solo reply `A`, so that even with the comparator change,
the debit scored from `R` to `B` is compensated. -/
def Tow (F : Cab z) (G : Gear z.rankR) (ε : ℝˢ) :=
  ∀ (d : Recipe) (q : Strip) (R B : (z.main.X (q.slot ε)).Flag),
    R.Fits deskScale →
    (R.nd (F.resting d q ε none)).val ≺ ε →
    B.Nudged R (ε * std (d.radius q none) / 12) →
    ∃ A, A.Nudged R (ε * std (d.radius q none) / 3) ∧
      Capped (F.score d q G ε none A B)
        (-(d.edge G * (q.hor/q.vol)) + fuel G * q.loss d)

lemma Flight.tow [Passage] [PassagePlus]
    (f : F.Flight ε) (r : Strut ε)
    (h : F.Hoard G G.v ε) (h₀ : F.Hoard G 0 ε) :
    F.Tow G ε := by
  intro d q R B fits near n
  change B.Nudged R (q.grip ε) at n
  have l : q.grip ε + q.grip ε ≤ ε * std (d.radius q none)/3 := by
    rw [Recipe.radius,Strip.grip]
    have a := q.grip_pos r.1
    rw [Strip.grip] at a
    linarith

  unfold Recipe.edge
  split
  · rename_i rk
    obtain ⟨_,m,b⟩ := fits
    obtain ⟨A,t,e⟩ := marked d q F r G rk f h h₀ R B
      ((n.box b).fits (m.add (q.grip_mod r.1))) n near
    exact ⟨A,t.mono l,e⟩
  · rename_i rk
    refine ⟨B,n.mono (by trop only [l,q.grip_pos r.1]),?_⟩
    rw [score,ending,ite_eq_right rk,tally,sub_self,zero_div,zero_mul,neg_zero,zero_add]
    exact Capped.zero.mono (mul_nonneg (fuel_nonneg G) (q.loss_pos d).le)
