module

public import OAI.NumberTheory.EllipticRank.FineBooth.ChildOptimum
public import OAI.NumberTheory.EllipticRank.FineBooth.Playbill
public import OAI.NumberTheory.RankCircuits.Freeze.Pilotage
public import OAI.NumberTheory.RankCircuits.Freeze.LagBond

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]

namespace Itinerary
variable {a : Bay} (I : Itinerary a) (l : Low s)

set_option linter.unusedSectionVars false

def Admit (i : ℕˢ) (C : Course z) :=
  i ≤ spanLast ∧ C.duet = I.duo i ∧ Ready z.E i C.gamma

def points (i : ℕˢ) (C : Course z) :=
  C.balance l (I.page (i+1)) i

@[trop_unfold] def bump (i : ℕˢ) :=
  gS.res (i : ℝˢ) / gS.res U

def total (i : ℕˢ) (C : Course z) :=
  I.points l i C + bump i

theorem admits {i} (hi : i ≤ spanLast) : ∃ C : Course z, I.Admit i C :=
  let ⟨γ,r⟩ := exists_ready z.E i (by trop only [clock_coast hi])
  ⟨.pack z (I.duo i) γ,hi,Course.duet_pack .., by rwa [Course.gamma_pack]⟩

/-- Children in a testable maximum: retreat using one pilot on a
small palette. -/
def child (i j : ℕˢ) (w : Marquee) (C : Course z) : Course z :=
  Course.pack z (I.duo j) (drown z.E j (I.page i).retire
    ((playbill z.E).pilots w) C.gamma)

structure Winner (i : ℕˢ) (C : Course z) : Prop where
  mem : I.Admit i C
  base : ∃ D : Course z, I.total l spanLast D ≤ I.total l i C
  beats (j : ℕˢ) (w : Marquee) : j < i → I.Admit j (I.child i j w C) →
    I.total l j (I.child i j w C) ≤ I.total l i C

theorem wins (g : a.Good) : ∃ i, ∃ C : Course z, I.Winner l i C := by
  let A := Duet ×ᵢ Gamma z.E
  let push : ℕˢ ⟶ᵢ (ℕˢ ⟶ᵢ (Marquee ⟶ᵢ (A ⟶ᵢ A))) :=
    opack fun i => opack fun j => opack fun w => opack fun C => I.child i j w C
  have eq i j w C : push i j w C = I.child i j w C := by
    simp only [push,A,child,duo,page]
    standardize; rfl
  have n (j : HFin (spanLast+1)) : hval j ≤ spanLast := by standardize; omega
  have pts : Legal (fun (j : HFin (spanLast+1)) (C : Course z) => I.points l (hval j) C) := by
    change Legal (fun j (C : Course z) => C.balanceOf l _ _
      ((I.has (by xrtrop +cash only [n j])).1.ok g) (by trop only [clock_coast (n j)]))
    legal
  have bumpok : Legal (fun j : HFin (spanLast+1) => gS.res (hval j : ℝˢ)) :=
    gS.legal_res_of_mod (by legal) (fun j => by trop only [clock_coast (n j)])
  obtain ⟨d,u⟩ := I.admits (z:=z) le_rfl
  obtain ⟨i,C,_,k,r,e⟩ := child_optimum (n := spanLast) (powerN_cast ..)
    push I.Admit (I.total l) (by unfold A Admit; legal)
    (by unfold A total bump; legal) u
  exact ⟨_,_,k,⟨_,r⟩,fun j w l => eq i j w C ▸ e j w l⟩

variable {I l} {C D : Course z} {i j : ℕˢ}

theorem Admit.page_le (m : I.Admit i C) : i ≤ spanLast+1 := by xrtrop +cash only [m.1]
theorem Admit.next_le (m : I.Admit i C) : i+1 ≤ spanLast+1 := by xrtrop +cash only [m.1]

theorem Admit.horz (m : I.Admit i C) : C.row = I.row := by
  rw [Course.row,m.2.1,I.horz m.page_le]

theorem Admit.fresh (m : I.Admit i C) : (I.page (i+1)).Fresh C.row := by
  rw [m.horz]; exact I.fresh m.next_le

theorem Admit.limit [z.Weld] [z.RichHarp] (m : I.Admit i C) (good : a.Good)
    (ld : z.Pursuit) (ph : z.harp.Physics z.seed) :
    Limit (I.points l i C) :=
  Course.bond ld ph m.2.2 (by trop only [clock_coast m.1]) l ((I.has m.next_le).1.ok good) m.fresh

theorem Winner.long (w : I.Winner l i C) (lim : Limit (I.points l i C)) :
    1 ≺ (i:ℝˢ) := by
  obtain ⟨d,a⟩ := w.base
  have nn : 0 ≤ I.points l spanLast d := (office z l).D.nonneg _
  unfold total at a
  rtrop only [lim,a,nn,clock_coast w.mem.1,spanLast_cast]

theorem Winner.saves (w : I.Winner l i C) (lim : Limit (I.points l i C))
    (a : I.total l j D ≤ I.total l i C) (gap : (i:ℝˢ)-(j:ℝˢ) ≼ 1) :
    D.Saving l (I.points l i C) (z.harp.solo z.seed (I.page (j+1)) D.row j) := by
  refine ⟨lim,?_⟩
  change I.points l j D ≤ₐ[2] _
  unfold total at a
  have b : bump i =ₐ[2] bump j := by
    have k : gS.res (i:ℝˢ) - gS.res (j:ℝˢ) ≼ 1 := by rtrop only [clock_coast w.mem.1,gap]
    have t : bump i - bump j = (gS.res (i:ℝˢ) - gS.res (j:ℝˢ)) / gS.res U := by
      unfold bump; rw [sub_div]
    rtrop only [t,k]
  trop only [a,b]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Itinerary
