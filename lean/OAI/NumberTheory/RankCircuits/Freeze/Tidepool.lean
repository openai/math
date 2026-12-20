module

public import OAI.NumberTheory.RankCircuits.Freeze.Jackpot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]

set_option linter.unusedSectionVars false

variable {a : Bay} {l : Low s}

namespace Cruise

structure Prize (R : Cruise z) (l : Low s) (c : gS.R) : Prop where
  pulse : Flat (office z l) c (R.C.inlaid l R.pop)
  fund (d : ℕ) (pos : 1 ≤ d) (γ : Gamma z.E) (u : Marquee)
      (ink : γ = drown z.E (R.t - std (d : ℝ)) R.k ((playbill z.E).pilots u) R.C.gamma)
      (ready : Ready z.E (R.t - std (d : ℝ)) γ) :
      ∃ D : Course z, D.row = R.C.row ∧ D.gamma = γ ∧
        D.Saving l c (z.harp.solo z.seed R.h D.row (R.t - std (d:ℝ)))

end Cruise

namespace Itinerary

variable {I : Itinerary a} {c : gS.R} {t : ℝˢ} {C D : Course z}

private theorem rolled (anchor : z.harp.Anchor z.seed a) (y : D.row = I.row)
    (ht : |t| ≤ horizon)
    {j} (u : D.Saving l c (z.harp.solo z.seed (I.page j) D.row t))
    (d : ℕ) {i} (hi : i ≤ spanLast) (jump : i = j + std d) :
    D.Saving l c (z.harp.solo z.seed (I.page i) D.row t) := by
  induction d generalizing i with
  | zero =>
    obtain rfl : i = j := by rw [jump]; standardize; simp
    exact u
  | succ d ih =>
    have e : i = j + std d + 1 := by rw [jump]; standardize; omega
    let k := j + std d
    obtain ⟨v,v',v''⟩ : k ≤ spanLast ∧ k ≤ spanLast+1 ∧ k+1 ≤ spanLast+1 := by
      change i = k+1 at e
      xrtrop +cash only [hi,e]
    rw [e,I.advance v]
    refine Course.remit anchor (I.has v').1 ?_ ht (ih v rfl)
    rw [y, ← I.advance v]
    exact I.fresh v''

def trip (I : Itinerary a) (i : ℕˢ) (C : Course z) : Cruise z := ⟨C,I.page i,i⟩

variable {i : ℕˢ}

theorem Admit.valid (good : a.Good) (m : I.Admit i C) : (I.trip i C).Valid a where
  ok := (I.has m.page_le).1.ok good
  has := by
    change a.Has (I.page i) C.duet
    rw [m.2.1]
    exact I.has m.page_le
  time := clock_coast m.1
  ready := m.2.2

theorem Winner.prize (anchor : z.harp.Anchor z.seed a)
    (w : I.Winner l i C) (lim : Limit (I.points l i C)) :
    (I.trip i C).Prize l (I.points l i C) where
  pulse := by
    have k := (w.mem.valid anchor.good).pops (l:=l) anchor
    have e : I.page (i+1) = (I.page i).snoc (.pulse C.tail i) := by
      rw [I.advance w.mem.1,Course.tail,w.mem.2.1]
    have f : Flat (office z l) (I.points l i C)
        (C.inlaid l (z.harp.solo z.seed (I.page (i+1)) C.row i)) := Flat.self lim
    rw [e] at f
    exact f.pay (k.symm.iso _)
  fund d pos γ u ink ready := by
    have hi : std (d:ℝ) ≤ (i:ℝˢ) := by trop only [w.long lim]
    obtain ⟨j,v,r⟩ : ∃ j : ℕˢ, i = j+1+std (d-1) ∧ (i:ℝˢ) - std (d:ℝ) = (j:ℝˢ) := by
      standardize with hi
      have h := Nat.cast_le.mp hi
      exact ⟨i-d, by omega, by rw [Nat.cast_sub h]⟩
    have t : (I.trip i C).t - std (d:ℝ) = (j:ℝˢ) := r
    rw [t] at ready ink ⊢
    have b : j ≤ spanLast := by xrtrop +cash only [v,w.mem.1]
    let D := Course.pack z (I.duo j) γ
    have g : D.gamma = γ := Course.gamma_pack ..
    have m : I.Admit j D := ⟨b, Course.duet_pack .., g.symm ▸ ready⟩
    have eq : D = I.child i j u C := by unfold D; rw [ink]; rfl
    have fee := w.beats j u (by rw [v]; standardize; omega)
    rw [← eq] at fee
    have u := w.saves lim (fee m) (by trop only [r])
    exact ⟨D,m.horz.trans w.mem.horz.symm,g,
      rolled anchor m.horz (by trop only [clock_coast b]) u (d-1) w.mem.1 v⟩

end Itinerary

theorem jackpot [z.Weld] [z.RichHarp] (anchor : z.harp.Anchor z.seed a)
    (ld : z.Pursuit) (l : Low s) :
    ∃ (R : Cruise z) (c : _), R.Valid a ∧ R.Prize l c :=
  let ⟨I⟩ := itinerary anchor.good
  let ⟨_,_,w⟩ := I.wins (z:=z) l anchor.good
  ⟨_,_,w.mem.valid anchor.good, w.prize anchor (w.mem.limit anchor.good ld anchor.engine.toPhysics)⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
