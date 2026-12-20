module
public import OAI.NumberTheory.RankCircuits.Dynamo.Start
public import OAI.NumberTheory.RankCircuits.Crystal.Duet
public import OAI.NumberTheory.RankCircuits.Crystal.Maneuver

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp Crystal.Deck
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Fuel for a duet with given clocks. -/
@[internal] def both (d : Duet) (c : Clocks) : Fuel :=
  .pair (duetRow d 0) (ifst c) (duetRow d 1) (isnd c)

@[internal] def Center (c : Clocks) : Prop := |ifst c| ≤ horizon ∧ |isnd c| ≤ horizon

@[internal] def Hist.Free (h : Hist) (d : Duet) : Prop :=
  h.Fresh (duetRow d 0) ∧ h.Fresh (duetRow d 1)

theorem duet_ne (d : Duet) : duetRow d 0 ≠ duetRow d 1 :=
  fun e => (show (0 : Legs) ≠ 1 by standardize; decide) (duetRow_inj d e)

@[simp] theorem both_shift (d c t) :
    (both d c).shift t = both d (slide c t) := by
  simp [both,slide,add_comm]

@[simp] theorem centered_both (d c) : Centered (both d c) ↔ Center c := by
  simp [both,Center,duet_ne]

@[simp] theorem fresh_both (h : Hist) (d c) :
    h.permit.Fresh (both d c) ↔ h.Free d := by
  simp [both,Hist.Free]

theorem Hist.Free.of_prefix {h k : Hist} {d}
    (f : k.Free d) (p : h.Prefix k) : h.Free d :=
  ⟨p.fresh f.1,p.fresh f.2⟩

theorem Hist.OK.fits {h : Hist} (o : h.OK) (i : Level) :
    ∃ d : Duet, ifst d = i ∧ h.Free d := by
  obtain ⟨x,fx⟩ := o.fresh i (std true)
  obtain ⟨y,fy⟩ := o.fresh i (std false)
  exact ⟨duet i x y,by standardize; rfl, by simp [Hist.Free,fx,fy]⟩

abbrev Bay := (HistObj ×ᵢ Level).El

namespace Bay
@[internal] def mk (h : Hist) (i : Level) : Bay := ipair h i
@[internal] def root (b : Bay) : Hist := ifst b
@[internal] def level (b : Bay) : Level := isnd b

@[simp] theorem root_mk (h i) : (mk h i).root = h := by standardize; rfl
@[simp] theorem level_mk (h i) : (mk h i).level = i := by standardize; rfl
@[simp] theorem mk_eta (b : Bay) : mk b.root b.level = b := by standardize; rfl

/-- Radius for final outputs. -/
abbrev radius := QN 100

variable (b : Bay)

/-- Room for outputs. -/
@[internal] def Good : Prop := b.root.len + radius ≤ histCap

@[internal] def Within (h : Hist) : Prop :=
  b.root.Prefix h ∧ h.len ≤ b.root.len + radius

@[internal] def HasRow (h : Hist) (r : Row) : Prop :=
  b.Within h ∧ rowLevel r = b.level ∧ h.Fresh r

@[internal] def Has (h : Hist) (d : Duet) : Prop :=
  b.Within h ∧ ifst d = b.level ∧ h.Free d

theorem here : b.Within b.root :=
  ⟨Hist.refl _,by xrtrop +cash⟩

variable {b} {h : Hist} {r : Row} {d : Duet}

theorem Within.ok (w : b.Within h) (g : b.Good) : h.OK := w.2.trans g

theorem Within.exists (w : b.Within h) (g : b.Good) : ∃ d, b.Has h d := by
  obtain ⟨d,e,f⟩ := (w.ok g).fits b.level; exact ⟨d,w,e,f⟩

theorem Has.hor (t : b.Has h d) : b.HasRow h (duetRow d 0) :=
  ⟨t.1,by rw [duetRow_level,t.2.1],t.2.2.1⟩

theorem Has.ver (t : b.Has h d) : b.HasRow h (duetRow d 1) :=
  ⟨t.1,by rw [duetRow_level,t.2.1],t.2.2.2⟩

theorem HasRow.paired (t : b.HasRow h r) (g : b.Good) :
    ∃ d, b.Has h d ∧ (duetRow d 0 = r ∨ duetRow d 1 = r) := by
  obtain ⟨w,l,f⟩ := t
  have ok := w.ok g
  have e : rowBit r = std true ∨ rowBit r = std false := by standardize; grind
  have eq := row_eta r
  rcases e with e|e <;> rw [l,e] at eq
  · obtain ⟨y,fy⟩ := ok.fresh b.level (std false)
    exact ⟨duet b.level (rowCopy r) y,⟨w,by standardize; rfl,
      by simp [Hist.Free,eq,f,fy]⟩, Or.inl (by simpa)⟩

  · obtain ⟨x,fx⟩ := ok.fresh b.level (std true)
    exact ⟨duet b.level x (rowCopy r),⟨w,by standardize; rfl,
      by simp [Hist.Free,eq,f,fx]⟩, Or.inr (by simpa)⟩

end Bay
end OAI.NumberTheory.RankCircuits.Dynamo
