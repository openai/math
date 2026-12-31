module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Crew

/-!
# Crew with successor trials

A weakening of the clearing requirement: need only reverse when
the via-matrix also has a continuation, exact at the middle.

Optional strengthening: ask the switching and reversal pulses to
have label zero. Used when minimizing cube declarations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

namespace Challenge

open CategoryTheory.Langlands

variable {s : Term I D}

/-- Successor continuation. -/
structure Next (c : Challenge M s) where
  idx : Fidx
  dest : idx → Sheet M.N D
  map (k j) : MX M (c.dest k).box (dest j).box

namespace Next

variable {c : Challenge M s} (f : Next c)

structure OK (e : Edict M D ι) : Prop where
  dest (j) : e.loom.OK (f.dest j) ∧ positiveGap e.head s.tag (f.dest j).tag
  map (k j) : e.program.Go false (c.dest k) (f.dest j) (f.map k j)

/-- Trial continuation exact at destinations. -/
def Exact (r : Reader M D) (x : Context M D) :=
  let g := bipro.matrix fun k j =>
    r.map (x.sheet * c.port j) (x.sheet * c.dest k) ((c.via j k).wl x.sheet.box)
  let h := bipro.matrix fun j k =>
    r.map (x.sheet * c.dest k) (x.sheet * f.dest j) ((f.map k j).wl x.sheet.box)
  g.range = h.ker

end Next

/-- All continued trials succeed after some reserve. -/
def PassesPlus (c : Challenge M s)
    (e : Edict M D ι) (d : Shifts I D) (a : Crew M D) :=
  ∃ f : Next c, f.OK e ∧
    ∃ A, Usage e.st.U e.st.K e.st.F e.roles A ∧
      ∀ᶠ n in Filter.atTop, ∀ x : Context M D,
        x.OK e.st → x.pre.tag = d s.tag n → x.Use e.st A →
        ∀ r, a r → c.Solved r x ∧ f.Exact r x

end Challenge

namespace Edict
variable (e : Edict M D ι)

def Even (flat : Prop) (v : Entry I D) :=
  flat → e.head.lab v = 0

/-- Switching with flat option. -/
def Turns (flat : Prop) :=
  ∀ (s : Term I D) (p : Sheet M.N D),
    e.TermOK s → e.loom.OK p →
    apartFrom e.st s.text p.box.use →
    e.head.lab s.tag = e.head.lab p.tag →
      ∃ x : Term I D, e.TermOK x ∧
        apartFrom e.st x.text s.text ∧ apartFrom e.st x.text p.box.use ∧
        (∃ g : Pulse M (together x.text s.text), e.Switch (x.tag+s.tag) g) ∧
        e.SwitchArray (x.tag+p.tag) x.text p.box ∧
        e.Even flat (x.tag+s.tag)

def Kickback (flat : Prop) (x : Term I D) (A : I → Tokens) (r : Region M) :=
  ∃ u : Term I D,
    e.TermOK u ∧ apartFrom e.st u.text x.text ∧ apartFrom e.st u.text A ∧
    e.Even flat (u.tag+x.tag) ∧
    ∃ w : Pulse M (together u.text x.text),
      e.Switch (u.tag+x.tag) w ∧ (Pulse.shot w).Uses e.st.U (fun i => (r i)ᶜ)

end Edict

/-- Reversal with flat option. -/
def Challenge.Reversed {s : Term I D} (c : Challenge M s)
    (e : Edict M D ι) (flat : Prop) :=
  ∀ A, Usage e.st.U e.st.K e.st.F e.roles A →
  ∀ r, ThinZone e.st.U r →
    ∃ x : Term I D, e.TermOK x ∧ apartFrom e.st x.text A ∧ e.Kickback flat x A r ∧
      e.Even flat (x.tag+s.tag) ∧
      ∃ v : Pulse M (together x.text s.text), e.Switch (x.tag+s.tag) v ∧
      ∃ y : ∀ j, Shot M (x.sheet M * c.port j).box,
        (∀ j, e.program.Go false 1 (x.sheet M * c.port j) (y j)) ∧
        ∀ k, e.program.Go true 1 (x.sheet M * c.dest k)
          ((toPair v).seq ((c.aim k).wl (x.sheet M).box) -
            ∑ j, (y j).seq ((c.via j k).wl (x.sheet M).box))

def Crew.Controls (a : Crew M D) (e : Edict M D ι)
    (d : Shifts I D) (flat : Prop) :=
  ∀ s (c : Challenge M s), c.Valid e → c.PassesPlus e d a → c.Reversed e flat

structure Crew.Sound (a : Crew M D) (e : Edict M D ι) (flat : Prop := False) :
    Prop extends basic : e.Basic where
  rise : e.Rise
  turns : e.Turns flat
  verified (r) : a r → r.Verified e
  controls : ∃ d, NearZero e d ∧ a.Controls e d flat

variable {e : Edict M D ι} {a : Crew M D}

lemma Challenge.PassesPlus.passes {d s} {c : Challenge M s} (h : c.PassesPlus e d a) :
    c.Passes e d a := by
  obtain ⟨_,_,A,h,g⟩ := h
  exact ⟨A,h,g.mono fun _ g _ x y z _ r => (g _ x y z _ r).1⟩

lemma Edict.Switching.turns (h : e.Switching) :
    e.Turns False := by
  intro _ _ x y z w
  obtain ⟨a,va,s,t,v,f⟩ := h _ _ x y z w
  exact ⟨a,va,s,t,v,f,False.elim⟩

lemma Edict.Recoil.kickback {x A r} (h : e.Recoil x A r) :
    e.Kickback False x A r := by
  obtain ⟨u,h,g,k,p⟩ := h
  exact ⟨u,h,g,k,False.elim,p⟩

lemma Challenge.Reversal.reversed {s} {c : Challenge M s} (h : c.Reversal e) :
    c.Reversed e False := by
  intro _ a _ b
  obtain ⟨x,h,g,k,p⟩ := h _ a _ b
  exact ⟨x,h,g,k.kickback,False.elim,p⟩

lemma Crew.Ready.sound (h : a.Ready e) : a.Sound e :=
  ⟨h.basic, h.rise, h.switching.turns, h.verified, by
    obtain ⟨d,nd,hd⟩ := h.clears
    exact ⟨d,nd,fun _ _ v p => (hd _ _ v p.passes).reversed⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
