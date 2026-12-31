module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Lean

/-! # Tracking matrix representatives during tilts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

variable {e} {p q r : e.Packet}

/-- Representative. -/
structure Line (f : p ⟶ q) (a : MX M p.val.box q.val.box) : Prop where
  go : e.program.Go false p.val q.val a
  arrow : f = e.program.arrow p q a

namespace Line

variable {a : MX M p.val.box q.val.box} {f : p ⟶ q}

theorem rep (f : p ⟶ q) : Line f (e.program.rep f) :=
  ⟨e.program.go_rep f, (e.program.arrow_rep f).symm⟩

theorem comp {g : q ⟶ r} {b} (x : Line f a) (y : Line g b) :
    Line (f ≫ g) (a.seq b) :=
  ⟨.seq q.ok x.go y.go, by rw [x.arrow, y.arrow, e.program.arrow_comp x.go y.go]⟩

theorem uniq {g : p ⟶ q} (x : Line f a) (y : Line g a) : f = g :=
  x.arrow.trans y.arrow.symm

theorem wind (L : e.Leans) (d : D) (x : Line f a) :
    Line ((L.wind d).map f) a :=
  ⟨L.go d x.go, by rw [x.arrow]; exact L.wind_arrow d x.go⟩

/-- Casts are harmless. -/
theorem cast {s t : e.Packet} (h : s = p) (k : q = t)
    {b : MX M s.val.box t.val.box} (hb : HEq a b) (x : Line f a) :
    Line (eqToHom h ≫ f ≫ eqToHom k) b := by
  cases h; cases k; cases hb
  simpa

end Line

def WhiteMX {A B : Batch M.N} (a : MX M A B) :=
  A = B ∧ HEq a (MX.id M A)

def Track (f : p ⟶ q) := ∃ a, Line f a ∧ WhiteMX a

namespace Track

theorem cast (h : p = q) : Track (eqToHom h) := by
  cases h
  exact ⟨MX.id _ _, ⟨.id _,rfl⟩, rfl, HEq.rfl⟩

theorem fly (L : e.Leans) {d} (h : e.head.eff d) (p) :
    Track ((L.fly h).app p) :=
  ⟨MX.id _ _, ⟨L.slide h,rfl⟩, rfl, HEq.rfl⟩

theorem comp_white {A B C : Batch M.N} {a : MX M A B} {b : MX M B C}
    (x : WhiteMX a) (y : WhiteMX b) :
    WhiteMX (a.seq b) := by
  obtain ⟨rfl,h⟩ := x
  obtain ⟨rfl,k⟩ := y
  cases h; cases k
  exact ⟨rfl, heq_of_eq (MX.id_seq _)⟩

variable {f : p ⟶ q}

theorem wind (L : e.Leans) (d : D) (x : Track f) :
    Track ((L.wind d).map f) := by
  obtain ⟨a,x,w⟩ := x
  exact ⟨a, x.wind L d, w⟩

theorem comp {g : q ⟶ r} (x : Track f) (y : Track g) : Track (f ≫ g) := by
  obtain ⟨a,x,w⟩ := x
  obtain ⟨b,y,w'⟩ := y
  exact ⟨_, x.comp y, comp_white w w'⟩

theorem uniq {g : p ⟶ q} (x : Track f) (y : Track g) : f = g := by
  obtain ⟨a,x,w⟩ := x
  obtain ⟨b,y,v⟩ := y
  cases eq_of_heq (w.2.trans v.2.symm)
  exact x.uniq y

theorem iso (h : p = q) (x : Track f) : IsIso f := by
  rw [x.uniq (cast h)]
  infer_instance

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
