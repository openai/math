module

public import OAI.NumberTheory.Langlands.SurfacePort
public import OAI.NumberTheory.Langlands.EN.Piece

/-!
# Presenting a port by a piece

A port is the same data as a piece up to the choice of labels on the
complement. Port orbits are the fibers of that complementary read.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open EN Lab GaloisReciprocity

variable {A B C D : Alphabet}

namespace EN.Piece

/-- Port of a piece: forget names on the complement. -/
def port (p : Piece B A) : Port A B :=
  (Port.left _ _).trans p.coord.symm.port

@[simp] theorem get_port (p : Piece B A) (x : B) : p.port.get x = p x := rfl

theorem put_port (p : Piece B A) (x : B) (a : A) :
    p.port.put x a = p.coord.symm (a, (p.coord x).2) := rfl

@[simp] theorem port_fst : (fst A B).port = .left _ _ := rfl

@[simp] theorem port_snd : (snd A B).port = .right _ _ := rfl

@[simp] theorem port_all : (all A).port = .refl _ := rfl

@[simp] theorem port_pull (p : Piece B A) (e : Gate C B) :
    (p.pull e).port = p.port.trans e.symm.port := rfl

@[simp] theorem port_comp (q : Piece C B) (p : Piece B A) :
    (p.comp q).port = p.port.trans q.port := rfl

@[simp] theorem port_prod (p : Piece B A) (q : Piece D C) :
    (p.prod q).port = p.port.prod q.port := rfl

@[simp] theorem port_relabel (p : Piece B A) (e : Gate A C) :
    (p.relabel e).port = e.symm.port.trans p.port := rfl

theorem compl_port (p : Piece B A) :
    p.compl.port = (Port.right _ _).trans p.coord.symm.port := rfl

theorem apart (p : Piece B A) : p.port.Apart p.compl.port :=
  (Port.apart _ _).post _

@[simp] theorem apart_pair (p : Piece B A) :
    p.apart.pair = p.coord.symm.port := by
  apply Port.ext
  rintro x ⟨a,c⟩
  rw [Port.Apart.put_pair]
  change p.coord.symm (_, (p.coord (p.coord.symm _)).2) = _
  rw [Gate.apply_symm_apply]
  rfl

end EN.Piece

namespace GaloisReciprocity.Port

theorem exists_piece (f : Port A B) : ∃ p : Piece B A, p.port = f := by
  obtain ⟨C, g, h⟩ := f.exists_gate
  exact ⟨⟨C, g.symm⟩, h⟩

/-- One piece presenting the port. -/
def piece (f : Port A B) : Piece B A := f.exists_piece.choose

@[simp] theorem piece_port (f : Port A B) : f.piece.port = f := f.exists_piece.choose_spec

@[simp] theorem piece_apply (f : Port A B) (x : B) : f.piece x = f.get x := by
  rw [← Piece.get_port, piece_port]

theorem piece_put (f : Port A B) (x : B) (a : A) :
    f.piece.coord.symm (a, (f.piece.coord x).2) = f.put x a := by
  rw [← Piece.put_port, piece_port]

/-- Same orbit under writes; fixing everything off the port. -/
def Orbit (f : Port A B) (x y : B) : Prop := f.put x (f.get y) = y

@[simp, refl] theorem Orbit.refl (f : Port A B) (x : B) : f.Orbit x x := f.put_get _

variable {f : Port A B} {x y z : B}

theorem orbit_iff_put (f : Port A B) : f.Orbit x y ↔ f.put x = f.put y := by
  constructor
  · intro h
    funext a
    rw [← h, put_put]
  · intro h
    rw [Orbit, h, put_get]

@[symm] theorem Orbit.symm (h : f.Orbit x y) : f.Orbit y x :=
  (orbit_iff_put _).mpr ((orbit_iff_put _).mp h).symm

theorem Orbit.trans (h : f.Orbit x y) (h' : f.Orbit y z) : f.Orbit x z :=
  (orbit_iff_put _).mpr (((orbit_iff_put _).mp h).trans ((orbit_iff_put _).mp h'))

theorem Orbit.eq (h : f.Orbit x y) (hg : f.get x = f.get y) : x = y := by
  rw [Orbit, ← hg, put_get] at h
  exact h

@[simp] theorem orbit_put (f : Port A B) (x : B) (a : A) : f.Orbit x (f.put x a) := by
  simp [Orbit]

theorem orbit_iff_exists (f : Port A B) : f.Orbit x y ↔ ∃ a, f.put x a = y := by
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact orbit_put ..

@[simp] theorem orbit_refl (x y : B) : (refl B).Orbit x y := rfl

@[simp] theorem orbit_port (g : Gate A B) (x y : B) : g.port.Orbit x y :=
  g.apply_symm_apply y

@[simp] theorem orbit_left (x y : A.prod B) :
    (left A B).Orbit x y ↔ x.2 = y.2 := by
  rw [Orbit, Prod.ext_iff]
  simp

@[simp] theorem orbit_right (x y : A.prod B) :
    (right A B).Orbit x y ↔ x.1 = y.1 := by
  rw [Orbit, Prod.ext_iff]
  simp

@[simp] theorem orbit_trans (f : Port A B) (g : Port B C) (x y : C) :
    (f.trans g).Orbit x y ↔ g.Orbit x y ∧ f.Orbit (g.get x) (g.get y) := by
  constructor
  · rw [orbit_iff_exists]
    rintro ⟨a, rfl⟩
    simp
  · rintro ⟨h, h'⟩
    rw [Orbit, get_trans, put_trans, h']
    exact h

@[simp] theorem orbit_prod (f : Port A B) (g : Port C D) (x y : B.prod D) :
    (f.prod g).Orbit x y ↔ f.Orbit x.1 y.1 ∧ g.Orbit x.2 y.2 := by
  rw [Orbit, Prod.ext_iff]
  simp [Orbit]

theorem Apart.get_of_orbit {q : Port C B} (h : f.Apart q) (ho : q.Orbit x y) :
    f.get x = f.get y := by
  rw [← ho, h.get]

end GaloisReciprocity.Port

namespace EN.Piece

@[simp] theorem port_orbit (p : Piece B A) (x y : B) :
    p.port.Orbit x y ↔ p.compl x = p.compl y := by
  simp [port, compl_apply]

theorem compl_port_orbit (p : Piece B A) (x y : B) :
    p.compl.port.Orbit x y ↔ p x = p y := p.compl.port_orbit ..

end EN.Piece

theorem GaloisReciprocity.Port.orbit_iff_compl (f : Port A B) (x y : B) :
    f.Orbit x y ↔ f.piece.compl x = f.piece.compl y := by
  rw [← Piece.port_orbit, Port.piece_port]

end OAI.NumberTheory.Langlands
