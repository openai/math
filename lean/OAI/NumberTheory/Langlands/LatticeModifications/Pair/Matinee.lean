module

public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Matinees

Pointed comparison algebra, for composing or inverting static-square
primitives even through intermediate venues with no performance or
pocket action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

/-- A functor taking one point to another. -/
structure Matinee {C D : Ac.{0}} (x : C) (y : D) where
  play : AF C D
  atSeat : IsoA (play x) y

namespace Matinee

variable {C D H E : Ac.{0}} {x : C} {y : D} {z : H}

/-- Two endomorphisms correspond. -/
def Sends (a : Matinee x y) (f : Mor x x) (g : Mor y y) : Prop :=
  a.play.map f ≫ₐ a.atSeat.hom = a.atSeat.hom ≫ₐ g

/-- A comparison of observations on the two points extends. -/
def Displays (a : Matinee x y) (V : AF C E) (W : AF D E)
    (k : IsoA (V x) (W y)) : Prop :=
  ∃ i : AI V (a.play.seq W), (i.app x).hom ≫ₐ W.map a.atSeat.hom = k.hom

variable {a : Matinee x y} {b : Matinee y z} {V : AF C E} {W : AF D E} {U : AF H E}
  {f : Mor x x} {g : Mor y y} {l : Mor z z}
  {k : IsoA (V x) (W y)} {q : IsoA (W y) (U z)}

def seq (a : Matinee x y) (b : Matinee y z) : Matinee x z :=
  ⟨a.play.seq b.play, (b.play.iso a.atSeat).trans b.atSeat⟩

theorem Sends.seq (s : a.Sends f g) (t : b.Sends g l) : (a.seq b).Sends f l := by
  unfold Sends Matinee.seq at *
  simp only [AF.seq_map, IsoA.trans_hom, AF.iso_hom]
  rw [← Mor.seq_assoc, ← AF.map_seq, s, AF.map_seq, Mor.seq_assoc, t, Mor.seq_assoc]

theorem Displays.seq (s : a.Displays V W k) (t : b.Displays W U q) :
    (a.seq b).Displays V U (k.trans q) := by
  obtain ⟨i,hi⟩ := s
  obtain ⟨j,hj⟩ := t
  refine ⟨i.trans (j.pre _), ?_⟩
  change ((i.app x).hom ≫ₐ (j.app (a.play x)).hom) ≫ₐ
    U.map (b.play.map a.atSeat.hom ≫ₐ b.atSeat.hom) = _
  erw [U.map_seq, Mor.seq_assoc, ← Mor.seq_assoc (j.app _).hom, ← j.natural,
    Mor.seq_assoc _ (j.app y).hom, hj, ← Mor.seq_assoc, hi]
  rfl

/-- Identity functor, even with recentering. -/
def over {y : C} (u : IsoA x y) : Matinee x y :=
  ⟨AF.id _,u⟩

theorem over_displays {y : C} (u : IsoA x y) (V : AF C E) :
    (over u).Displays V V (V.iso u) :=
  ⟨AI.refl V, Mor.aid_seq _⟩

section Back

variable {p : Matinee y x}

/-- Data for a usable inverse if the original functor was an equivalence. -/
def Returns (p : Matinee y x) (a : Matinee x y) : Prop :=
  a.play.Faithful ∧ ∃ i : AI (p.play.seq a.play) (AF.id D),
    a.play.map p.atSeat.hom ≫ₐ a.atSeat.hom = (i.app y).hom

theorem turn (a : Matinee x y) (G : AF D C)
    (u : AI (a.play.seq G) (AF.id C)) (v : AI (G.seq a.play) (AF.id D)) :
    ∃ d : IsoA (G y) x, (Matinee.mk G d).Returns a := by
  have ff := ((AF.Faithful.id _).of_iso u.symm).of_seq
  have full := ((AF.Full.id _).of_iso u.symm).of_seq
    (((AF.Faithful.id _).of_iso v.symm).of_seq)
  refine ⟨full.preimageIso ff ((v.app y).trans a.atSeat.symm), ff, v, ?_⟩
  change (a.play.iso (full.preimageIso ff _)).hom ≫ₐ _ = _
  rw [full.iso_preimageIso, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid]

theorem Sends.back (s : a.Sends f g) (t : p.Returns a) : p.Sends g f := by
  obtain ⟨ff,i,h⟩ := t
  unfold Sends at *
  apply ff.map_inj.mp
  apply a.atSeat.hom_isIso.cancel_right.mp
  rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, h, Mor.seq_assoc, s, ← Mor.seq_assoc, h]
  exact i.natural g

theorem Displays.back (s : a.Displays V W k) (t : p.Returns a) :
    p.Displays W V k.symm := by
  obtain ⟨i,hi⟩ := s
  obtain ⟨_,j,h⟩ := t
  let r : AI (p.play.seq V) W := (i.pre p.play).trans (j.post W)
  refine ⟨r.symm, ?_⟩
  apply (r.app y).hom_isIso.cancel_left.mp
  apply k.hom_isIso.cancel_right.mp
  change ((r.app y).hom ≫ₐ (r.app y).inv ≫ₐ _) ≫ₐ _ = (_ ≫ₐ k.inv) ≫ₐ _
  rw [IsoA.hom_inv_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, ← hi]
  change _ = (i.app _).hom ≫ₐ W.map (j.app y).hom
  rw [← Mor.seq_assoc, i.natural, Mor.seq_assoc]
  rw [← h, W.map_seq]
  rfl

end Back

end Matinee
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
