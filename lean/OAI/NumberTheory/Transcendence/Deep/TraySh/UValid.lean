module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.PDBase
public import OAI.NumberTheory.Transcendence.Deep.Tray.U

/-!
# Universal tray over a PD base

Wrappers for convenient inference: the chart map needn't be stated
through a residue factorization. Instead start with `c : B.Hom P`
and `d : PDBase B` such that `hc : d.Valid c`. Use
`hc.univ L`, `hc.map`, `hc.eval`, `hc.direct`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PDBase.Valid

universe u v

variable {B : PLRing.{u, u}} {B' : PLRing.{v, v}}
variable {P : PLRing} {P' : PLRing} {c : B.Hom P} {c' : B'.Hom P'}
variable {d : PDBase B} {d' : PDBase B'}
variable (hc : d.Valid c) (hc' : d'.Valid c') {L L' : ℕ∞}

abbrev boundary (hc : d.Valid c) : d.tray.res.Hom P := d.desc c hc

abbrev univ (hc : d.Valid c) (L : ℕ∞) : Tray := d.tray.U L hc.boundary

abbrev base (hc : d.Valid c) (L : ℕ∞) : d.tray.Hom (hc.univ L) := Tray.U.base L _

abbrev residue (hc : d.Valid c) (L : ℕ∞) : P.Hom (hc.univ L).res := Tray.U.residue L _

lemma level (L) : (hc.univ L).At L := Tray.U.level _ _

lemma boundary_drop : hc.boundary.comp d.drop = c :=
  d.desc_drop _ hc

lemma triangle (L) :
    (hc.residue L).comp c = (hc.univ L).red.comp ((hc.base L).src.comp d.src) := by
  rw [← d.res_drop, base, ← Tray.U.comm, PLRing.Hom.comp_assoc, hc.boundary_drop]

variable {φ : B.Hom B'}

lemma square (m : d.Map d' φ) {p : P.Hom P'} (h : p.comp c = c'.comp φ) :
    p.comp hc.boundary = hc'.boundary.comp (d.trayMap d' φ m).res :=
  d.desc_nat d' φ m hc hc' h

section
variable (hle : L' ≤ L) (m : d.Map d' φ) (p : P.Hom P') (h : p.comp c = c'.comp φ)

abbrev map (hle : L' ≤ L) (m : d.Map d' φ) (p : P.Hom P') (h : p.comp c = c'.comp φ) :
    (hc.univ L).Hom (hc'.univ L') :=
  Tray.U.map hle _ p (hc.square hc' m h)

lemma map_base :
    (hc.map hc' hle m p h).comp (hc.base L) =
      (hc'.base L').comp (d.trayMap d' φ m) :=
  Tray.U.map_base ..

lemma map_residue :
    (hc.map hc' hle m p h).res.comp (hc.residue L) =
      (hc'.residue L').comp p :=
  Tray.U.map_residue ..

end

variable {D : Tray}

abbrev evalData (b : d.tray.Hom D) (r : P.Hom D.res)
    (h : r.comp c = D.red.comp (b.src.comp d.src)) :
    Tray.UBase hc.boundary D :=
  ⟨b, r, d.desc_triangle hc h⟩

abbrev eval (L : ℕ∞) (b : d.tray.Hom D) (r : P.Hom D.res)
    (h : r.comp c = D.red.comp (b.src.comp d.src)) :
    (hc.univ L).Hom (D.plus L) :=
  Tray.U.eval L (hc.evalData b r h)

abbrev direct (b : d.tray.Hom D) (r : P.Hom D.res)
    (h : r.comp c = D.red.comp (b.src.comp d.src)) (ha : D.At L) (k : D.J = ⊥) :
    (hc.univ L).Hom D :=
  Tray.U.directEval (hc.evalData b r h) ha k

variable (b : d.tray.Hom D) (r : P.Hom D.res)
variable (h : r.comp c = D.red.comp (b.src.comp d.src)) (ha : D.At L) (k : D.J = ⊥)

lemma eval_base :
    (hc.eval L b r h).comp (hc.base L) = (D.plusBase L).comp b :=
  Tray.U.eval_base ..

lemma eval_residue :
    (hc.eval L b r h).res.comp (hc.residue L) = (D.plusBase L).res.comp r :=
  Tray.U.eval_residue ..

lemma direct_base : (hc.direct b r h ha k).comp (hc.base L) = b :=
  Tray.U.directEval_base ..

lemma direct_residue : (hc.direct b r h ha k).res.comp (hc.residue L) = r :=
  Tray.U.directEval_residue ..

end OAI.NumberTheory.Transcendence.PDBase.Valid
