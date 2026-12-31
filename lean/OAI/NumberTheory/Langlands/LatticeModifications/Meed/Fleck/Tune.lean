module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Fleck

/-! # Linear interpolation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat Matrix Hasse

variable {p n : ℕ} [Fact p.Prime] {A B : Type}
  [CommRing A] [ZeroCast A p] [PerfectRing A p]
  [CommRing B] [ZeroCast B p] [PerfectRing B p]
  {L M : Lat p n A} {g h : MatUnit n (Ghost p A)}

namespace Fleck
variable (s : Fleck L g)

def drift (g : MatUnit n (Ghost p A)) (t : A) :=
  1 + WittVector.teichmuller p t • (g.val - 1)

include s in
lemma soft (t : A) : Soft L (drift g t) := by
  intro v hv
  rw [drift, add_mulVec, one_mulVec, add_sub_cancel_left,
      smul_mulVec, sub_mulVec, one_mulVec]
  exact Submodule.smul_mem _ _ (s _ hv)

/-- Interpolates from the identity. -/
def fade (s : Fleck L g) (t : A) : MatUnit n (Ghost p A) :=
  (s.soft t).unit.unit

lemma fade_zero : s.fade 0 = 1 := by
  apply Units.ext
  change drift g 0 = 1
  simp [drift]

lemma fade_one : s.fade 1 = g := by
  apply Units.ext
  change drift g 1 = _
  simp [drift]

lemma faded (s' : Fleck M g) (t : A) :
    Fleck M (s.fade t) := s'.soft t

lemma map_fade (f : A →+* B) {k : MatUnit n (Ghost p B)} {L' : Lat p n B}
    (s' : Fleck L' k) (e : MatUnit.map (Ghost.map f) g = k) (t : A) :
    MatUnit.map (Ghost.map f) (s.fade t) = s'.fade (f t) := by
  subst k
  apply Units.ext
  let F := (Ghost.map (p := p) f).mapMatrix (m := Fin n)
  change F (drift g t) = drift (MatUnit.map (Ghost.map f) g) (f t)
  rw [drift, drift, map_add, map_one]
  congr 1
  change _ = _ • (F g.val - _)
  rw [← map_one F, ← _root_.map_sub]
  ext i j : 1
  simp only [F, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
  simp [Algebra.smul_def, WittVector.map_teichmuller]

end Fleck

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
