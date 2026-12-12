module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Applicability of geometric systems to cells

For any natural realization rule over K ≤ qbar:

* cells with geometry over any field k embedding in K give
  geometric systems, via descent and restriction of scalars;
* for any such field k, reading from k-gauge systems gives exactly
  geometric systems (up to subquotients).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural
open Groups Cell

variable [Frames.Existence]
  {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I}
  (hR : R.Natural)
variable {k : Type} [Field k] {s : k →+* ℂ}

include hR

theorem readable_any (hs : LandsIn s K) :
    R.Geometric ≤ (IsNori s).Readable (R.reader s) := by
  refine RSys.Pred.generate_le ?_ ((tensorClosed_isNori _).readable _)
  rintro n _ _ _ ⟨X,i,r,rfl⟩
  have : CharZero k := s.charZero
  let u := algebraMap ℚ k
  obtain ⟨m,⟨r'⟩⟩ := (X.bch (Sp.map u)).exists_frames s i
  refine (RSys.Pred.readable_of_reads (hR.reads hs r') (isNori_gsys ..)).subquotient ?_
  refine .of_mono (hR.along hs (X.bc _) (Subsingleton.elim ..) r r') ?_
  exact (LinearMap.injective_toMatrixOver_mulVec ..).mpr
    ((X.isCart_bc _).bijective_pullB ..).1

variable [ForgetToQ]

theorem geometric (hK : K ≤ qbar) (hs : LandsIn s K)
    {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : X.Frames s i n) :
    R.Geometric (R.obj r) := by
  have : CharZero k := s.charZero
  have : Algebra.IsAlgebraic ℚ k := (hs.mono hK).isAlgebraic
  obtain ⟨Y,f,hf⟩ := ForgetToQ.exists_surj X
  obtain ⟨m,⟨r'⟩⟩ := Y.exists_frames (algebraMap ℚ ℂ) i
  exact .subquotient (R.geometric_rat r')
    (.of_epi (hR.along hs f (Subsingleton.elim ..) r' r)
      ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf _ _ _ _)))

theorem reading (hK : K ≤ qbar) (hs : LandsIn s K) :
    IsNori s ≤ R.Geometric.Reading (R.reader s) := by
  refine RSys.Pred.generate_le ?_ (R.closed.reading ..)
  rintro n _ _ _ ⟨X,i,b,rfl⟩
  let r := Frames.ofB b
  exact ⟨_, hR.reads hs r, hR.geometric hK hs r⟩

theorem geometric_eq_readable (hK : K ≤ qbar) (hs : LandsIn s K) :
    R.Geometric = (IsNori s).Readable (R.reader s) :=
  le_antisymm (hR.readable_any hs)
    (R.closed.readable_le (hR.reading hK hs))

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Natural
