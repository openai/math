module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic.Festival

/-! # Card from a track
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open DG Emission Supply PIT Stereo Pair Illum Exchange Borealis Permafrost
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {F : Face} {r : f.records I} {e : Spool f U}
variable {O : Objective (f.years I) U F r}
  {a : O.Scope} {g : Focus O} {d n : ℕ}
variable (k : Mount e g) (r' : Illum.Lens g) (o : a.Open)
variable {p : Pair.Plate d n}

abbrev card (t : Beamlet O d) (h : t.SafeOn a p) :
    Card (k.hall r' o) :=
  ⟨_, _, _, (k.setup r' o).mosaic (t.band r' h)⟩

lemma valid (s : Perspective g) (t : Beamlet O d) (h : t.SafeOn a p)
    {P} (ok : t.Eligible p P) :
    (card k r' o t h).Valid p.budget P :=
  let fit := s.fits _ r' h ok
  ⟨(k.setup r' o).passes fit.matchesWire, fit.projects⟩

variable {w v : Qty} {z b : O.D} (t : Track O d w z v b) (h : t.SafeOn a p)

omit [Db.Law] in
lemma label_zero :
    O.label (Beamlet.tile h p.zero).p = O.head.label w z := by
  change O.head.label (t.w _) (t.fee _) = _
  simp [t.width, t.yaw]

lemma peer (s : Perspective g) (i : a.Eye) (wi : i.w = w) (zi : i.fee = z) :
    Nonempty (AI ((k.hall r' o).view i)
      ((k.hall r' o).view ((card k r' o t.toBeamlet h).m.tile p.zero))) := by
  let j := Beamlet.tile h p.zero
  refine s.peer (p := i.p) (q := j.p) ?_ (i.rank.trans j.rank.symm)
  rw [label_zero]
  exact congrArg₂ _ wi zi

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
