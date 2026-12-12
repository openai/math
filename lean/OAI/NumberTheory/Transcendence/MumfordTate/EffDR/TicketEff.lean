module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.FrameEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Record
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
import OAI.NumberTheory.Transcendence.Eff.Vector
import OAI.NumberTheory.Transcendence.Eff.AbData
import OAI.NumberTheory.Transcendence.Eff.Exact
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.EnumCats

/-! # Semideciding the integral certificate

Given the effective chart calculation with trays.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Cube
open Effective

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

@[effect] lemma semi_exactTest [AnSA] [AG] [CellAPI] [BettiCompute] :
    Can (ECELL ℚ X Y, INPUT (f : Y ⟶ X) (i : ℤ), semi (ExactTest f i)) := by
  eff_intro' X Y f i
  eff_change semi
    (Function.Bijective (Cell.pullB (Sp.pt (algebraMap ℚ ℂ)) ℚ i f) ∧
      Function.Bijective (Cell.pullB (Sp.pt (algebraMap ℚ ℂ)) ℤ i f))
  eff

private lemma eff_mapComp_inv [CellAPI] :
    Can (ECAT I J, ERING R, EIDXCELL I A, INPUT F : I ⥤ J, EDIAG J R G,
      getE (A.mapCompIso F G).inv) := by
  eff_intro' I J R A F G +_
  eff_apply CellEff.row _ _ _ (A.mapCompIso F G).inv (fun i => i) _
    (fun i => (A.mapCompIso_inv_spot F G i).toRow)
  all_goals eff

open Effective.CubeEff in
@[effect] lemma eff_rimAug [CellAPI] :
    Can (AXES ι, ECAT J, ERING R, EIDXCELL J A, EDIAG (J × Cube ι) R F,
      getE (rimAug A F)) := by
  eff_intro' ι J R A F +_
  unfold rimAug
  eff_apply CellAPI.comp
  all_goals try eff
  eff_apply eff_mapComp_inv J (J × Cube ι) R A _ F <;> eff

def Frame.Room.Replays {I : Type} [SmallCategory I] {F : Frame I} {L : ℕ}
    (h : F.Room L) (A : Cell I) (p : ℕ) {i : ℤ} (x : (A.map F.U).HD i) : Prop :=
  ∃ z, (A.map F.U).fromForms i ((A.cohAlong _ (h.toForms p)).H i z) = x

class Charts : Prop where
  semiReplays :
    Can (ECAT I, ECFRAME I F, EIDXCELL I A, INPUT L p, ALL h : F.Room L,
      INPUT (i : ℤ) (x : (A.map F.U).HD i), semi (h.Replays A p x))

attribute [effect] Charts.semiReplays

private lemma ticket_test {X : Cell (SchFT ℚ)} {i : ℤ} (r p : ℕ) (x : X.HD i) :
    Ticket r p x ↔
      ∃ (J : Type) (_ : SmallCategory J) (_ : FinCategory J)
        (n L : ℕ) (_ : r ≤ L) (A : Cell J) (F : Frame (J × Cube (Fin n)))
        (_ : F.Cech) (h : F.Room L) (f : A.map (Prod.sectL J Cube.empty ⋙ F.U) ⟶ X),
          ExactTest f i ∧ h.Replays (rim (Fin n) A) p
            (Cell.pullD i (rimAug A F.U) (Cell.pullD i f x)) := by
  constructor
  · rintro ⟨s,hs,c⟩
    exact ⟨_,s.cat,s.fin,s.n,s.L,hs,s.A,s.F,s.cech,s.room,s.map,s.exactTest,c⟩
  · rintro ⟨_,_,_,_,_,large,A,F,g,h,f,e,c⟩
    exact ⟨⟨_,_,_,A,F,g,h,f,e⟩,large,c⟩

class ETicket : Prop where
  search : Can (ECELL ℚ X, INPUT (i : ℤ) (r p : ℕ) (x : X.HD i),
    semi (Ticket r p x))

attribute [effect] ETicket.search

theorem ETicket.assemblyStep [AnSA] [AG] [CellAPI] [BettiCompute] [EDRSemi] [Charts] :
    ETicket where
  search := by
    eff_intro' X i r p x
    rw [ticket_test]
    eff_apply SemiCat.semi_exists
    eff [SemiCat.exists_cell, semi_exists_frame]

end OAI.NumberTheory.Transcendence.IntegralSearch
