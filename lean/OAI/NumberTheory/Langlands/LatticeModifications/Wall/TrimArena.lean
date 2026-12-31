module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient

/-! # Forgetting the return frame -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)

abbrev arenaSlot (i : R.I) :=
  pb (chain.src R.p R.k (S.profile i).word) (latSpace.F R.p R.k R.n 1 R.σ)

abbrev uArena := S.hall S.arenaSlot

def footing : S.uArena ⟶ R.bases :=
  prod.fst ≫ pi.map fun _ => pb.snd ..

def retreat (m : ℕ∞) : S.uTrim m ⟶ S.uArena :=
  S.hallMap (fun _ => returnLeg.drop ..)

@[reassoc (attr := simp)]
lemma retreat_footing (m : ℕ∞) : S.retreat m ≫ S.footing = S.foot m := rfl

abbrev arena := pb S.footing R.standard

def leave (m : ℕ∞) : S.trim m ⟶ S.arena :=
  pb.lift (S.seat m ≫ S.retreat m) (toPt _) ((Category.assoc ..).trans (S.seat_foot m))

@[reassoc]
lemma leave_fst (m : ℕ∞) : S.leave m ≫ pb.fst .. = S.seat m ≫ S.retreat m := rfl

lemma pb_leave (m : ℕ∞) :
    IsPullback (S.seat m) (S.leave m) (S.retreat m) (pb.fst ..) :=
  .of_bot (by rw [retreat_footing]; exact pb.isPullback ..) rfl (pb.isPullback ..)

@[reassoc]
lemma descendTrim_retreat {m n : ℕ∞} (h : m ≤ n) :
    S.descendTrim h ≫ S.retreat m = S.retreat n := rfl

@[reassoc]
lemma lowerTrim_leave {m n : ℕ∞} (h : m ≤ n) :
    S.lowerTrim h ≫ S.leave m = S.leave n := rfl

section
variable [BM (Space R.k)] [Biv (Space R.k)] [JetOrientation R.p R.k R.n R.E]

def retreatOrient (m : ℕ) : Op (S.retreat m) :=
  (Op.family (fun _ => returnLeg.orientDrop ..)).base (prod.map_fst_pb _ _)

def leaveOrient (m : ℕ) : Op (S.leave m) :=
  (S.retreatOrient m).base (S.pb_leave m)

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [ChainOrientation R.p R.k R.n R.E]

def footingOrient : Op S.footing :=
  (S.auxOrient.base (prod.isPullback R.bases S.auxiliary).flip).thenAs
    ((Op.family fun _ => (chain.orient ..).base (pb.isPullback ..)).base
      (prod.map_fst_pb _ _)) rfl

def arenaOrient : Op S.arena.toPt :=
  S.footingOrient.base (pb.isPullback ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Shape AG Space
variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]

class ArenaLaws : Prop where
  proper (S : Shape R) : BProper S.footing
  strong (S : Shape R) : S.footingOrient.Strong (-S.dim : ℤ)
  retreat (S : Shape R) (m : ℕ) : (S.retreatOrient m).Strong (-R.jetDimens m : ℤ)
  leave (S : Shape R) (m : ℕ) : (S.leaveOrient m).Homotopy (-R.jetDimens m : ℤ)
  composite (S : Shape R) (m : ℕ) :
    S.footingOrient.thenAs (S.retreatOrient m) (S.retreat_footing m) = S.footOrient m

namespace Shape
variable {R} [ArenaLaws R] (S : Shape R)

lemma proper_arena : BProper S.arena.toPt :=
  (ArenaLaws.proper S).base (pb.isPullback ..)

lemma good_arena [Good (pt R.k)] : Good S.arena :=
  S.proper_arena.rep (.id_horiz _)

lemma arenaOrient_comp (m : ℕ) :
    S.arenaOrient.thenAs (S.leaveOrient m) (show _ = toPt _ from rfl) = S.trimOrient m := by
  have e := Op.thenAs_base S.footingOrient (S.retreatOrient m) (e := S.retreat_footing m)
    (ArenaLaws.proper S).rep (ArenaLaws.retreat S m).rep
    (pb.isPullback ..) (S.pb_leave m) (r := toPt _) rfl
    (show IsPullback (S.seat m) _ (S.foot m) R.standard from pb.isPullback ..)
  rw [ArenaLaws.composite] at e
  exact e.symm

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
