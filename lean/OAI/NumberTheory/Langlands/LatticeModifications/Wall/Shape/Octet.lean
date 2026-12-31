module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Leave
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-!
# Slot and auxiliary separation

The fiber over the standard lattice of a hall is a product. We record
the pullback squares and the behavior of the orientation.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)

namespace Octet
variable {Y : R.I → Space R.k} (f : ∀ i, Y i ⟶ latSpace R.p R.k R.n R.E)

abbrev fiber (i : R.I) := pb (f i) (latSpace.stdHom ..)

lemma tuple_pb :
    IsPullback (pi.map fun i => pb.fst (f i) (latSpace.stdHom ..))
      (toPt _) (pi.map f) R.standard := by
  exact (center_pb _).paste_horiz (pi.map_pb fun i => pb.isPullback ..)

abbrev root : S.hall Y ⟶ R.bases := prod.fst ≫ pi.map f
abbrev obj := pb (root S f) R.standard

def voice : obj S f ⟶ Space.pi (fiber f) :=
  pi.lift fun i => pb.lift (pb.fst .. ≫ S.hallSlot _ i) (toPt _)
    (congrArg (· ≫ pi.π _ i) (pb.condition (root S f) R.standard))

def accent : obj S f ⟶ S.auxiliary := pb.fst .. ≫ prod.snd

lemma split :
    IsPullback (voice S f) (accent S f) (toPt _) (toPt _) := by
  have h : IsPullback (pb.fst (root S f) R.standard) (voice S f) prod.fst
      (pi.map fun i => pb.fst ..) :=
    .of_bot (pb.isPullback ..) rfl (tuple_pb f)
  exact (h.paste_horiz (prod.isPullback _ _).flip).flip

variable [BM (Space R.k)] [Biv (Space R.k)]

lemma oriented (a : ∀ i, Op (f i)) (b : Op S.auxiliary.toPt)
    (ra : ∀ i, BRep (f i)) (rb : BRep S.auxiliary.toPt) :
    let x := b.base (prod.isPullback R.bases S.auxiliary).flip
    let y := (Op.family a).base (prod.map_fst_pb (pi.map f) S.auxiliary)
    let c := Op.tuple fun i => (a i).base (pb.isPullback (f i) (latSpace.stdHom ..))
    (x.thenAs y (show _ = root S f from rfl)).base (pb.isPullback _ R.standard) =
      b.thenAs (c.base (split S f)) rfl := by
  intro x y c
  let j := prod.lift (toPt S.auxiliary ≫ R.standard) (𝟙 _)
  have h : IsPullback j (toPt _) prod.fst R.standard :=
    .of_right (by exact .id_horiz _) rfl (prod.isPullback _ _).flip
  have d : pb.fst (root S f) R.standard ≫ prod.map (pi.map f) (𝟙 _) =
      accent S f ≫ j := by
    exact prod.hom_ext (pb.condition ..) rfl
  have t := IsPullback.of_bot (pb.isPullback ..) d h
  refine (Op.thenAs_base x y (k := root S f) (e := rfl)
    (rb.base (prod.isPullback _ _).flip) ((BRep.pi_map ra).base (prod.map_fst_pb _ _)) h t
    (r := toPt _) rfl (pb.isPullback ..)).trans ?_
  have e : x.base h = b := by
    dsimp [x]
    rw [Op.base_base]
    exact Op.base_id _
  have e' : y.base t = c.base (split S f) := by
    dsimp only [c,y,Op.tuple]
    erw [← Op.family_base _ ra]
    rw [Op.base_base,Op.base_base,Op.base_base]
    rfl
  rw [e, e']
  rfl

end Octet

def arenaAccent : S.arena ⟶ S.auxiliary := pb.fst .. ≫ prod.snd

lemma split_arena :
    IsPullback S.plain S.arenaAccent (toPt _) (toPt _) :=
  Octet.split S (fun _ => pb.snd ..)

def trimAccent (m : ℕ∞) : S.trim m ⟶ S.auxiliary := S.seat m ≫ prod.snd

lemma split_trim (m : ℕ∞) :
    IsPullback (S.city m) (S.trimAccent m) (toPt _) (toPt _) :=
  Octet.split S (fun _ => returnLeg.base ..)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E]

def plainOrient (i : R.I) : Op (S.plainSlot i).toPt :=
  ((chain.orient ..).base (pb.isPullback ..)).base (pb.isPullback ..)

variable [JetOrientation R.p R.k R.n R.E]

def cityOrient (m : ℕ) (i : R.I) : Op (S.citySlot m i).toPt :=
  (S.retOrient m i).base (pb.isPullback ..)

variable [ChainOrientationLaws R.p R.k R.n R.E] [TrimOrientLaws R]

lemma arenaOrient_split : S.arenaOrient =
    S.auxOrient.thenAs ((Op.tuple S.plainOrient).base S.split_arena) rfl :=
  Octet.oriented S _ _ _ (fun i => (chain.src_proper R.p R.k (S.profile i).word).rep.base (pb.isPullback ..))
    (TrimOrientLaws.aux S).rep

variable [JetOrientationLaws R.p R.k R.n R.E]

lemma trimOrient_split (m : ℕ) : S.trimOrient m =
    S.auxOrient.thenAs ((Op.tuple (S.cityOrient m)).base (S.split_trim _)) rfl :=
  Octet.oriented S _ _ _ (fun _ => (returnLeg.strong_orient ..).rep)
    (TrimOrientLaws.aux S).rep

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
