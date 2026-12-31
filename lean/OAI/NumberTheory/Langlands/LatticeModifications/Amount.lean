module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.LatticeModifications.DropHomotopy
public import OAI.NumberTheory.Langlands.AG.Vent
public import OAI.NumberTheory.Langlands.AG.Cohomology
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Amount of one marked point -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [CommRing k] {T : Space k}

def into (L : Space k) : L ⟶ pt k ×ₛ L := prod.lift L.toPt (𝟙 _)

lemma into_cart (L : Space k) :
    IsPullback (into L) (𝟙 _) prod.snd (𝟙 _) :=
  .mk' rfl (by simp) (by intro X a b e; exact ⟨b, by apply prod.hom_ext <;> simp [into,e]; rfl, rfl⟩)

lemma squash {L : Space k} (i : T ⟶ L) :
    IsPullback (𝟙 T) i (prod.lift T.toPt i) (into L) :=
  .of_bot (.id_horiz i) rfl (into_cart _)

variable [BM (Space k)] [Biv (Space k)]

private lemma prepend_pt {L : Space k} {i : T ⟶ L} (β : Op (prod.lift T.toPt i))
    (r : BRep (prod.lift T.toPt i)) :
    ((Op.unit (pt k)).base (prod.isPullback (pt k) L)).thenAs β (show _ = i from rfl) = β.base (squash i) := by
  erw [← Op.base_id (_root_.OAI.NumberTheory.Langlands.AG.Op.thenAs ..),
    Op.thenAs_base _ _ ((BRep.id _).base (prod.isPullback (pt k) L)) r (into_cart L) (squash i) (r := i) rfl,
    Op.base_base]
  erw [Op.unit_base L.toPt]
  exact Op.unit_thenAs _ (r.base (squash i))

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]

variable (t l) (x : pt k ⟶ marked p k σ w)

/-- The supported return orientation, with point factor suppressed. -/
def returnSeed : Op (project t l x ≫ returnLeg.base ..) :=
  (orient t l x).base (squash _)

/-- Return orientation pushed to the atlas. -/
def deposit : Op (returnLeg.base w l (latSpace.F p k n 1 σ) (𝟙 _)) :=
  (returnSeed t l x).post (project t l x) rfl

def amount : A (pt k) :=
  Vent.mass (latSpace.stdHom ..) (pb.snd ..) (returnLeg.orientDrop ..)
    (deposit t l x)

def portion : Op (project t l x) :=
  pd t l x (Op.unit _)

def crust : A (uAtlas p k σ w l) :=
  (portion t l x).post _ (Category.comp_id _)


variable {t l x}

omit [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E] in
lemma homecoming [MarkerProper p k n E]
    (r : MarkRange w a t l) (hx : marked.MapsBounded x a) :
    BProper (project t l x) :=
  MarkerProper.project r hx (.id _)

variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]

omit [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E] in
lemma vent [DropHomotopy p k n E] :
    Vent (latSpace.stdHom ..) (pb.snd ..)
      (returnLeg.base w l (latSpace.F p k n 1 σ) (𝟙 _)) (returnLeg.orientDrop ..) where
  over := returnLeg.drop_snd ..
  proper := (chain.src_proper ..).base (pb.isPullback ..)
  rep := (returnLeg.strong_orientDrop ..).rep
  fiber := DropHomotopy.drop ..

variable (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
include r hx

omit [JetOrientation p k n E] [ChainOrientation p k n E] [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E] in
lemma returnSeed_strong : (returnSeed t l x).Strong (-(jetDim n E l : ℤ)) :=
  (MarkerOrientationLaws.calibrated r hx).toStrong.base _

lemma then_portion :
    (returnLeg.orient ..).thenAs (portion t l x) rfl = returnSeed t l x :=
  let b := MarkerOrientationLaws.calibrated r hx
  (Op.poincare_rule (returnLeg.strong_orient ..) b (.id _) _).trans (prepend_pt _ b.rep)

lemma portion_degree : (portion t l x).HasDegree (wordDim w) := by
  have s := returnLeg.strong_orient w l (latSpace.F p k n 1 σ) (𝟙 _)
  rw [show (wordDim w : ℤ) = -jetDim n E l - (-wordDim w + -jetDim n E l) by omega]
  apply s.reflect_degree (Op.poincare_rep s (MarkerOrientationLaws.calibrated r hx) (.id _))
    (e := rfl)
  rw [then_portion r hx]
  exact (returnSeed_strong r hx).degree

variable [MarkerProper p k n E]

lemma then_crust :
    (returnLeg.orient ..).thenAs (crust t l x) (Category.id_comp _) = deposit t l x := by
  rw [crust, Op.thenAs_post _ _ (returnLeg.strong_orient ..).rep (homecoming r hx) (.id _)
    _ _ rfl rfl, then_portion r hx]
  rfl

omit [MarkerProper p k n E] in
lemma crust_degree : (crust t l x).HasDegree (wordDim w) :=
  (portion_degree r hx).post _

omit [MarkerOrientationLaws p k n E] in
lemma amount_mass [DropHomotopy p k n E] {m : ℚ}
    (h : amount t l x = m • Op.unit _) :
    HasFiberMass (latSpace.stdHom ..) (pb.snd ..) (returnLeg.orientDrop ..)
      (project t l x) (orient t l x) m :=
  vent.hasFiberMass (squash _) (homecoming r hx) rfl h

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
