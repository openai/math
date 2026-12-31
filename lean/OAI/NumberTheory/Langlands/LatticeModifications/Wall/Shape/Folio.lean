module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.MerTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScoreTune
public import OAI.NumberTheory.Langlands.LatticeModifications.Descend

/-!
# Rational and meromorphic frames: an intermediary via bounded Laurent series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.OAI.NumberTheory.Langlands.Witt Scene

variable {R : Roster} (S : Shape R) {F : FieldOver R.toGround} (Q : Osc F)

def boundedTags (i : R.I) : Tags (S.profile i) Q.WB (Witt.Bounded R.p Q.B) where
  perm := R.σ
  frobA := WB.frob.toRingHom
  frob := Witt.Bounded.frob.toRingHom
  frob_algebraMap x := (WB.toBounded_frob x).symm
  tag _ := R.p
  unit _ := by
    rw [map_natCast]
    simpa using Laurent.isUnit_p.map (Witt.Bounded.of (p := R.p) (R := Q.B))

def Folio := (i : R.I) → (S.boundedTags Q i).Framed

namespace Folio

def page (i) : Tags.Hom (S.boundedTags Q i) (S.rationalTags Q.B i) where
  base := WB.witt
  ambient := Witt.Bounded.toLaurent
  square x := (WB.of_witt x).symm
  tag _ := map_natCast WB.witt _
  perm := rfl
  frobA := WB.witt_frob
  frob x := Laurent.ext_digit fun j => by
    change _ = (Laurent.map _ _).digit _
    rw [Laurent.digit_map]
    exact Witt.Bounded.digit_frob x j

def script (i) : Tags.Hom (S.boundedTags Q i) ((residual S F).merTags Q i) where
  base := .id _
  ambient := MF.ofBounded
  square _ := rfl
  tag j := by
    change (R.p : Q.WB) = ((residual S F).overTag Q ⟨i,j⟩).mer
    rw [overTag_residual]
    exact (map_natCast WB.of _).symm
  perm := rfl
  frobA _ := rfl
  frob x := (MF.frob_ofBounded x).symm

lemma page_injective (i) : Function.Injective (Tags.String.map (page S Q i)) :=
  Tags.Hom.descend _ WB.toBounded_injective (fun x b he => by
    apply (WB.exists_toBounded x).mpr
    change Laurent.of b = x.toLaurent at he
    intro j hj
    change x.toLaurent.digit j = 0
    rw [← he,Laurent.digit_of_neg _ hj])

variable {S Q}

def score (x : S.Folio Q) : S.Score Q.B := fun i => (x i).map (page S Q i)
def mer (x : S.Folio Q) : (residual S F).MerTune Q := fun i => (x i).map (script S Q i)

lemma score_lift (x : S.Score Q.B) (v : S.Matrices Q.WB)
    (hv : Matrices.map WB.witt v = x.data)
    (g : R.I → Gauge R.n R.E (Witt.Bounded R.p Q.B))
    (hg : ∀ i, Gauge.map Witt.Bounded.toLaurent (g i) = x.close i) :
    ∃ y : S.Folio Q, y.score = x ∧ y.mer.data = v ∧ ∀ i, (y i).close = g i := by
  let y : S.Folio Q := fun i => ⟨v i,g i,
    (page S Q i).lift_lang Witt.Bounded.toLaurent_injective (x i) (congrFun hv i) (hg i)⟩
  exact ⟨y,Score.ext hv (funext hg),rfl,fun _ => rfl⟩

end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
