module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Gallery

/-!
# The strip with smaller support
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Action

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {X Y Z T : Space k} {p : Y ⟶ X} {q : Y ⟶ Z} {G : GD X}

def cable (P : G.Action p) (h : ∀ {A} (a : G.arr A) (y : Y A) e,
    q.app (P.act a y e) = q.app y) (f : T ⟶ Z) :
    G.Action (pb.fst q f ≫ p) where
  act a y e := ⟨(P.act a y.val.1 e,y.val.2), (h ..).trans y.2⟩
  app_act _ _ _ := P.app_act ..
  act_map _ _ _ _ := Subtype.ext (Prod.ext (P.act_map ..) rfl)
  act_id _ _ _ := Subtype.ext (Prod.ext (P.act_id ..) rfl)
  act_comp a b y h e := Subtype.ext (Prod.ext (P.act_comp a b y.val.1 h e) rfl)

end OAI.NumberTheory.Langlands.AG.GD.Action

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
open Set _root_.CategoryTheory AG Space

variable {R : Roster}
  {S : Shape R} {i : R.I} {a : ℕ}

variable (L : SlotLevel (S.profile i).word) {T : Space R.k} (f : T ⟶ Packet S i L.a)

abbrev narrowSpace : Space R.k := pb (target L) f
abbrev entrance : narrowSpace L f ⟶ Strip L := pb.fst ..
abbrev narrow : narrowSpace L f ⟶ Room L := entrance L f ≫ mark L
abbrev farN := narrow L f ≫ far L

abbrev curtain : (roomAct L).gd.Action (narrow L f) :=
  (hanging L).cable (q := target L) (fun _ _ _ => rfl) f

lemma enters : (curtain L f).Equivariant (hanging L) (GD.refl _) (entrance L f) where
  over _ := rfl
  act _ _ _ := rfl

abbrev spanN := prod.lift (pb.snd ..) (farN L f)

lemma span_pb : IsPullback (entrance L f) (spanN L f)
    (spanMap L) (prod.map f (𝟙 _)) := by
  refine .mk' (prod.hom_ext (pb.condition ..) rfl) ?_ ?_
  · intro _ _ _ e e'
    have := congrArg (· ≫ prod.fst) e'
    exact pb.hom_ext e this
  · intro _ a b e
    have e₁ := congrArg (· ≫ prod.fst) e
    have e₂ := congrArg (· ≫ prod.snd) e
    exact ⟨pb.lift a (b ≫ prod.fst) e₁,rfl,prod.hom_ext rfl e₂⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

def orientN : Op (spanN L f) := (spanOrient L).base (span_pb L f)

def readN : Op T.toPt →ₗ[ℚ] Op (narrow L f) := Op.poincare (roomOrient L) (orientN L f)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
