module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.FineryPD
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-!
# Film changes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open uBranch

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a t l m : ℕ} {T : Space R.k}
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E]
  [MarkerOrientationLaws R.p R.k R.n R.E]

namespace Film
variable (F : Film S i T) (h : marked.MapsBounded F.path a)
    (r : MarkRange (S.profile i).word a t l) (ht : BRep T.toPt)
    {d : ℤ} (g : ∀ l, (gloss S i l).Strong d)

include ht g
include h r in
lemma leg_rep : BRep (F.leg t l) :=
  (g l).rep.of_comp (project_rep r h ht)

include h r in
lemma level (x : Op T.toPt) :
    (gloss S i l).thenAs (F.scan t l x) rfl = pd t l F.path x :=
  (g l).then_divide (F.leg_rep h r ht g) rfl _

lemma changes [FlatBasic R.k] [AffineEtaleAPI R.k]
    [MarkerAPI R.p R.k R.n R.E] [RiseLaw R.p R.k R.n R.E] [Refinery R.p R.k R.n R.E] :
    F.Changes where
  level h r := F.level h r ht g
  rise {a t l m} h r e := by
    have s := (MarkerAPI.atlas_cart h r e).flip
    have b : IsPullback (drop S i e) prod.fst prod.fst (returnLeg.lower _ _ _ e) :=
      (prod.map_fst_pb _ _).flip
    refine ⟨.of_bot (by exact s) (prod.hom_ext (lowerOver_project F.path le_rfl e) rfl) b, fun x => ?_⟩
    have gb : (gloss S i l).base b = gloss S i m := Op.base_base ..
    unfold scan
    erw [(g l).divide_base (F.leg_rep h r ht g) _ b _ rfl s, gb, rise_pd r h ht e]
  lower {a t u l} h r r' e := by
    have s := Refinery.lower h r' r e
    have ep : lowerOver F.path e le_rfl ≫ F.leg t l = F.leg u l := prod.hom_ext s.project rfl
    refine ⟨s.finite,s.etale,ep,fun x => ?_⟩
    have irep : BRep (lowerOver F.path e (le_refl (l : ℕ∞))) :=
      (F.leg_rep h r ht g).of_comp (by
        rw [ep]
        exact F.leg_rep h r' ht g)
    apply (g l).cancel (F.leg_rep h r' ht g) rfl
    erw [← Op.assoc _ _ _ (g l).rep (F.leg_rep h r ht g) irep rfl s.project,
      F.level h r ht g, F.level h r' ht g]
    exact polish_pd r h r' h ht s x

end Film

theorem reframes
    [FlatBasic R.k] [AffineEtaleAPI R.k]
    [MarkerAPI R.p R.k R.n R.E] [RiseLaw R.p R.k R.n R.E] [Refinery R.p R.k R.n R.E]
    (L : SlotLevel (S.profile i).word) (f : T ⟶ Packet S i L.a)
    {d : ℤ} (g : S.auxOrient.Strong d) (ht : BRep T.toPt)
    (hs : Speaks L) : Reframes L f := by
  let F := film f
  let b := f ≫ prod.fst
  let j := bounded.ι R.p R.k R.σ (S.profile i).word L.a
  have e : b ≫ j = F.path := rfl
  have h : marked.MapsBounded F.path L.a :=
    bounded.ι_mapsBounded.comp b
  have G l : (Film.gloss S i l).Strong d := g.base _
  have sq : IsPullback (boxFilm L f) (portal L.t L.l F.path) (spanN L f) (𝟙 _) := by
    refine .of_right ?_ (by rfl) (span_pb L f)
    have side : IsPullback prod.fst (spanMap L) (portal L.t L.l j) (prod.map prod.fst (𝟙 _)) :=
      Op.sidecar_pb (L.spine R.p R.k R.σ ≫ returnLeg.base ..) (pb.snd ..) _
    refine .of_right ?_ (by rfl) side
    exact pb_map_portal _ _ b e
  have := sq.isIso_fst_of_isIso
  have so : (orientN L f).base sq = orient L.t L.l F.path := by
    unfold orientN spanOrient
    erw [Op.base_base, Op.base_base]
    exact MarkerOrientationLaws.base L.range bounded.ι_mapsBounded b e
  have s : IsPullback (boxFilm L f) (F.leg L.t L.l) (narrow L f) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  refine ⟨h, F.changes ht G, inferInstance, s, fun x => ?_⟩
  have r := returnLeg.strong_orient (S.profile i).word L.l (latSpace.F R.p R.k R.n 1 R.σ) (𝟙 _)
  let l := F.leg L.t L.l
  have k := F.leg_rep h L.range ht G
  have c := hs.calibrated.base f (span_pb L f)
  have q := Op.poincare_rep hs.room c ht
  apply hs.room.cancel k rfl
  have st : IsPullback (boxFilm L f) (l ≫ far L) (farN L f) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  have sp := ht.base (prod.isPullback T (latSpace R.p R.k R.n R.E))
  have eq := congrArg (fun z => z.base st) (Op.poincare_rule hs.room c ht x)
  have br : IsPullback (𝟙 _) (far L) (far L) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  have bp : IsPullback (𝟙 _) (prod.snd : T ×ₛ latSpace R.p R.k R.n R.E ⟶ _) prod.snd (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  erw [Op.thenAs_base _ _ hs.room.rep q br s rfl st,
    Op.thenAs_base _ _ sp c.rep bp sq rfl st,
    Op.base_id, Op.base_id, so] at eq
  apply eq.trans
  unfold roomOrient
  erw [Op.assoc _ _ _ r.rep (G L.l).rep k _ _ rfl rfl, F.level h L.range ht G]
  exact (pd_rule L.range h ht x).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
