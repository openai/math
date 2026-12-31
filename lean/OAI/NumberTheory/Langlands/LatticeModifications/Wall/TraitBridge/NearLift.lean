module

public import OAI.NumberTheory.Langlands.AG.Collar
public import OAI.NumberTheory.Langlands.LandingGeo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain

/-!
# Lifting close to a cut over the trait patch
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open Langlands

open _root_.CategoryTheory Langlands.AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open ThinPatch Set TopologicalSpace

variable {b : TraitPoint S} {X W : Space R.k}

variable [ChartDimAPI R.k]

lemma special_compact {q : X ⟶ R.line} {f : W ⟶ X} {a : W ⟶ Spec b.B}
    (hb : b.Admissible) (hx : Charted X) (sq : IsPullback f a q (ofPoint b.t)) :
    ∀ s, s ⊆ (locus (((dial R).over q).over f))ᶜ → IsCompact s := by
  obtain ⟨r,e⟩ := hb.origin (baseAlg R.k)
  let o := ptIso R.k
  let j := o.hom ≫ Spec.map r
  have eq : j ≫ ofPoint b.t = R.origin := by
    apply hom_ext
    intro A x
    change R.line.map (r ≫ o.hom.app x) b.t = _
    erw [Space.map_comp,e]
    exact R.zero_map _
  have or : ClosedImm R.origin :=
    .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) R.isAffine_line.qcSepScheme.separated
  have c := or.base (pb.isPullback q R.origin).flip
  let i := sq.lift (pb.fst q R.origin) (pb.snd _ _ ≫ j)
    (by rw [Category.assoc, eq]; exact (pb.isPullback ..).w)
  have hd : (locus (((dial R).over q).over f))ᶜ ⊆ range (ptMap i) := by
    intro p
    induction p using Pt.inductionField with | point K x =>
      intro h
      have z : q.app (f.app x) = (0 : R.Coord (CommAlgCat.of _ K)) :=
        dial_zero (not_not.mp ((point_locus _ x ⊥).not.mp h))
      let y : pb q R.origin (CommAlgCat.of _ K) := ⟨(f.app x,()),z⟩
      have e₁ : f.app (i.app y) = f.app x := by
        change (sq.lift _ _ _ ≫ f).app y = _
        rw [sq.lift_fst]; rfl
      have e₂ : i.app y = x :=
        sq.app_ext e₁ (hb.unique_origin
          ((sq.w_app _).symm.trans (by rw [e₁,z])) ((sq.w_app _).symm.trans z))
      exact ⟨point y ⊥, by rw [ptMap_point,e₂]⟩
  intro s hs
  have := hx.noetherian
  have k : IsCompact (ptMap i ⁻¹' s) :=
    c.pt.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)
  exact image_preimage_eq_of_subset (hs.trans hd) ▸ k.image (continuous_ptMap _)

lemma mesh (hx : Charted X) : Latticed X := by
  intro x
  obtain ⟨U,p,h,s⟩ := hx.atlas
  have := h.domain.qcSepScheme
  exact Latticed.point_scheme h.etale (s x)

namespace Dock

variable (b) (f : X ⟶ O.space)

abbrev Patch := pb (f ≫ O.t) (ofPoint b.t : Spec b.B ⟶ R.line)

abbrev lead : Patch b f ⟶ X := pb.fst ..

abbrev dst : Patch b f ⟶ O.space := lead b f ≫ f

abbrev mark : Param (Patch b f) := ((dial R).over O.t).over (dst b f)

def turn (a : W ⟶ X) : Patch b (a ≫ f) ⟶ Patch b f where
  app w := ⟨(a.app w.val.1,w.val.2),w.property⟩
  naturality _ _ := Subtype.ext (Prod.ext (a.naturality ..) rfl)

variable {b f} [IsPerfect R.p R.line]

omit [ChartDimAPI R.k] in
lemma setup (hb : b.Admissible) (f : X ⟶ O.space) :
    Setup R.p (((dial R).over O.t).over f) (lead b f) :=
  hb.setup.base (pb.isPullback (f ≫ O.t) _).flip

variable {Y : Relative O b.backdrop} {Z : Landing Y} {ι : Type}

omit [IsPerfect R.p R.line] in
private lemma small (hb : b.Admissible) (hx : Charted X) (z : Z.Good) :
    ∀ s, s ⊆ (locus ((mark b f).over (pb.snd Z.map (dst b f))))ᶜ → IsCompact s := by
  let G := pb Z.map f
  let H := pb Z.map (dst b f)
  let g := pb.snd Z.map f ≫ f ≫ O.t
  let j : H ⟶ G :=
    { app := fun x => ⟨(x.val.1,x.val.2.val.1),x.property⟩
      naturality := fun _ _ => rfl }
  have sq : IsPullback j (pb.snd _ _ ≫ pb.snd ..) g (ofPoint b.t) := by
    refine isPullback_of_app (hom_ext fun _ x => x.val.2.property) ?_ ?_
    · intro A x y e h
      exact Subtype.ext (Prod.ext (congrArg (fun u => u.val.1) e)
        (Subtype.ext (Prod.ext (congrArg (fun u => u.val.2) e) h)))
    · intro A x r e
      exact ⟨⟨(x.val.1,⟨(x.val.2,r),e⟩),x.property⟩,rfl,rfl⟩
  have e := special_compact hb (z.charted.pb hx z.layer.charted Z.map f) sq
  have q : (mark b f).over (pb.snd Z.map (dst b f)) = ((dial R).over g).over j := by
    have ext : ∀ p q : Param H, (∀ ⦃A⦄ (x : H A), p.val x = q.val x) → p = q := by
      rintro ⟨v,_,_⟩ ⟨w,_,_⟩ h
      have : @v = @w := by funext A x; exact h x
      subst w; rfl
    exact ext _ _ (fun _ _ => rfl)
  rw [q]
  exact e

/-- Given lifts on a specified cut of the trait patch, obtain lifts for all
polynomial spaces mapping in close enough, where closeness is tested on the patch. -/
theorem lift [AmpleAPI] (api : HasSchemeRed R.k) (hb : b.Admissible)
    (hx : Charted X) (z : Z.Good) {u : ι → Param (Patch b f)}
    (c : Collar.Cut u (pb.snd Z.map (dst b f))) :
    ∀ᶠ m in atTop, ∀ ⦃W⦄, Charted W → ∀ a : W ⟶ X,
      Collar.Near (mark b f) u m (turn b f a) →
        ∃ g, g ≫ Z.map = a ≫ f := by
  have sq := pb.isPullback Z.map (dst b f)
  have rep := z.projective.rep
  have sep := (z.projective.polarized.choose_spec).separated
  have iso : IsoUnit (mark b f) (pb.snd Z.map (dst b f)) := by
    rw [isoUnit_iff,mark,locus_over]
    exact ((isoUnit_iff ..).mp z.projective.iso).base sq
  have := z.layer.charted.isPerfect R.p
  have := z.charted.isPerfect R.p
  have := ((setup hb f).dom (plot hx)).perfect
  have := sq.isPerfect R.p
  have lat := ((mesh hx).of_rep (setup hb f).aff.representable).of_rep (rep.base sq)
  have v := Collar.lift R.p api (rep.base sq) (sep.base sq) (z.projective.uc.base sq)
    lat iso c (small hb hx z)
  filter_upwards [v] with m hm
  intro W w a d
  have h := setup hb (a ≫ f)
  have := w.fpqcSheaf
  have := h.aff.representable.relFpqc.dom
  obtain ⟨g,e⟩ := hm (h.dom (plot w)) (turn b f a) d
  have := z.layer.charted.fpqcSheaf
  have := z.charted.fpqcSheaf
  have r : (g ≫ pb.fst ..) ≫ Z.map = lead b _ ≫ a ≫ f := by
    rw [Category.assoc, sq.w, ← Category.assoc,e]
    rfl
  obtain ⟨_,he,-⟩ := h.desc (plot w) sep _ _ r (fun _ _ hx => z.projective.iso _ hx)
  exact ⟨_,he⟩

end Dock
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
