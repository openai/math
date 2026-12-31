module

public import OAI.NumberTheory.Langlands.AG.UnivOpen.Broad
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze.Draft
import OAI.NumberTheory.Langlands.AG.Space.External

/-! # Openness of layer transitions -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Space

variable {R : Roster} (S : Shape R)

lemma Shape.atlas_zero_iso : IsIso (toPt (S.atlas 0)) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ⟨?_,fun _ => ⟨(1 : S.Matrices _),rfl⟩⟩
  intro x y _
  apply Matrices.ext_block
  intro b
  apply Gauge.matrix_injective
  exact Subsingleton.elim _ _

private lemma meadow_open (G : Ground) (ι : Type) :
    UnivOpen (toPt (G.meadow ι)) := by
  refine UnivOpen.comp (f := G.meadowPerf ι) (g := toPt _) (.of_isIso _) ?_
  constructor
  intro Z W a b g sq
  obtain rfl : g = toPt Z := Subsingleton.elim _ _
  rw [← sq.isoIsPullback_hom_snd _ _ (prod.isPullback Z _).flip,ptMap_comp']
  exact (Breeze.perfect_affine _ Z ι).isOpenMap.comp (OpenImm.of_isIso _).isOpenMap

lemma Shape.broad_atlas (l : ℕ) : UnivOpen (toPt (S.atlas l)) := by
  rcases eq_or_ne l 0 with rfl|hl
  · rw [Nat.cast_zero]
    have := S.atlas_zero_iso
    exact .of_isIso _
  · have : NeZero l := ⟨hl⟩
    exact (UnivOpen.openImm (reed_open (S := S) (l := l)).2).comp (meadow_open _ _)


lemma Shape.broad_forget {m l : ℕ} (h : (m : ℕ∞) ≤ l) : UnivOpen (S.forget h) := by
  rcases eq_or_ne m 0 with rfl|hm
  · have : IsIso (toPt (S.atlas ↑(0:ℕ))) := by rw [Nat.cast_zero]; exact S.atlas_zero_iso
    apply UnivOpen.cancel_etale (g := toPt _)
    · exact S.broad_atlas l
    · exact (OpenImm.of_isIso _).etale
  · have hml : m ≤ l := by exact_mod_cast h
    have : NeZero m := ⟨hm⟩
    have : NeZero l := ⟨by omega⟩
    exact (meadow_open _ _).base (S.extraSquare h (1 : S.Matrices _)).flip

variable {S} {O P : Layer S}

lemma Layer.Valid.broad (h : O.Valid) : UnivOpen O.forget := by
  obtain ⟨_,p,hp,hs⟩ := h.charted.atlas
  exact (UnivOpen.etale (h.etale hp)).of_comp hs

lemma Layer.Map.broad (f : O.Map P) (ho : O.Valid) (hp : P.Valid) (he : f.e = 1) :
    UnivOpen f.map := by
  obtain ⟨_,p,hp',hs⟩ := hp.charted.atlas
  refine UnivOpen.cancel_chart ?_ hp'.etale hs (hp.etale hp')
  have eq : f.map ≫ P.forget = O.forget ≫ prod.map (𝟙 _) (S.forget f.le) := by
    refine Space.hom_ext fun _ x => Prod.ext ?_ (f.base x)
    exact (f.t x).trans (by erw [he,R.toGround.ram_one];rfl)
  rw [eq]
  exact ho.broad.comp ((S.broad_forget f.le).base (prod.map_snd_pb _ _))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
