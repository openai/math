module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining

/-! # Recovery of layers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : R.Alg}

lemma Reed.eq_of_wet (r : Reed S) {x y : r.layer.space A}
    (hb : r.layer.forget.app x = r.layer.forget.app y)
    (he : ∀ {B : R.Alg} (φ : A ⟶ B), R.line.map φ (r.layer.t.app x) = (0 : R.Coord B) →
      r.layer.space.map φ x = r.layer.space.map φ y) :
    x = y := by
  apply r.wet.injective
  refine Wet.ext (congrArg Prod.fst hb) (congrArg Prod.snd hb) ?_
  intro B φ e e'
  have h : (r.wet x).map φ = (r.wet y).map φ := by
    erw [← r.wet_map,← r.wet_map]
    exact congrArg r.wet (he _ e)
  have hx : R.line.map (𝟙 B) ((r.wet x).map φ).t = (0 : R.Coord B) :=
    (R.line.map_id _).trans e
  exact r.y_congr h (h:=hx) (h':= by rwa [← h])


namespace Layer

variable (O : Layer S)

lemma recover_base (x : O.space A) :
    O.reed.layer.forget.app (O.recover.map.app x) = O.forget.app x :=
  Prod.ext ((O.recover.t x).trans (R.ram_one _))
    ((O.recover.base x).trans (S.forget_refl _))

lemma recover_sp (x : O.sp A) :
    O.reed.openDry.app (O.recover.sp.app x) = x :=
  congrArg (fun f => f.app x) ((Reed.Map.refl O.reed).sp 1)


lemma recover_sp' (y : O.reed.layer.sp A) :
    O.recover.sp.app (O.reed.openDry.app y) = y :=
  O.reed.dry_injective (O.recover_sp _)


lemma recover_iso [LiningAPI R] (ho : O.Valid) : IsIso O.recover.map := by
  let r := O.reed
  obtain ⟨G,hG,hs⟩ := LiningAPI.lift ho r.layer.forget r.layer.spIncl
    (r.openDry ≫ O.spIncl) (by
      ext A x : 2
      let y : O.sp A := r.openDry.app x
      exact Prod.ext (y.2.trans x.2.symm) (r.dry_over x))
    (fun h => Subtype.ext h) (fun y hy => ⟨⟨y,hy⟩,rfl⟩)
  have hb {A : R.Alg} (x : r.layer.space A) :
      O.forget.app (G.app x) = r.layer.forget.app x := congrArg (fun f => f.app x) hG
  have hg {A : R.Alg} (x : r.layer.sp A) :
      G.app x.val = (r.openDry.app x).val := congrArg (fun f => f.app x) hs


  refine ⟨G,?_,?_⟩
  · ext A x : 2
    symm
    refine LiningAPI.ext ho ((hb _).trans (O.recover_base x)).symm ?_
    intro B φ _ e
    let y : O.sp B := ⟨_,(O.t.naturality φ x).trans e⟩
    rw [← Space.Hom.naturality (O.recover.map ≫ G)]
    exact ((hg (O.recover.sp.app y)).trans (congrArg Subtype.val (O.recover_sp y))).symm
  · ext A x : 2
    symm
    refine r.eq_of_wet ((O.recover_base _).trans (hb x)).symm ?_
    intro B φ e
    let y : r.layer.sp B := ⟨_,(r.layer.t.naturality φ x).trans e⟩
    rw [← Space.Hom.naturality (G ≫ O.recover.map)]
    exact ((congrArg O.recover.map.app (hg y)).trans
      (congrArg Subtype.val (O.recover_sp' y))).symm

end Layer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

