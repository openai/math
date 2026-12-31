module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AuxSlice

/-!
Auxiliary pages
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open Ground _root_.OAI.NumberTheory.Langlands.Witt Profile

abbrev Side (j : S.Aux) := (S.auxStep j).UpperIdx
def stroke (j : S.Aux) (b : S.Side j) : S.Rung :=
  toRung ⟨j.1,.inr j.2,b⟩

namespace Window
variable {S} (x : S.FullMat (baseAlg R.k)) (j : S.Aux) (m : ℕ)
abbrev side := overlook x m ≫ S.trimAccent m ≫ pi.π _ j
-- reduction to k for full matrix over core
def shade {A : R.Alg} (x : S.FullMat A) :=
  Gauge.map ((core.proj _ _).hom.toRingHom.comp WittVector.constantCoeff)
    ((x j.1).before (.inr j.2))

lemma shade_map {B : R.Alg} (φ : A ⟶ B) (x : S.FullMat A) :
    shade j (Matrices.map (wmap φ) x) = Gauge.map φ.hom.toRingHom (shade j x) := by
  unfold shade
  change Gauge.map _ (Gauge.map _ _) = _
  rw [← Gauge.map_comp_apply,← Gauge.map_comp_apply]
  congr 2
  ext w
  simp only [RingHom.comp_apply,wmap]
  refine (congrArg _ (WittVector.map_coeff _ _ 0)).trans ?_
  exact congrArg (fun f : _ ⟶ B => f.hom (WittVector.constantCoeff w)) (core.map_proj _ _)

abbrev tint (S : Shape R) (j : S.Aux) (m : ℕ) : S.balcony m ⟶ R.meadow (S.Side j) :=
  prod.fst ≫ meadow.reindex (S.stroke j)

lemma shade_foyer (z : S.balcony m A) :
    shade j (foyer x z) =
      Gauge.map (algebraMap R.k A) (shade j x) *
        (S.auxStep j).upper ((tint S j m ≫ R.meadowFlat _).app z).2 := by
  change _ = Gauge.map (fromBase A).hom.toRingHom _ * _
  rw [← shade_map,← launch]
  unfold shade
  change Gauge.map _ (_ * Step.upper _ _) = _
  rw [map_mul,Step.map_upper]
  congr 2
  funext i
  rw [comp_app, meadowFlat_app]
  exact congrArg (core.proj _ A) (WittVector.teichmuller_coeff_zero R.p (z.1 (S.stroke j i)))

lemma side_proj (z : S.balcony m A) :
    (perfection.proj ..).app ((side x j m).app z) = Far.dimmer
      (MatUnit.map (algebraMap R.k A) (shade j x ()) *
        (S.auxStep j).upper ((tint S j m ≫ R.meadowFlat _).app z).2 ()) := by
  refine Eq.trans (b:=Far.dimmer (shade j (foyer x z) ())) ?_ ?_
  case refine_2 => rw [shade_foyer]; rfl
  change (perfection.proj ..).app ((S.auxSlot j).map _ (S.lamp ..)) = _
  rw [Hom.naturality,proj_lamp,backLamp,Far.map_dimmer]
  rfl

lemma stroke_inj : Function.Injective (S.stroke j) := by
  intro a b e
  cases bijective_toRung.1 e
  rfl

open Classical in
def sideSpace : R.meadow (S.Side j) ⟶ R.meadow S.Rung where
  app z b := if h : b ∈ Set.range (S.stroke j) then z h.choose else 0
  naturality φ z := by
    funext b
    unfold meadow
    dsimp
    split
    · rfl
    · exact (map_zero (core.map R.p φ).hom).symm

abbrev sideTint : R.meadow (S.Side j) ⟶ S.balcony m :=
  prod.lift (sideSpace j) (toPt _ ≫ R.still m)

lemma tint_section : sideTint j m ≫ tint S j m = 𝟙 _ := by
  ext A z
  funext b
  change (sideSpace j).app z (S.stroke j b) = z b
  unfold sideSpace
  dsimp
  split
  · rename_i h
    rw [stroke_inj j h.choose_spec]
  · rename_i h; exact (h ⟨b,rfl⟩).elim

abbrev torch := sideTint j m ≫ side x j m

lemma torch_side [ZariskiSep (S.auxSlot j)] : tint S j m ≫ torch x j m = side x j m := by
  refine PerfectLocal.hom_ext R.p fun A _ z => ?_
  apply (perfection.proj_bijective R.p).1
  rw [torch,comp_app,comp_app,side_proj,side_proj,← comp_app,
    ← Category.assoc,tint_section,Category.id_comp]
  rfl

def flare : S.AuxSlice j (R.meadowFlat _) (torch x j m) where
  pe := R.meadow_pe
  g := shade j x ()
  target y := by
    rw [torch,comp_app,side_proj,← comp_app,← Category.assoc,tint_section,Category.id_comp]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [FlatBasic R.k] [R.Basis] [AuxSliceLaw R]

lemma torch_canvas (b : BRep (toPt (S.auxSlot j))) :
    Canvas (S.auxOrientSlot j) (R.meadowOp _) (torch x j m) := by
  obtain ⟨h,r⟩ := AuxSliceLaw.chart _ (flare x j m)
  refine ⟨h,?_,b⟩
  exact (Op.post_bijective (Basis.ordinary _).rep (Basis.core_equiv _) rfl).1
    (r.trans R.meadow_post.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window
