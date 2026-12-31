module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Scaffold
public import OAI.NumberTheory.Langlands.AG.SwingStroke

/-! Over a loft, beam and clutch differ by a right translation. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

variable {σ : E ≃ E} {w : List (Step n E)} {X : Space k}
namespace Scaffold
open isoJet hiding comp_app
variable [Finite E] {t l u : ℕ} {f : X ⟶ marked p k σ w}
  (S : Scaffold t l f u) {A : CommAlgCat.{0} k}

abbrev label : S.Slope ⟶ X := pb.snd .. ≫ pb.snd ..

abbrev wire : S.Slope ⟶ isoJet p k n E u :=
  pb.fst .. ≫ F _ _ _ _ 1 σ

lemma wire_src (y : S.Slope A) : (src ..).app (S.wire.app y) = latSpace.std p n E A := by
  rw [wire,comp_app,← comp_app,F_src,comp_app,
    ← src_lower_app _ S.level]
  change (latSpace.F ..).app ((src ..).app ((isoJet.lower ..).app y.val.1)) = _
  rw [y.property,(fitOver S.r S.bound _).std,latSpace.F_std]

lemma can (y : S.Slope A) :
    CanShift l (S.wire.app y) ((S.label ≫ finish f).app y) :=
  ⟨_,by rw [S.wire_src]; exact (S.bound (S.label.app y)).symm,S.stage⟩

def fork : S.Slope ⟶ isoJet p k n E l where
  app y := shift _ _ _ (S.can y)
  naturality φ y := by simp only [map_shift,← Hom.naturality]

lemma src_fork (y : S.Slope A) : (src ..).app (S.fork.app y) = (S.label ≫ finish f).app y :=
  src_shift ..

lemma triangle (y : S.Slope A) :
    (gd ..).Triangle (S.shaft.app y) (S.fork.app y) ((pb.snd .. ≫ clasp ..).app y) := by
  have e : (tgt ..).app (S.shaft.app y) = (S.label ≫ finish f).app y :=
    congrArg Prod.snd (S.front.app y).property.symm
  have h := S.can y
  rw [← e] at h
  refine ⟨e.trans (S.src_fork y).symm, ?_⟩
  change follow _ (shift _ _ _ (S.can y)) _ = _
  simpa only [castAfter,e] using! (S.steady y).undo h


variable {v : List (Step n E)} {m : ℕ} {g : X ⟶ marked p k σ v}
    (T : Scaffold t m g u)

include S in
lemma cross_can (y : T.Slope A) :
    CanShift l (T.wire.app y) ((T.label ≫ finish f).app y) :=
  ⟨_,by rw [T.wire_src]; exact (S.bound (T.label.app y)).symm,S.stage⟩

include S in
def crossFork : T.Slope ⟶ isoJet p k n E l where
  app y := shift _ _ _ (S.cross_can T y)
  naturality φ y := by simp only [map_shift,← Hom.naturality]

lemma across_crossFork {i : over t l f ⟶ over t m g} (e : i ≫ tagKey .. = tagKey ..)
    (h : i ≫ pb.snd .. = pb.snd ..) : S.across T i e ≫ S.crossFork T = S.fork := by
  refine Space.hom_ext fun _ y => ?_
  change shift _ (S.wire.app y) ((finish f).app ((i ≫ pb.snd ..).app _)) _ = _
  simp only [h]
  rfl

lemma crossFork_lower (T : Scaffold t m f u) (d : (m : ℕ∞) ≤ l) :
    S.crossFork T ≫ isoJet.lower d = T.fork := by
  refine Space.hom_ext fun _ y => ZariskiSep.eq_of_locEq ((locally_gauge (T.wire.app y)).mono ?_)
  rintro B φ ⟨_,_,h⟩
  rw [comp_app, ← Hom.naturality]
  change (isoJet.lower ..).app ((isoJet ..).map φ (shift _ _ _ _)) =
    (isoJet ..).map φ (shift _ _ _ _)
  simp only [map_shift, ← h, shift_ofGauge, lower_ofGauge]

end Scaffold
end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
