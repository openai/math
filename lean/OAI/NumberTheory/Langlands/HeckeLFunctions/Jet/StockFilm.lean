module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.WireSys.Continuity
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Rational wire film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}
  {s : Stock P H} {s' : Stock P' H}

theorem rat_bundle (f : AddMap R R') {A : R.Bundle} {p} (hp : A.Rational p) :
    (f.bundle A).Rational (f.g.sub p) := by
  have u : p = (A.map hp.quotBundle (A.sat p).proj).ker := by
    rw [hp.quotBundle_map]; simp
  rw [u, f.exactG.sub_ker, ← f.bundle_map]
  apply Bundle.rational_ker

theorem tensorRight_iso (A B : R.Bundle) :
    (B.tensorRight.bundle A).iso = (A.tensor B).iso := by
  apply IsoA.ext
  change ((R.ηT.mul _ _).inv ≫ₐ aid _ ⊗ₐ B.iso.hom) ≫ₐ A.iso.hom ⊗ₐ aid _ =
    (R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ B.iso.hom
  simp [tMap_seq_tMap]

theorem cyl_chip (P : S.Paint R) (p : S.Cut X) (Y : C) :
    let f := (P.bundle Y).tensorRight
    P.chip (S.sys.ten.cyl Y p) =
      ((f.bundle (P.bundle X)).map (P.bundle (X ⊗ₒ Y)) ((wb P).mul X Y).hom).push
        (f.g.sub (P.chip p)) := by
  dsimp only
  unfold Paint.chip
  rw [P.emb.app_cyl]
  suffices ((P.bundle Y).tensorRight.bundle (P.bundle X)).map (P.bundle (X ⊗ₒ Y))
      ((wb P).mul X Y).hom = (P.scope.F.mul X Y).hom from by rw [this]; rfl
  unfold Bundle.map
  rw [tensorRight_iso]
  change (((P.bundle X).tensor (P.bundle Y)).map (P.bundle (X ⊗ₒ Y))
    (aid _ ≫ₐ R.obj.map (P.F.mul X Y).hom)) =
      aid _ ≫ₐ R.gen.map (P.F.mul X Y).hom
  rw [Mor.aid_seq, Mor.aid_seq]
  rfl

def negative (P : S.Paint R) : S.sys.Sub where
  mem {X} p := (P.bundle X).Rational (P.emb p)
  top := by intro; rw [P.emb.app_top]; exact Bundle.rational_top _
  bot := by intro; rw [P.emb.app_bot]; exact Bundle.rational_bot _
  inf hp hq := by rw [P.emb.app_inf]; exact hp.inf hq
  sup hp hq := by rw [P.emb.app_sup]; exact hp.sup hq
  map f _ hp := by rw [P.emb.app_map]; exact hp.push _ ((wb P).map f)
  pre f _ hp := by rw [P.emb.app_pre]; exact hp.pull _ ((wb P).map f)
  cyl Y {X} {p} hp := by
    change (P.bundle _).Rational (P.chip _)
    rw [cyl_chip]
    exact (rat_bundle _ hp).push _ _

theorem negative_dense [R.IsDense] (h : P.emb.Surjective) (X : C) :
    DenseRange ((negative P).incl.app (X := X)) := by
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc, e⟩ := Metric.mem_closure_iff.mp ((P.bundle X).dense (P.chip p)) ε hε
  obtain ⟨q, rfl⟩ := h c
  exact ⟨q, ⟨⟨q,hc⟩,rfl⟩, (P.emb.isometry.dist_eq p q).symm.trans_lt e⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
