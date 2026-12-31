module

public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor

/-!
# Read tensor cuts with an identification on second factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold

open WireSys
open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D} {F : TFun C D}
  (g : S.EmbOver F T) (X : C) {Y : C} {B : D} (e : IsoA (F Y) B)

def scan : RankHom (S.pred (X ⊗ₒ Y)) (T.pred (F X ⊗ₒ B)) :=
  (T.rankIso ((IsoA.refl _).tensor e)).comp (g.pair _ _)

def scanDbl : IsoA (F (Y ⊗ₒ Y)) (B ⊗ₒ B) :=
  (F.mul Y Y).symm.trans (e.tensor e)

variable {X}

lemma scan_apply (x : S.pred (X ⊗ₒ Y)) :
    scan g X e x = T.map (F X ◁ₐ e.hom) (g.pair _ _ x) := rfl

lemma dist_scan (x y : S.pred (X ⊗ₒ Y)) :
    dist (scan g X e x) (scan g X e y) = dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist, RankHom.rdist_apply]
  simp [scan]

lemma scan_cyl (x : S.pred X) :
    scan g X e (S.ten.cyl Y x) = T.ten.cyl B (g x) := by
  rw [scan_apply, g.pair_cyl, T.ten.map_cyl, T.map_aid]

lemma scan_dbl (x : S.pred (X ⊗ₒ Y ⊗ₒ Y)) :
    scan g X (scanDbl e) x =
      T.map (F X ◁ₐ (e.hom ⊗ₐ e.hom)) (g.triple X Y Y x) := by
  rw [scan_apply, show (scanDbl e).hom = (F.mul Y Y).inv ≫ₐ (e.hom ⊗ₐ e.hom) by rfl,
    wl_seq, T.map_seq, g.pair_apply, ← T.map_seq (F.mul X _).inv]
  rfl

lemma scan_cyl12 (x : S.pred (X ⊗ₒ Y)) :
    scan g X (scanDbl e) (S.ten.cyl12 Y x) = T.ten.cyl12 B (scan g X e x) := by
  rw [scan_dbl, g.triple_cyl12, TensorPP.cyl12, ← T.map_seq, ← tAssoc_nat,
    T.map_seq, T.ten.map_cyl]
  rfl

lemma scan_cyl13 (x : S.pred (X ⊗ₒ Y)) :
    scan g X (scanDbl e) (S.ten.cyl13 Y x) = T.ten.cyl13 B (scan g X e x) := by
  rw [TensorPP.cyl13, TensorPP.cyl13, ← scan_cyl12,
    scan_dbl, scan_dbl, g.triple_braid,
    ← T.map_seq, ← T.map_seq, ← wl_seq, ← wl_seq, tBraid_nat]

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
