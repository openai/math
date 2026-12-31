module

public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.PairInd

/-!
# Flag calculus on wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Complete]
  {X Y Z : C}

abbrev Silk (X : C) := Score2 (S.pred X)

/-- Move through an isomorphism. -/
def slide (e : IsoA X Y) : S.Silk X → S.Silk Y :=
  (S.rankIso e).mapScore2

/-- Left and right cylinders. -/
def fstF (Y : C) : S.Silk X → S.Silk (X ⊗ₒ Y) :=
  (S.rankCyl Y).mapScore2

def sndF (X : C) : S.Silk Y → S.Silk (X ⊗ₒ Y) :=
  (S.rankLCyl X).mapScore2

variable (e : IsoA X Y) (f : S.Silk X) (g : S.Silk Y)

/-- Combine on tensor wires, even with common spectator. -/
def blend : S.Silk (X ⊗ₒ Y) :=
  S.fstF Y f + S.sndF X g

/-- Cross pairing. -/
def cross : ℝ :=
  (S.fstF Y f).pair (S.sndF X g)

theorem slide_ge (r : ℝ) :
    (S.slide e f).ge r = S.map e.hom (f.ge r) := rfl

theorem slide_add (f' : S.Silk X) :
    S.slide e (f + f') = S.slide e f + S.slide e f' :=
  Score2.toScore_injective ((S.rankIso e).mapScore_add ..)

theorem slide_scale (r : ℝ) :
    S.slide e (f.scale r) = (S.slide e f).scale r :=
  Score2.toScore_injective ((S.rankIso e).mapScore_scale ..)

theorem slide_zero : S.slide e (0 : S.Silk X) = 0 :=
  Score2.toScore_injective ((S.rankIso e).mapScore_zero)

theorem slide_ind (p : S.pred X) :
    S.slide e (.ind p) = .ind (S.map e.hom p) :=
  Score2.toScore_injective ((S.rankIso e).mapScore_ind p)

theorem pair_slide (f' : S.Silk X) :
    (S.slide e f).pair (S.slide e f') = f.pair f' :=
  ((S.rankIso e).pair_mapScore _ _).trans (one_mul _)

theorem mean_slide : (S.slide e f).mean = f.mean :=
  ((S.rankIso e).mean_mapScore _).trans (one_mul _)

theorem fstF_ge (Z : C) (r : ℝ) :
    (S.fstF Z f).ge r = S.ten.cyl Z (f.ge r) := rfl

theorem fstF_add (Z : C) (f' : S.Silk X) :
    S.fstF Z (f + f') = S.fstF Z f + S.fstF Z f' :=
  Score2.toScore_injective ((S.rankCyl Z).mapScore_add ..)

theorem fstF_scale (Z : C) (r : ℝ) :
    S.fstF Z (f.scale r) = (S.fstF Z f).scale r :=
  Score2.toScore_injective ((S.rankCyl Z).mapScore_scale ..)

theorem fstF_zero (Z : C) : S.fstF Z (0 : S.Silk X) = 0 :=
  Score2.toScore_injective ((S.rankCyl Z).mapScore_zero)

theorem fstF_ind (Z : C) (p : S.pred X) :
    S.fstF Z (.ind p) = .ind (S.ten.cyl Z p) :=
  Score2.toScore_injective ((S.rankCyl Z).mapScore_ind p)

theorem pair_fstF (Z : C) (f' : S.Silk X) :
    (S.fstF Z f).pair (S.fstF Z f') = S.mass Z * f.pair f' :=
  (S.rankCyl Z).pair_mapScore _ _

theorem mean_fstF (Z : C) : (S.fstF Z f).mean = S.mass Z * f.mean :=
  (S.rankCyl Z).mean_mapScore _

theorem sndF_ge (Z : C) (r : ℝ) :
    (S.sndF Z f).ge r = S.ten.lcyl Z (f.ge r) := rfl

theorem sndF_add (Z : C) (f' : S.Silk X) :
    S.sndF Z (f + f') = S.sndF Z f + S.sndF Z f' :=
  Score2.toScore_injective ((S.rankLCyl Z).mapScore_add ..)

theorem sndF_scale (Z : C) (r : ℝ) :
    S.sndF Z (f.scale r) = (S.sndF Z f).scale r :=
  Score2.toScore_injective ((S.rankLCyl Z).mapScore_scale ..)

theorem sndF_zero (Z : C) : S.sndF Z (0 : S.Silk X) = 0 :=
  Score2.toScore_injective ((S.rankLCyl Z).mapScore_zero)

theorem sndF_ind (Z : C) (p : S.pred X) :
    S.sndF Z (.ind p) = .ind (S.ten.lcyl Z p) :=
  Score2.toScore_injective ((S.rankLCyl Z).mapScore_ind p)

theorem pair_sndF (Z : C) (f' : S.Silk X) :
    (S.sndF Z f).pair (S.sndF Z f') = S.mass Z * f.pair f' :=
  (S.rankLCyl Z).pair_mapScore _ _

theorem mean_sndF (Z : C) : (S.sndF Z f).mean = S.mass Z * f.mean :=
  (S.rankLCyl Z).mean_mapScore _

theorem slide_refl : S.slide (.refl X) f = f :=
  Score2.ext (funext fun _ => S.map_aid _)

theorem slide_trans (d : IsoA Y Z) :
    S.slide (e.trans d) f = S.slide d (S.slide e f) :=
  Score2.ext (funext fun _ => S.map_seq _ _ _)

theorem slide_symm_slide :
    S.slide e.symm (S.slide e f) = f :=
  Score2.ext (funext fun _ => S.map_inv_hom _ _)

theorem slide_slide_symm :
    S.slide e (S.slide e.symm g) = g :=
  S.slide_symm_slide e.symm g

variable {X' Y' : C}

theorem slide_tensor_fst (i : IsoA X X') (j : IsoA Y Y') :
    S.slide (i.tensor j) (S.fstF Y f) = S.fstF Y' (S.slide i f) :=
  Score2.ext (funext fun _ => S.ten.map_cyl i.hom j _)

theorem slide_tensor_snd (i : IsoA X X') (j : IsoA Y Y') :
    S.slide (i.tensor j) (S.sndF X g) = S.sndF X' (S.slide j g) :=
  Score2.ext (funext fun _ => S.ten.map_lcyl i j.hom _)

theorem slide_braid_fst (Y : C) :
    S.slide (tBraid X Y) (S.fstF Y f) = S.sndF Y f :=
  Score2.ext (funext fun _ => rfl)

theorem slide_braid_snd (X : C) :
    S.slide (tBraid X Y) (S.sndF X g) = S.fstF X g :=
  Score2.ext (funext fun _ => S.ten.braid_lcyl ..)

theorem assoc_fst (Y Z : C) :
    S.slide (tAssoc X Y Z) (S.fstF Z (S.fstF Y f)) = S.fstF _ f :=
  Score2.ext (funext fun _ => S.ten.cyl_assoc ..)

theorem assoc_mid (Y Z : C) :
    S.slide (tAssoc Y X Z) (S.fstF Z (S.sndF Y f)) =
      S.sndF Y (S.fstF Z f) :=
  Score2.ext (funext fun _ => (S.ten.lcyl_cyl_eq ..).symm)

theorem assoc_snd (Y Z : C) :
    S.slide (tAssoc Y Z X) (S.sndF _ f) =
      S.sndF Y (S.sndF Z f) :=
  Score2.ext (funext fun _ => S.ten.assoc_lcyl ..)

theorem cross_comm : S.cross f g = S.cross g f := by
  rw [cross, cross, ← S.pair_slide (tBraid X Y), slide_braid_fst,
    slide_braid_snd, Score.pair_comm]

theorem cross_slide (k : S.Silk Z) : S.cross k (S.slide e f) = S.cross k f := by
  symm
  rw [cross, ← S.pair_slide ((IsoA.refl Z).tensor e), slide_tensor_fst,
    slide_refl, slide_tensor_snd]
  rfl

theorem cross_fstF (Z : C) : S.cross f (S.fstF Z g) = S.mass Z * S.cross f g := by
  rw [cross, ← S.assoc_fst, ← S.assoc_mid, pair_slide, pair_fstF]
  rfl

theorem cross_sndF (Z : C) : S.cross f (S.sndF Z g) = S.mass Z * S.cross f g := by
  rw [← S.slide_braid_fst, cross_slide, cross_fstF]

theorem cross_add (g' : S.Silk Y) :
    S.cross f g + S.cross f g' ≤ S.cross f (g + g') := by
  rw [cross_comm S f, cross_comm S f, cross_comm S f,
    cross, cross, cross, fstF_add, Score2.toScore_add]
  exact Score.pair_add_le (Score2.l2 _) (Score2.l2 _) (Score2.l2 _)

theorem cross_blend (k : S.Silk Z) :
    S.mass Z * S.cross f g + S.mass Y * S.cross f k ≤ S.cross f (S.blend g k) := by
  rw [← cross_fstF, ← cross_sndF]
  exact S.cross_add ..

theorem norm_blend :
    (S.blend f g).pair (S.blend f g) =
      S.mass Y * f.pair f + S.mass X * g.pair g + 2 * S.cross f g := by
  rw [blend, Score2.toScore_add, Score.add_pair_self (Score2.l2 _) (Score2.l2 _),
    pair_fstF, pair_sndF]
  rfl

theorem mean_blend :
    (S.blend f g).mean = S.mass Y * f.mean + S.mass X * g.mean := by
  rw [blend, Score2.toScore_add, Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1,
    mean_fstF, mean_sndF]

theorem cross_ind (p : S.pred X) (q : S.pred Y) :
    S.cross (.ind p) (.ind q) = rk (S.ten.rect p q) := by
  rw [cross, fstF_ind, sndF_ind, Score2.toScore_ind, Score2.toScore_ind,
    Score.ind_pair_ind]
  rfl

namespace Emb

variable {S} {T : WireSys C} [T.Complete] (a : S.Emb T)

def pushF : S.Silk X → T.Silk X :=
  (a.rankHom X).mapScore2

theorem pushF_ge (b : ℝ) : (a.pushF f).ge b = a (f.ge b) := rfl

theorem pushF_add (f' : S.Silk X) :
    a.pushF (f + f') = a.pushF f + a.pushF f' :=
  Score2.toScore_injective ((a.rankHom X).mapScore_add ..)

theorem pushF_scale (r : ℝ) :
    a.pushF (f.scale r) = (a.pushF f).scale r :=
  Score2.toScore_injective ((a.rankHom X).mapScore_scale ..)

theorem pushF_fstF (Y : C) : a.pushF (S.fstF Y f) = T.fstF Y (a.pushF f) :=
  Score2.ext (funext fun _ => a.app_cyl ..)

theorem pushF_sndF (Y : C) : a.pushF (S.sndF Y f) = T.sndF Y (a.pushF f) :=
  Score2.ext (funext fun _ => a.app_lcyl ..)

theorem pushF_slide : a.pushF (S.slide e f) = T.slide e (a.pushF f) :=
  Score2.ext (funext fun _ => a.app_map ..)

theorem pushF_blend :
    a.pushF (S.blend f g) = T.blend (a.pushF f) (a.pushF g) := by
  rw [blend, blend, pushF_add, pushF_fstF, pushF_sndF]

theorem pair_pushF (f' : S.Silk X) :
    (a.pushF f).pair (a.pushF f') = f.pair f' :=
  ((a.rankHom X).pair_mapScore ..).trans (one_mul _)

theorem mean_pushF :
    (a.pushF f).mean = f.mean :=
  ((a.rankHom X).mean_mapScore ..).trans (one_mul _)

theorem cross_pushF : T.cross (a.pushF f) (a.pushF g) = S.cross f g := by
  rw [cross, cross, ← pushF_fstF, ← pushF_sndF, pair_pushF]

end Emb
end OAI.NumberTheory.Langlands.WireSys
