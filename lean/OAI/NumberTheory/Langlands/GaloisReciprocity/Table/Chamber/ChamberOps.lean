module

import OAI.NumberTheory.Langlands.Score.ScoreAffine

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell
public import OAI.NumberTheory.Langlands.Biscore.BiscoreTensor
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Chamber assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Chamber

variable {L M N : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
variable {R : Type} [CommRing R] {k : ℕ}
variable (C : Chamber R k L) (E : Chamber R k M) {r q q' : ℝ}

@[simps] def push (f : RankHom L M) : Chamber R k M where
  H := C.H.push f
  X A := (C.X A).push f
  D a u h := (C.D a u h).push f
  F := C.F.push f

variable {C} in
lemma Sound.push (f : RankHom L M) (hc : C.Sound r q) : (C.push f).Sound r q where
  H_comm A := (hc.H_comm A).push f
  X_comm {A} {B} s ha hb := (hc.X_comm s ha hb).push f
  block_comm {s} {A} ha := (hc.block_comm ha).push f
  H_bell := (hc.H_bell).map f
  X_bell A := (hc.X_bell A).map f
  modular A B := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.modular A B)
  D_pole a u h := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.D_pole a u h)
  F_pole := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.F_pole)
  D_comm {a} {u} {h} {A} s ha hd := (hc.D_comm s ha hd).push f
  F_comm {A} ha := (hc.F_comm ha).push f
  erase a h := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.erase a h)
  erase_u a u h := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.erase_u a u h)
  erase_w s a h ha := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.erase_w s a h ha)
  contrast a b := by
    simpa only [f.mapScore_add] using! congrArg f.mapScore (hc.contrast a b)

@[simps] def tensor (T : IndepPair L M N) : Chamber R k N where
  H := C.H.tensor T E.H
  X A := (C.X A).tensor T (E.X A)
  D a u h := (C.D a u h).tensor T (E.D a u h)
  F := C.F.tensor T E.F

variable {C E} in
lemma Sound.tensor (T : IndepPair L M N) (hc : C.Sound r q) (he : E.Sound r q')
    (l : rk (⊤ : L) = 1) (m : rk (⊤ : M) = 1) :
    (C.tensor E T).Sound r (q + q') where
  H_comm A := (hc.H_comm A).tensor T (he.H_comm A)
  X_comm {A} {B} s ha hb := (hc.X_comm s ha hb).tensor T (he.X_comm s ha hb)
  block_comm {s} {A} ha := (hc.block_comm ha).tensor T (he.block_comm ha)
  H_bell := by rw [mul_add]; exact (hc.H_bell).tensor T l m (he.H_bell)
  X_bell A := by rw [mul_add]; exact (hc.X_bell A).tensor T l m (he.X_bell A)
  modular A B := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.modular A B) $(he.modular A B))
  D_pole a u h := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.D_pole a u h) $(he.D_pole a u h))
  F_pole := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.F_pole) $(he.F_pole))
  D_comm {a} {u} {h} {A} s ha hd := (hc.D_comm s ha hd).tensor T (he.D_comm s ha hd)
  F_comm {A} ha := (hc.F_comm ha).tensor T (he.F_comm ha)
  erase a h := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.erase a h) $(he.erase a h))
  erase_u a u h := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.erase_u a u h) $(he.erase_u a u h))
  erase_w s a h ha := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.erase_w s a h ha) $(he.erase_w s a h ha))
  contrast a b := by
    simpa only [T.tensor_add] using! congr(T.tensor $(hc.contrast a b) $(he.contrast a b))

@[simps] def scale (t : ℝ) : Chamber R k L where
  H := C.H.scale t
  X A := (C.X A).scale t
  D a u h := (C.D a u h).scale t
  F := C.F.scale t

variable {C} in
lemma Sound.scale {t : ℝ} (hc : C.Sound r q) (ht : 0 ≤ t) :
    (C.scale t).Sound r (t ^ 2 * q) where
  H_comm A := ((hc.H_comm A).scale_left t).scale_right t
  X_comm {A} {B} s ha hb := ((hc.X_comm s ha hb).scale_left t).scale_right t
  block_comm {s} {A} ha := ((hc.block_comm ha).scale_left t).scale_right t
  H_bell := by rw [mul_left_comm]; exact (hc.H_bell).scale ht
  X_bell A := by rw [mul_left_comm]; exact (hc.X_bell A).scale ht
  modular A B := by
    simpa only [Score.add_scale] using! congr($(hc.modular A B) |>.scale t)
  D_pole a u h := by
    simpa only [Score.add_scale] using! congr($(hc.D_pole a u h) |>.scale t)
  F_pole := by
    simpa only [Score.add_scale] using! congr($(hc.F_pole) |>.scale t)
  D_comm {a} {u} {h} {A} s ha hd := ((hc.D_comm s ha hd).scale_left t).scale_right t
  F_comm {A} ha := ((hc.F_comm ha).scale_left t).scale_right t
  erase a h := by
    simpa only [Score.add_scale] using! congr($(hc.erase a h) |>.scale t)
  erase_u a u h := by
    simpa only [Score.add_scale] using! congr($(hc.erase_u a u h) |>.scale t)
  erase_w s a h ha := by
    simpa only [Score.add_scale] using! congr($(hc.erase_w s a h ha) |>.scale t)
  contrast a b := by
    simpa only [Score.add_scale] using! congr($(hc.contrast a b) |>.scale t)

lemma peak_scale (t : ℝ) : (C.scale t).peak = C.peak.scale t :=
  (Score.add_scale _ _ _).symm

variable {C} in
lemma Seed.scale {t : ℝ} (hc : C.Seed r q) (ht : 0 < t) :
    (C.scale t).Seed r (t ^ 2 * q) where
  respects h s l := by
    rw [peak_scale, scale_D, Biscore.scale_pos, Biscore.scale_neg,
      Score.ge_scale _ ht, Score.ge_scale _ ht, Score.gt_scale _ ht, neg_div]
    exact hc.respects h _ _
  bell := by rw [mul_left_comm, peak_scale]; exact hc.bell.scale ht.le
  hot ha _ hs := by
    rw [peak_scale, scale_X, Biscore.scale_pos, Score.scale_scale _ ht.le hs,
      mul_comm _ t, ← Score.scale_scale _ hs ht.le, ← Score.add_scale, mul_left_comm]
    exact (hc.hot ha hs).scale ht.le
  cold ha _ hs := by
    rw [peak_scale, scale_X, Biscore.scale_neg, Score.scale_scale _ ht.le hs,
      mul_comm _ t, ← Score.scale_scale _ hs ht.le, ← Score.add_scale, mul_left_comm]
    exact (hc.cold ha hs).scale ht.le

variable {C} in
lemma Shears.scale {t f v} (hc : C.Shears v f) (ht : 0 < t) :
    (C.scale t).Shears v f where
  row a u h s := by simp only [scale_D, Biscore.scale_pos, Score.ge_scale _ ht, hc.row]
  pos s ha hu hv l := by simp only [scale_X, Biscore.scale_pos, Score.ge_scale _ ht, hc.pos s ha hu hv]
  neg s ha hu hv l := by simp only [scale_X, Biscore.scale_neg, Score.ge_scale _ ht, hc.neg s ha hu hv]

variable {C} in
lemma Shears.push (g : RankHom L M) {f f' v} (hc : C.Shears v f)
    (eq : ∀ x, f' (g x) = g (f x)) : (C.push g).Shears v f' where
  row _ _ _ _ := by rw [push_D, push_D, Biscore.push_pos, Biscore.push_pos,
    g.ge_mapScore, g.ge_mapScore, eq, hc.row]
  pos s ha hu hv l := by rw [push_X, Biscore.push_pos, g.ge_mapScore, eq, hc.pos s ha hu hv]
  neg s ha hu hv l := by rw [push_X, Biscore.push_neg, g.ge_mapScore, eq, hc.neg s ha hu hv]

lemma tensor_ge (T : IndepPair L M N) (f : RankHom N N)
    {l : L → L} {r : M → M}
    (left : ∀ x, f (T.left x) = T.left (l x))
    (right : ∀ x, f (T.right x) = T.right (r x))
    {A A' : Score L} {B B' : Score M}
    (eq : ∀ t, l (A.ge t) = A'.ge t)
    (eq' : ∀ t, r (B.ge t) = B'.ge t) (t) :
    f ((T.tensor A B).ge t) = (T.tensor A' B').ge t := by
  have e : f.mapScore (T.leftHom.mapScore A) = T.leftHom.mapScore A' :=
    Score.ext (funext fun u => (left _).trans (congrArg _ (eq u)))
  have e' : f.mapScore (T.rightHom.mapScore B) = T.rightHom.mapScore B' :=
    Score.ext (funext fun u => (right _).trans (congrArg _ (eq' u)))
  rw [IndepPair.tensor, ← f.ge_mapScore, f.mapScore_add, e, e']
  rfl

variable {C E} in
lemma Shears.tensor (T : IndepPair L M N) (f : RankHom N N)
    {l : L → L} {r : M → M} {v}
    (hc : C.Shears v l) (he : E.Shears v r)
    (left : ∀ x, f (T.left x) = T.left (l x))
    (right : ∀ x, f (T.right x) = T.right (r x)) :
    (C.tensor E T).Shears v f where
  row a u h := tensor_ge T f left right (hc.row a u h) (he.row a u h)
  pos s ha hu hv := tensor_ge T f left right (hc.pos s ha hu hv) (he.pos s ha hu hv)
  neg s ha hu hv := tensor_ge T f left right (hc.neg s ha hu hv) (he.neg s ha hu hv)

end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
