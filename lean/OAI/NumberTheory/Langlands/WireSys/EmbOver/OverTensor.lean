module

public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.RankPP.RankIso
public import OAI.NumberTheory.Langlands.TensorPP.Triple

/-!
# Embedded cuts with wire changes, especially on tensor pairs and triples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace EmbOver

variable {C D : Ac} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D} {F : TFun C D}
variable (f : S.EmbOver F T) {X Y Z : C} {A B : D}

/-- As a rank homomorphism. -/
def rankHom (X : C) : RankHom (S.pred X) (T.pred (F X)) where
  toFun := f.app
  map_sup' := f.app_sup
  map_inf' := f.app_inf
  map_top' := f.app_top
  map_bot' := f.app_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := (f.rk_app p).trans (one_mul _).symm

@[simp] theorem rankHom_apply (p : S.pred X) : f.rankHom X p = f p := rfl
@[simp] theorem rankHom_scale : (f.rankHom X).scale = 1 := rfl

/-- Read on an isomorphic target wire. -/
def read (e : IsoA A (F X)) : RankHom (S.pred X) (T.pred A) :=
  (T.rankIso e.symm).comp (f.rankHom X)

@[simp] theorem read_scale (e : IsoA A (F X)) : (f.read e).scale = 1 :=
  mul_one (1 : ℝ)

theorem read_apply (e : IsoA A (F X)) (p : S.pred X) :
    f.read e p = T.map e.inv (f p) := rfl

@[simp] theorem map_read (e : IsoA A (F X)) (p : S.pred X) :
    T.map e.hom (f.read e p) = f p := T.map_hom_inv _ _

theorem read_map (e : IsoA A (F X)) (e' : IsoA B (F Y)) {g : Mor X Y} {k : Mor A B}
    (h : k ≫ₐ e'.hom = e.hom ≫ₐ F.map g) (p : S.pred X) :
    f.read e' (S.map g p) = T.map k (f.read e p) := by
  rw [read_apply, read_apply, f.app_map, T.map_inv_map _ _ h]

theorem read_pre (e : IsoA A (F X)) (e' : IsoA B (F Y)) {g : Mor X Y} {k : Mor A B}
    (h : k ≫ₐ e'.hom = e.hom ≫ₐ F.map g) (q : S.pred Y) :
    f.read e (S.pre g q) = T.pre k (f.read e' q) := by
  rw [read_apply, read_apply, f.app_pre, T.map_inv_pre _ _ h]

/-- Read on a tensor pair. -/
def pair (X Y : C) : RankHom (S.pred (X ⊗ₒ Y)) (T.pred (F X ⊗ₒ F Y)) :=
  f.read (F.mul X Y)

@[simp] theorem pair_scale : (f.pair X Y).scale = 1 := f.read_scale _

theorem pair_apply (p : S.pred (X ⊗ₒ Y)) :
    f.pair X Y p = T.map (F.mul X Y).inv (f p) := rfl

@[simp] theorem map_pair (p : S.pred (X ⊗ₒ Y)) :
    T.map (F.mul X Y).hom (f.pair X Y p) = f p := f.map_read _ _

@[simp] theorem pair_cyl (Y : C) (p : S.pred X) :
    f.pair X Y (S.ten.cyl Y p) = T.ten.cyl (F Y) (f p) := by
  rw [pair_apply, app_cyl, T.map_inv_hom]

@[simp] theorem pair_lcyl (X : C) (q : S.pred Y) :
    f.pair X Y (S.ten.lcyl X q) = T.ten.lcyl (F X) (f q) := by
  rw [pair_apply, app_lcyl, T.map_inv_hom]

@[simp] theorem pair_rect (p : S.pred X) (q : S.pred Y) :
    f.pair X Y (S.ten.rect p q) = T.ten.rect (f p) (f q) := by
  rw [pair_apply, app_rect, T.map_inv_hom]

theorem pair_map {X' Y' : C} (g : Mor X X') (k : Mor Y Y') (p : S.pred (X ⊗ₒ Y)) :
    f.pair X' Y' (S.map (g ⊗ₐ k) p) = T.map (F.map g ⊗ₐ F.map k) (f.pair X Y p) :=
  f.read_map _ _ (F.mul_nat _ _) p

theorem pair_pre {X' Y' : C} (g : Mor X X') (k : Mor Y Y') (p : S.pred (X' ⊗ₒ Y')) :
    f.pair X Y (S.pre (g ⊗ₐ k) p) = T.pre (F.map g ⊗ₐ F.map k) (f.pair X' Y' p) :=
  f.read_pre _ _ (F.mul_nat _ _) p

theorem pair_braid (p : S.pred (X ⊗ₒ Y)) :
    f.pair Y X (S.map (tBraid X Y).hom p) =
      T.map (tBraid (F X) (F Y)).hom (f.pair X Y p) :=
  f.read_map _ _ (F.braid _ _).symm p

/-- Triple-product coherence isomorphism. -/
def tripleMul (F : TFun C D) (X Y Z : C) :=
  ((IsoA.refl (F X)).tensor (F.mul Y Z)).trans (F.mul X _)

theorem tripleMul_hom :
    (tripleMul F X Y Z).hom = F X ◁ₐ (F.mul Y Z).hom ≫ₐ (F.mul X _).hom := rfl

/-- Read on a tensor triple. -/
def triple (X Y Z : C) :
    RankHom (S.pred (X ⊗ₒ Y ⊗ₒ Z)) (T.pred (F X ⊗ₒ F Y ⊗ₒ F Z)) :=
  f.read (tripleMul F X Y Z)

@[simp] theorem triple_scale : (f.triple X Y Z).scale = 1 := f.read_scale _

@[simp] theorem map_triple (p : S.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    T.map (tripleMul F X Y Z).hom (f.triple X Y Z p) = f p :=
  f.map_read _ _

@[simp] theorem triple_lcyl (X : C) (p : S.pred (Y ⊗ₒ Z)) :
    f.triple X Y Z (S.ten.lcyl X p) = T.ten.lcyl (F X) (f.pair Y Z p) := by
  apply T.map_hom_injective (tripleMul F X Y Z)
  rw [map_triple, app_lcyl, tripleMul_hom, T.map_seq, ← T.ten.lcyl_map, map_pair]

@[simp] theorem triple_cyl12 (Z : C) (p : S.pred (X ⊗ₒ Y)) :
    f.triple X Y Z (S.ten.cyl12 Z p) = T.ten.cyl12 (F Z) (f.pair X Y p) := by
  apply T.map_hom_injective (tripleMul F X Y Z)
  rw [map_triple, TensorPP.cyl12, f.app_map, app_cyl, TensorPP.cyl12, tripleMul_hom]
  rw [← T.map_seq, ← T.map_seq, ← F.assoc, T.map_seq, T.map_seq, T.map_seq,
    ← T.ten.cyl_map, map_pair]

theorem triple_braid (p : S.pred (X ⊗ₒ Y ⊗ₒ Z)) :
    f.triple X Z Y (S.map (X ◁ₐ (tBraid Y Z).hom) p) =
      T.map (F X ◁ₐ (tBraid _ _).hom) (f.triple X Y Z p) := by
  apply f.read_map
  rw [tripleMul_hom, tripleMul_hom, ← Mor.seq_assoc, ← wl_seq, ← F.braid,
    wl_seq, Mor.seq_assoc, F.mul_nat_left, Mor.seq_assoc]

@[simp] theorem triple_cyl13 (Y : C) (p : S.pred (X ⊗ₒ Z)) :
    f.triple X Y Z (S.ten.cyl13 Y p) = T.ten.cyl13 (F Y) (f.pair X Z p) := by
  rw [TensorPP.cyl13, TensorPP.cyl13, triple_braid, triple_cyl12]

end EmbOver
end OAI.NumberTheory.Langlands.WireSys
