module

public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Looking from a fixed spectator

Given predicates with tensor operations, we can build another such system
by always prepending a factor H. The new right cylinder operation just
tensors on the right as before (using reassociation).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

private theorem map_pre_square {C : Ac} (P : PP C) {A B A' B' : C}
    {e : IsoA A A'} {e' : IsoA B B'}
    {f : Mor A B} {f' : Mor A' B'} (sq : f ≫ₐ e'.hom = e.hom ≫ₐ f') (q) :
    P.map e.hom (P.pre f q) = P.pre f' (P.map e'.hom q) := by
  -- Cancel by pre along e.
  calc
    _ = P.map e.hom (P.pre (f ≫ₐ e'.hom) (P.map e'.hom q)) := by
      rw [P.pre_seq, ← P.map_inv e', P.map_inv_hom]
    _ = _ := by rw [sq, P.pre_seq, ← P.map_inv e, P.map_hom_inv]

variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
variable {H X Y Z : C}

private theorem cyl12_assoc_aux (p : P.pred (H ⊗ₒ X)) (Y Z : C) :
    P.map (H ◁ₐ (tAssoc X Y Z).hom) (T.cyl12 Z (T.cyl12 Y p)) =
      T.cyl12 (Y ⊗ₒ Z) p := by
  unfold cyl12
  rw [T.cyl_map, ← P.map_seq, ← P.map_seq, tPentagon, P.map_seq,
    T.cyl_assoc]

private theorem cyl12_map_aux (Y : C) (f : Mor X Z) (p : P.pred (H ⊗ₒ X)) :
    T.cyl12 Y (P.map (H ◁ₐ f) p) =
      P.map (H ◁ₐ (f ▷ₐ Y)) (T.cyl12 Y p) := by
  unfold cyl12
  rw [T.cyl_map, ← P.map_seq, ← P.map_seq, tAssoc_nat]

private theorem cyl12_pre_aux (Y : C) (f : Mor X Z) (p : P.pred (H ⊗ₒ Z)) :
    T.cyl12 Y (P.pre (H ◁ₐ f) p) =
      P.pre (H ◁ₐ (f ▷ₐ Y)) (T.cyl12 Y p) := by
  unfold cyl12
  rw [T.cyl_pre]
  exact map_pre_square P (tAssoc_nat ..) _

private theorem cyl12_nat_aux (g : Mor Y Z) (p : P.pred (H ⊗ₒ X)) :
    P.map (H ◁ₐ (X ◁ₐ g)) (T.cyl12 Y p) ≤ T.cyl12 Z p := by
  unfold cyl12
  rw [← P.map_seq, ← tAssoc_nat, tMap_aid, P.map_seq]
  exact P.map_mono _ (T.cyl_nat ..)

private theorem wr_unit_cancel {f g : Mor X Y} (h : f ▷ₐ (tUnit C) = g ▷ₐ (tUnit C)) :
    f = g := by
  apply (tRUnit X).hom_isIso.cancel_left.mp
  rw [← tRUnit_nat, ← tRUnit_nat, h]

private theorem triangle_right (X Y : C) :
    (tAssoc X Y (tUnit C)).hom ≫ₐ X ◁ₐ (tRUnit Y).hom = (tRUnit (X ⊗ₒ Y)).hom := by
  apply wr_unit_cancel
  apply (tAssoc X Y (tUnit C)).hom_isIso.cancel_right.mp
  rw [wr_seq, Mor.seq_assoc, tAssoc_nat, ← tTriangle Y, wl_seq,
      raₐ% tPentagon, ← tAssoc_nat, tMap_aid, raₐ% tTriangle]

private theorem cyl12_unit_aux (p : P.pred (H ⊗ₒ X)) :
    P.map (H ◁ₐ (tRUnit X).hom) (T.cyl12 (tUnit C) p) = p := by
  unfold cyl12
  rw [← P.map_seq, triangle_right, T.cyl_unit]

/-- Prepend a fixed wire. `cyl` and `lcyl` are respectively `cyl12` and
`cyl13` in the original system, by definition. -/
def spectate (H : C) : TensorPP (P.toRawPP.pull (tLeft H)) where
  cyl Y := T.cyl12 Y
  cyl_top Y X := by
    change T.cyl12 Y (⊤ : P.pred (H ⊗ₒ X)) = ⊤
    rw [cyl12, T.cyl_top, P.map_hom_top]
  cyl_bot Y X := by
    change T.cyl12 Y (⊥ : P.pred (H ⊗ₒ X)) = ⊥
    rw [cyl12, T.cyl_bot, P.map_bot]
  cyl_sup Y X p q := by
    change P.pred (H ⊗ₒ X) at p q
    change T.cyl12 Y (p ⊔ q) = T.cyl12 Y p ⊔ T.cyl12 Y q
    unfold cyl12
    rw [T.cyl_sup, P.map_sup]
  cyl_inf Y X p q := by
    change P.pred (H ⊗ₒ X) at p q
    change T.cyl12 Y (p ⊓ q) = T.cyl12 Y p ⊓ T.cyl12 Y q
    unfold cyl12
    rw [T.cyl_inf]
    exact (P.iso (tAssoc H X Y)).map_inf _ _
  cyl_map Y _ _ f p := by exact T.cyl12_map_aux Y f _
  cyl_pre Y _ _ f p := by exact T.cyl12_pre_aux Y f _
  cyl_nat g p := by exact T.cyl12_nat_aux g _
  cyl_assoc p Y Z := by exact T.cyl12_assoc_aux p Y Z
  cyl_unit p := by exact T.cyl12_unit_aux p

/-- Left and right cylinder operations commute via the associator. -/
theorem lcyl_cyl_eq (H Y : C) (p : P.pred X) :
    T.lcyl H (T.cyl Y p) = T.cyl12 Y (T.lcyl H p) := by
  have internal : P.map (X ◁ₐ (tBraid H Y).hom) (T.cyl (H ⊗ₒ Y) p) =
      T.cyl (Y ⊗ₒ H) p := by
    apply le_antisymm (T.cyl_nat ..)
    have h := P.map_mono (X ◁ₐ (tBraid H Y).hom) (T.cyl_nat (tBraid Y H).hom p)
    rwa [← P.map_seq, ← wl_seq, tSymmetry, tMap_aid, P.map_aid] at h
  apply (P.iso (tBraid H (X ⊗ₒ Y))).injective
  apply (P.iso (tAssoc X Y H)).injective
  simp only [PP.iso_apply, lcyl, cyl12]
  -- Appending two steps on both sides, both become cyl(Y ⊗ H)p.
  rw [← P.map_seq (tBraid (X ⊗ₒ Y) H).hom, tSymmetry, P.map_aid, T.cyl_assoc]
  rw [← P.map_seq, ← P.map_seq, tHexagon, P.map_seq, ← T.cyl_map,
    ← P.map_seq (tBraid X H).hom, tSymmetry, P.map_aid,
    P.map_seq, T.cyl_assoc, internal]

/-- Left cylinder, as a predicate homomorphism. -/
def lcylMate (H : C) : P.Hom (P.toRawPP.pull (tLeft H)) where
  app := T.lcyl H
  app_top {X} := by
    change T.lcyl H (⊤ : P.pred X) = (⊤ : P.pred (H ⊗ₒ X))
    rw [lcyl, T.cyl_top, P.map_hom_top]
  app_bot {X} := by
    change T.lcyl H (⊥ : P.pred X) = (⊥ : P.pred (H ⊗ₒ X))
    rw [lcyl, T.cyl_bot, P.map_bot]
  app_sup p q := by
    change T.lcyl H (p ⊔ q) = T.lcyl H p ⊔ T.lcyl H q
    unfold lcyl
    rw [T.cyl_sup, P.map_sup]
  app_inf {X} p q := by
    change T.lcyl H (p ⊓ q) = T.lcyl H p ⊓ T.lcyl H q
    unfold lcyl
    rw [T.cyl_inf]
    exact (P.iso (tBraid X H)).map_inf _ _
  app_map f p := by
    change T.lcyl H (P.map f p) = P.map (H ◁ₐ f) (T.lcyl H p)
    unfold lcyl
    rw [T.cyl_map, ← P.map_seq, ← P.map_seq, tBraid_nat]
  app_pre f p := by
    change T.lcyl H (P.pre f p) = P.pre (H ◁ₐ f) (T.lcyl H p)
    unfold lcyl
    rw [T.cyl_pre]
    exact map_pre_square P (tBraid_nat ..) _

theorem compat_spectate (H : C) : T.Compat (T.spectate H) (T.lcylMate H) :=
  fun Y _ p => T.lcyl_cyl_eq H Y p

end OAI.NumberTheory.Langlands.TensorPP
