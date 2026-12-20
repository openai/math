module

public import OAI.NumberTheory.ShaFiniteness.Arch.Tiles
public import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Leakage on blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR

variable {C : Stage} {X : C.Obj}

namespace Stage.Obj.Hom

variable {Y : C.Obj}

lemma gap_add_map (a b : X ⟶ₒ Y) (U V) :
    gap ((a+b).map U) V ≤ gap (a.map U) V + gap (b.map U) V :=
  (gap_mono_left (add_map_le le_sup_left le_sup_right) _).trans (gap_add_source ..)

lemma gap_sum_map {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) (U V) :
    gap ((∑ i ∈ s, f i).map U) V ≤ ∑ i ∈ s, gap ((f i).map U) V :=
  le_trans (gap_mono_left (sum_map_le fun _ hi =>
    Finset.le_sup (f := fun i => (f i).map U) hi) V) (gap_sup_sum ..)

lemma gap_map_dist [C.Full] (a : X ⟶ₒ Y) (U V U' V') :
    gap (a.map U) V ≤ gap (a.map U') V' + dist U U' + dist V V' := by
  linarith only [gap_triangle (a.map U) (a.map U') V, a.gap_map_le_map U U',
    gap_triangle (a.map U') V' V, gap_le_dist U U', gap_le_dist V' V, dist_comm V' V]

lemma len_mul_range_le_left (a b : X ⟶ₒ X) :
    len (a*b).range ≤ len a.range :=
  len_mono (by rw [← map_top, mul_map]; exact map_le_range ..)

lemma len_mul_range_le_right (a b : X ⟶ₒ X) :
    len (a*b).range ≤ len b.range := by
  rw [← map_top,mul_map,map_top]; exact a.len_map_le _

lemma Stable.range {a b : X ⟶ₒ X} (h : Commute a b) : a.Stable b.range := by
  rw [← map_top]; exact Stable.top.map h.eq

end Stage.Obj.Hom

namespace Tiles

variable [C.Full] {ι : Type} [Fintype ι] (T : Tiles X ι)

def blocks := T.ortho.blocks T.sum_one

lemma block (i) : T.blocks.block i = (T.e i).range := rfl

lemma split (U) : T.blocks.Split U ↔ ∀ i, (T.e i).Stable U :=
  T.ortho.blocks_split ..

lemma map_glue (U : ι → X.Cut) (i : ι) :
    (T.e i).map (T.blocks.glue U) = T.blocks.block i ⊓ U i := by
  rw [Hom.map_eq_inf (T.ortho.sq i)
    ((T.split _).mp (T.blocks.split_glue U) i), ← block, inf_comm, Blocks.block_inf_glue]

lemma glue_map {U : ι → X.Cut} (h : ∀ i, (T.e i).Stable (U i)) :
    T.blocks.glue U = ⨆ i, (T.e i).map (U i) :=
  iSup_congr fun i => by rw [Hom.map_eq_inf (T.ortho.sq i) (h i),block,inf_comm]

lemma gap_glue (a : X ⟶ₒ X) (U V : ι → X.Cut) :
    gap (a.map (T.blocks.glue U)) (T.blocks.glue V) ≤
      ∑ i, ∑ j, gap ((T.cell a i j).map (U j)) (V i) := by
  conv_lhs => rw [← T.sum_cell a]
  refine (Hom.gap_sum_map ..).trans (Finset.sum_le_sum fun i _ =>
    (Hom.gap_sum_map ..).trans (Finset.sum_le_sum fun j _ => ?_))
  have h₁ : (T.cell a i j).map (T.blocks.glue U) ≤ (T.cell a i j).map (U j) := by
    have e : T.cell a i j * T.e j = T.cell a i j := by rw [cell,mul_assoc,T.ortho.sq]
    nth_rw 1 [← e]
    rw [Hom.mul_map,map_glue]
    exact Hom.map_mono _ inf_le_right
  have h₂ : (T.cell a i j).map (U j) ≤ T.blocks.block i := by
    rw [cell,mul_assoc,Hom.mul_map]
    exact Hom.map_le_range ..
  refine (gap_mono_left h₁ _).trans ?_
  rw [gap_eq,gap_eq]
  nth_rw 2 [← inf_eq_left.mpr h₂]
  rw [inf_assoc,Blocks.block_inf_glue,← inf_assoc,inf_eq_left.mpr h₂]

lemma map_glue_le {a : X ⟶ₒ X} {U V : ι → X.Cut}
    (h : ∀ i j, (T.cell a i j).map (U j) ≤ V i) :
    a.map (T.blocks.glue U) ≤ T.blocks.glue V := by
  have g := T.gap_glue a U V
  apply le_of_gap
  simpa [gap_of_le (h _ _)] using g

variable {κ : Type} [Fintype κ] (T' : Tiles X κ)
  (h : ∀ i j, Commute (T.e i) (T'.e j))

omit [C.Full] in
def joint (h : ∀ i j, Commute (T.e i) (T'.e j)) : Tiles X (ι × κ) where
  e x := T.e x.1 * T'.e x.2
  ortho := by
    constructor
    · intro x
      rw [mul_assoc, (h _ _).symm.left_comm, T'.ortho.sq, ← mul_assoc, T.ortho.sq]
    · intro x y hxy
      rw [mul_assoc, (h _ _).symm.left_comm, ← mul_assoc]
      by_cases hx : x.1 = y.1
      · rw [T'.ortho.mul (fun hy => hxy (Prod.ext hx hy)), mul_zero]
      · rw [T.ortho.mul hx, zero_mul]
  sum_one := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, T'.sum_one, T.sum_one]
lemma joint_glue {U : ι → X.Cut}
    (h₁ : ∀ i, (T.e i).Stable (U i)) (h₂ : ∀ i j, (T'.e j).Stable (U i)) :
    (T.joint T' h).blocks.glue (fun x => U x.1) = T.blocks.glue U := by
  rw [(T.joint T' h).glue_map (fun x => (h₁ _).mul (h₂ _ _)), T.glue_map h₁,
    iSup_prod]
  refine iSup_congr fun i => ?_
  change ⨆ j, (T.e i * T'.e j).map (U i) = _
  simp_rw [Hom.mul_map]
  rw [← Hom.map_iSup, Ortho.iSup_map T'.sum_one (h₂ i)]

end Tiles
end OAI.NumberTheory.ShaFiniteness
