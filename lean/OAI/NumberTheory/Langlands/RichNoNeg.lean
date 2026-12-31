module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.Cube.Ribbon
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.CategoryTheory Limits

namespace DGCat

variable {C : DGCat} [Stable C]

theorem noNeg_source (X Y : C.Obj) :
    C.NoNeg X Y ↔ ∀ n : ℤ, n < 0 → Subsingleton (C.triCat.shift X (-n) ⟶ Y) :=
  forall_congr' fun n => forall_congr' fun _ =>
    (Shift.sourceTri C X Y n).toEquiv.subsingleton_congr

namespace NoNeg

variable {A X Y Z : C.Obj}

theorem right_zero (z : IsZero X) : C.NoNeg A X := by
  rw [noNeg_source]
  exact fun _ _ => ⟨fun _ _ => z.eq_of_tgt _ _⟩

theorem right_retract (r : Retract X Y) (y : C.NoNeg A Y) : C.NoNeg A X := by
  rw [noNeg_source] at *
  refine fun n h => ⟨fun f g => ?_⟩
  rw [← Category.comp_id f, ← Category.comp_id g, ← r.retract, ← Category.assoc,
    ← Category.assoc, (y n h).allEq (f ≫ r.i) (g ≫ r.i)]

theorem right_mid (e : C.triCat.ext X Y Z) (x : C.NoNeg A X) (z : C.NoNeg A Z) :
    C.NoNeg A Y := by
  rw [noNeg_source] at *
  intro n hn
  have k := e.right ((x n hn).allEq · 0) ((z n hn).allEq · 0)
  exact ⟨fun f g => (k f).trans (k g).symm⟩

theorem right_first (e : C.triCat.ext X Y Z) (y : C.NoNeg A Y) (z : C.NoNeg A Z) :
    C.NoNeg A X := by
  rw [noNeg_shift] at *
  intro n hn
  have k := ((e.shift n).rot' (C.triCat.susp_shift' Z n)).right
    ((z (n-1) (by omega)).allEq · 0) ((y n hn).allEq · 0)
  exact ⟨fun f g => (k f).trans (k g).symm⟩

theorem right_sum {ι : Type*} [Fintype ι] {B : ι → C.Obj}
    {p : ∀ i, X ⟶ B i} {j : ∀ i, B i ⟶ X}
    (sum : ∑ i, p i ≫ j i = 𝟙 X) (h : ∀ i, C.NoNeg A (B i)) : C.NoNeg A X := by
  rw [noNeg_source]
  intro n hn
  constructor
  intro f g
  rw [← Category.comp_id f, ← Category.comp_id g, ← sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w := (noNeg_source ..).mp (h i) n hn
  rw [← Category.assoc, ← Category.assoc, w.allEq (f ≫ p i) (g ≫ p i)]

open Cube

theorem right_bot {n : ℕ} {K : Vtx n ⥤ C.triCat}
    (r : Resolved K) (h : ∀ v ≠ ⊥, C.NoNeg A (K.obj v)) :
    C.NoNeg A (K.obj ⊥) := by
  obtain ⟨L,i,p,d,di,_,sum,_,R,z⟩ := r
  have w : level (⊥ : Vtx n) = 0 := by simp [level]
  have l (k : ℕ) : C.NoNeg A (L (k+1)) :=
    right_sum (sum _) fun ⟨v,vk⟩ => h v (by rintro rfl; rw [w] at vk; omega)
  have t (k : ℕ) (hk : k ≤ n) : C.NoNeg A (R.Z (k+1)) := by
    induction hk using Nat.decreasingInduction with
    | self => exact right_zero (z _ (by omega))
    | of_succ k _ ih => exact right_first (R.tri _).ext (l k) ih
  let o : Layer n 0 := ⟨⊥, w⟩
  exact right_retract ⟨i _ o,p _ o,di _ o⟩
    (right_mid (R.tri _).ext (right_zero R.zero) (t 0 (Nat.zero_le _)))

end NoNeg
end DGCat
end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG Limits Lab Probe

variable {ι : Type} {S : Test ι} {d : ℕ}

private theorem far (L : Lab ι) {q} (pq : L.Pos (qr q)) (a b : ι → ℚ) :
    ∃ r : ℚ, 0 ≤ r ∧ ∀ s : ℚ, r ≤ s → L.Pos (qr (b + s • q) - qr a) := by
  obtain ⟨k,k0,g⟩ := pq.exists_fits (qr a - qr b)
  obtain ⟨r,kr⟩ := exists_rat_gt k
  refine ⟨r,by exact_mod_cast (k0.trans kr).le,fun s rs => ?_⟩
  have eqn : qr (b + s • q) - qr a =
      ((s:ℝ) - k) • qr q + (k • qr q - (qr a - qr b)) := by
    rw [sub_smul,map_add,map_smul,Rat.cast_smul_eq_qsmul]
    abel
  rw [eqn]
  refine (pq.smul (sub_pos.mpr (kr.trans_le ?_))).add_nn g.le.nn_sub
  exact_mod_cast rs

theorem Rich.noNeg [RoofLaw] (h : S.Rich d) (a b : S.Packet) :
    S.T.NoNeg (S.gen.obj a) (S.gen.obj b) := by
  obtain ⟨q,pq⟩ := S.cone.exists_qpos
  obtain ⟨r,r0,far⟩ := far S.cone pq (S.label a) (S.label b)
  let s : Stencil Unit ι := ⟨S.label b, fun _ => q⟩
  obtain ⟨g,_,P⟩ := h.pencil s (fun _ => pq)
  obtain ⟨P⟩ := P
  let K := koszul g 0 () r0 ⋙ P.f
  have lab (v) : S.label (K.obj v) = S.label b +
      (∑ j, Koszul.weight g () r v j) • q := by
    rw [show K.obj v = P.f.obj (bundle g (Koszul.level g 0 () r v)) from rfl, P.label]
    simp [s, Stencil.label, Stencil.mat, Euler.columns_apply, Koszul.level, -map_sum]
  have btm : S.label (K.obj ⊥) = S.label b := by
    simp [lab,Koszul.weight]
  have pos : 0 < S.rank (K.obj ⊥) :=
    (P.rank (Koszul.level g 0 () r ⊥)).symm ▸ zero_lt_one
  refine h.toRanked.of_rank_pos (p := S.T.NoNeg (S.gen.obj a)) DGCat.NoNeg.right_retract
    (fun x y => DGCat.NoNeg.right_mid (S.T.triCat.biprod_tri _ _).ext x y) btm pos ?_
  have z := S.null_iff.mp (P.koszul 0 () r0)
  have res := Cube.resolved_of_zero (D := S.T.triCat) K S.q.h S.q.exact z
  have res' : Cube.Resolved (D := S.T.triCat) (K ⋙ S.gen) := res
  change S.T.NoNeg (S.gen.obj a) ((K ⋙ S.gen).obj ⊥)
  refine DGCat.NoNeg.right_bot res' fun v ne => ?_
  change S.T.NoNeg (S.gen.obj a) (S.gen.obj (K.obj v))
  rw [DGCat.noNeg_shift]
  refine fun n hn => h.concentrated a (K.obj v) ?_ n hn.ne
  rw [lab]
  apply far
  obtain ⟨j,nj⟩ : ∃ j, v j := by
    by_contra! z
    exact ne (funext fun i => by simpa using z i)
  have t := Finset.single_le_sum (f := Koszul.weight g () r v)
    (fun i _ => by unfold Koszul.weight; split <;> simp [r0])
    (Finset.mem_univ j)
  simpa [Koszul.weight,nj] using t

end OAI.NumberTheory.Langlands.LatticeModifications.Test
