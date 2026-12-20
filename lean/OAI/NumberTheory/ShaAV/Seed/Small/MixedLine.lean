module

public import OAI.NumberTheory.ShaAV.Seed.Small.MixedFormula
public import OAI.NumberTheory.ShaAV.Seed.Sec
import OAI.NumberTheory.ShaAV.Line.ShiftProof
import OAI.NumberTheory.ShaAV.Seed.SecLine

/-!
# Mixed sections: line bundle formula
-/

public section
noncomputable section

namespace SAV.SeedSmall.Shape

open PV

variable {n : ℕ} (S : Shape n) {X : AV} [X.Standard] {Z : PV} {x y : Z → X}

private lemma normer (hx : Z.Reg X x) (m : ℕ) :
    let H := fun f => Z.pull X f X.hyper
    (H x ^ (m^2) / H (m • x)).Unit (fun z => X.normer m (x z)) := by
  have h := (X.normer_unit m).comp hx
  rw [X.pull_normerLine hx, Int.natAbs_natCast, natCast_zsmul] at h
  exact h

private lemma frame_mem (hx : Z.Reg X x) (hy : Z.Reg X y) :
    let H := fun f => Z.pull X f X.hyper
    (fun z => S.frame (x z) (y z)) ∈
      ((H (y - n • x) * H (n • y)) / (H y * ∏ j, H (S.factor x y j))).Γ := by
  intro H
  rw [← S.ratio_mixed H]
  simp only [frame, ← Finset.prod_apply]
  exact Line.mul_mem
    (((X.shift_unit hx hy n).div (X.shift_unit hy hx n)).div (normer hy n)).mem
    (Line.prod_mem fun j _ => (normer hx (S.d j)).mem)

lemma raw_mem (i : Fin 6 → X.ι) (c : X) :
    (fun z => S.raw i (c-z) (n • c)) ∈ X.sec n 1 := by
  let x : X → X := fun z => c-z
  let y : X → X := fun _ => n • c
  have hx : X.Reg X x := (Reg.const _ _ c).sub (Reg.id X)
  have hy : X.Reg X y := Reg.const _ _ _
  have hr (j) : X.Reg X (S.factor x y j) := (hx.nsmul _).sub (hy.nsmul _)
  have h := Line.mul_mem (frame_mem S hx hy)
    (Line.prod_mem (s := Finset.univ) fun j _ =>
      Line.comp_mem (X.var_mem_Γ (i j)) (hr j))
  have target : y - n • x = (n • ·) := by
    funext z
    change n • c - n • (c-z) = _
    rw [smul_sub, sub_sub_cancel]
  dsimp only at h
  rw [target, show n • y = (fun _ => n • (n • c)) from rfl, pull_const,
    show X.pull X y X.hyper = 1 from pull_const .., mul_one, one_mul, div_mul_cancel] at h
  rw [X.sec_eq, pow_one]
  convert h using 1
  funext z
  rw [Pi.mul_apply, Finset.prod_apply]
  rfl

end SAV.SeedSmall.Shape
