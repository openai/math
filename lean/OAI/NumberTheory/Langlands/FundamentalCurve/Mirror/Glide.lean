module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Aerial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Traction

/-! Glide: precision motion at a camera. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space

variable {d : Type} [Fintype d] [Phases] {C : Ac.{0}} [Space C] [Abel C] {X : C}

structure Glide (R : (d → ℤ) → Ribbon X) (T : Matrix d d ℤ) (v : Slider d X) : Prop
    extends v.Fits T where
  routes (p a b c u) :
    ((R p).tape c u).routes ((R p).tape c (u - twist T 0 p (b-a))) id (v.path p a b)

variable {R : (d → ℤ) → Ribbon X} {T : Matrix d d ℤ} {v : Slider d X}

lemma Glide.stable [DecidableEq d] (h : Glide R 1 v)
    {π : Sb X → Prop} (hv : ∀ a b A, π A → (v a b).push A ≤ A) {p} (hp : p ≠ 0) :
    (R p).Stable π := by
  intro u w
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  let b : d → P := Pi.single j ((u-w) / p j)
  have hp' : (p j : P) ≠ 0 := by exact_mod_cast hj
  have he : u - twist 1 0 p (b-0) = w := by
    rw [twist,mp_one,one_mulVec,sub_zero,add_zero]
    rw [show b = Pi.single j _ from rfl,dotProduct_single,vp_apply,mul_div_cancel₀ _ hp',sub_sub_cancel]
  refine ⟨v.path p 0 b, fun s => (h.iso _ _).monic, fun s => hv _ _, fun c => ?_⟩
  nth_rw 1 [← he]
  exact h.routes _ _ _ _ _


lemma Mosaic.glide [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
    {m : Mosaic (d → ℤ) X} {n : ℤ} (h : ∀ p, (m.ribbon p).Rollback (R p) n)
    {w : ∀ i, Slider d (m.piece i)}
    (hw : ∀ i, Traction (m.tile i) n T (w i))
    (hv : ∀ a b i, v a b ≫ₐ m.split.proj i = m.split.proj i ≫ₐ w i a b) :
    Glide R T v := by
  have eq {f g : Mor X X} (he : ∀ i, f ≫ₐ m.split.proj i = g ≫ₐ m.split.proj i) :
      f = g := Mor.ext (fun x => Fold.ext m.split fun i => by
        rw [← Mor.seq_apply, ← Mor.seq_apply, he])
  have fit : v.Fits T := {
    same a := eq fun i => by rw [hv,(hw i).same,Mor.seq_aid,Mor.aid_seq]
    seq a b c := eq fun i => by
      rw [Mor.seq_assoc,hv,← Mor.seq_assoc,hv,Mor.seq_assoc,(hw i).seq,hv]
    line a p b s l hl := eq fun i => by
      rw [hv,(hw i).line _ _ _ _ hl,Space.seq_smul,Space.smul_seq,hv]
  }
  refine ⟨fit, fun p a b c u f hf => ?_⟩
  obtain ⟨hf,hd⟩ := (h p).mp hf
  refine (h p).mpr ⟨m.mem_curve.mpr (fun i => ?_), fun s l hl => ?_⟩

  · rw [mul_sub]
    simp only [Slider.path, ← Mor.seq_apply, hv]
    simp only [Mor.seq_apply]
    exact ((hw i).retunes p a b).routes _ _ _ (m.proj hf i)
  · simp only [id_eq, hd _ hl, fit.path_deck _ _ _ _ hl, Space.smul_apply, Space.map_smul,
      ← mul_smul, ← multiplier_mul, add_zero]
    rw [sub_eq_add_neg u]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
