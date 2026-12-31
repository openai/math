module

public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# The replica descent estimate in arbitrary frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
open scoped Ac

open TFun

variable {D N : Ac.{0}} [Tensor D] [Tensor N] [Abel D] [Measured D] [TensorMeasured D]
variable {F : TFun N D} {A B : N} {X Y : D}
variable (a : F.Frame A X) (b : F.Frame B Y)

private abbrev cut (p : Sb X) : F.wireSys.pred A := a.iso.sub p

private lemma cyl (p : Sb X) :
    F.wireSys.ten.cyl B (cut a p) = cut (a.tensor b) (p.tensor ⊤) := by
  change (F.mul A B).hom.push ((tRight (F B)).sub (a.iso.sub p)) =
    (a.iso.hom ⊗ₐ b.iso.hom ≫ₐ (F.mul A B).hom).push _
  rw [Mor.seq_push, Sb.push_tensor, Mor.push_top, b.iso.hom_epic.range, Sb.tensor_top]
  rfl

private lemma lifted {f : Mor A B} {g : Mor X Y} (h : a.Lifts b f g) (p : Sb X) :
    F.wireSys.map f (cut a p) = cut b (g.push p) := by
  change (F.map f).push (a.iso.hom.push p) = b.iso.hom.push (g.push p)
  rw [← Mor.seq_push, ← Mor.seq_push, h.eq]

private lemma dist_cut (p q : Sb X) :
    dist (cut a p) (cut a q) = rdist p q := by
  have rank (u : Sb X) : rk (a.iso.sub u) = rk u := (len _).sb_push_monic a.iso.hom_monic u
  change rdist (a.iso.sub p) (a.iso.sub q) = _
  rw [rdist_eq, ← map_sup, ← map_inf, rank, rank, ← rdist_eq]

lemma framed [F.wireSys.Attained] (a : F.Frame A X) (b : F.Frame B Y)
    (hy : len D Y = 1) (p : Sb (X ⊗ₒ Y)) :
    ∃ x : Sb X, rdist (x.tensor ⊤) p ≤
      let z := (tAssoc X Y Y).sub (p.tensor ⊤)
      rdist z (((tLeft X).iso (tBraid Y Y)).sub z) := by
  have mass : F.wireSys.mass B = 1 :=
    ((len D).sb_top (F B)).trans (((len D).iso b.iso.symm).trans hy)
  obtain ⟨u, h⟩ := F.wireSys.descend (by rw [mass]; exact zero_lt_one)
    (cut (a.tensor b) p)
  obtain ⟨x, hx⟩ := a.iso.sub.surjective u
  change cut a x = u at hx
  refine ⟨x, ?_⟩
  rw [← hx, mass, mul_one, cyl a b, dist_cut] at h
  rw [WireSys.replicaDist, TensorPP.cyl13, TensorPP.cyl12, cyl _ b,
    lifted _ _ (a.lifts_tAssoc b b),
    lifted _ _ (a.lifts_aid.tensor (b.lifts_tBraid b)), dist_cut] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
