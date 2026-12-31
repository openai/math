module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Cuts on registers and cabling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith}
variable {A B C D : Reg R}

def Link.turn (e : Link A B) (x : A.Cut) : B.Cut := e.iso.hom.push x

lemma BS.ge_mv [Coherent R] (F : BS A) (e : Link A B) (t : ℝ) :
    (F.mv e).s.ge t = e.turn (F.s.ge t) := rfl

namespace Link
variable (e : Link A B) (x : A.Cut)

lemma turn_seq (f : Link B C) :
    (e ≫ᵢ f).turn x = f.turn (e.turn x) := Mor.seq_push ..

lemma turn_refl : (refl _).turn x = x := Mor.aid_push ..

lemma turn_symm : e.symm.turn (e.turn x) = x := by rw [← turn_seq, seq_symm, turn_refl]

lemma turn_finset_sup {ι : Type*} (s : Finset ι) (x : ι → A.Cut) :
    e.turn (s.sup x) = s.sup (fun i => e.turn (x i)) :=
  map_finset_sup e.iso.sub ..

lemma turn_top : e.turn ⊤ = ⊤ := map_top e.iso.sub

end Link

variable [NeutralTensor R]

def band (x : A.Cut) (y : B.Cut) : (A ⊗ᵣ B).Cut := x.tensor y

namespace Reg
scoped infixr:80 " ⊗ₓ " => band
end Reg

variable (x : A.Cut) (y : B.Cut) (z : C.Cut) (w : D.Cut)

lemma band_top : (⊤ : A.Cut) ⊗ₓ (⊤ : B.Cut) = ⊤ := Sb.top_tensor_top ..

lemma band_finset_sup {ι : Type*} (s : Finset ι) (Y : ι → B.Cut) :
    x ⊗ₓ s.sup Y = s.sup (fun i => x ⊗ₓ Y i) := by
  let f : SupBotHom B.Cut (A ⊗ᵣ B).Cut :=
    ⟨⟨band x, fun _ _ => Sb.tensor_sup ..⟩, Sb.tensor_bot ..⟩
  exact map_finset_sup f ..

lemma finset_sup_band {ι : Type*} (s : Finset ι) (X : ι → A.Cut) :
    s.sup X ⊗ₓ y = s.sup (fun i => X i ⊗ₓ y) := by
  let f : SupBotHom A.Cut (A ⊗ᵣ B).Cut :=
    ⟨⟨(· ⊗ₓ y), fun _ _ => Sb.sup_tensor ..⟩, Sb.bot_tensor ..⟩
  exact map_finset_sup f ..

namespace Link
variable (e : Link A B) (f : Link C D)

lemma turn_tensor :
    (e ⊗ᵢ f).turn (x ⊗ₓ z) = e.turn x ⊗ₓ f.turn z := Sb.push_tensor ..

lemma turn_before :
    (e.before C).turn (z ⊗ₓ x) = z ⊗ₓ e.turn x := by rw [before, turn_tensor, turn_refl]

lemma turn_after :
    (e.after C).turn (x ⊗ₓ z) = e.turn x ⊗ₓ z := by rw [after, turn_tensor, turn_refl]

lemma turn_braid :
    (braid A B).turn (x ⊗ₓ y) = y ⊗ₓ x := Sb.braid_push_tensor ..

lemma turn_assoc :
    (assoc A B C).turn ((x ⊗ₓ y) ⊗ₓ z) = x ⊗ₓ y ⊗ₓ z := Sb.assoc_push_tensor ..

lemma turn_unassoc :
    (assoc A B C).symm.turn (x ⊗ₓ y ⊗ₓ z) = (x ⊗ₓ y) ⊗ₓ z := by
  rw [← turn_assoc, turn_symm]

lemma turn_swL :
    (swL A B C).turn (x ⊗ₓ y ⊗ₓ z) = y ⊗ₓ x ⊗ₓ z := by
  rw [swL, turn_seq, turn_unassoc, turn_seq, turn_after, turn_braid, turn_assoc]

lemma turn_swR :
    (swR A B C).turn ((x ⊗ₓ y) ⊗ₓ z) = (x ⊗ₓ z) ⊗ₓ y := by
  rw [swR, turn_seq, turn_assoc, turn_seq, turn_before, turn_braid, turn_unassoc]

end Link

namespace BS
variable [Coherent R]

lemma ge_right (F : BS A) (B : Reg R) (t : ℝ) :
    (F ⊗ₛ (0 : BS B)).s.ge t = F.s.ge t ⊗ₓ ⊤ := by
  rw [tensor_zero_s, band, Sb.tensor_top]; rfl

lemma ge_left (F : BS A) (B : Reg R) (t : ℝ) :
    ((0 : BS B) ⊗ₛ F).s.ge t = ⊤ ⊗ₓ F.s.ge t := by
  rw [zero_tensor_s, band, Sb.top_tensor]; rfl

lemma ind_right (B : Reg R) :
    ind x ⊗ₛ (0 : BS B) = ind (x ⊗ₓ ⊤) := by
  apply ext
  rw [tensor_zero_s, band, Sb.tensor_top, ind_s, ind_s, Score.cyl, RankHom.mapScore_ind]
  rfl

lemma ind_left (B : Reg R) :
    (0 : BS B) ⊗ₛ ind x = ind (⊤ ⊗ₓ x) := by
  apply ext
  rw [zero_tensor_s, band, Sb.top_tensor, ind_s, ind_s, Score.lcyl, RankHom.mapScore_ind]
  rfl

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
