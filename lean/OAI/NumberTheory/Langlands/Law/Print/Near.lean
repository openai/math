module

public import OAI.NumberTheory.Langlands.Law.Print.Certificate
public import OAI.NumberTheory.Langlands.Law.Print.Die
public import OAI.NumberTheory.Langlands.Law.Print.Overlap
public import OAI.NumberTheory.Langlands.ActionA.TransverseRestrict
import OAI.NumberTheory.Langlands.Law.Ink.Basic

/-!
# Rank losses of the stamped test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem loss {Y : K} (k : Ink ι Y) (x : Letters ι X) :
    let B := k.B P.S.toBiAF x
    let E := k.E P.S.toBiAF X
    let D := k.D P.S.toBiAF x
    |(len P.H).rk D - len P.H (P.S X Y)| ≤
      rk (B.range ⊓ E.ker) + rk (B.ker ⊓ (aid _ - E).ker) := by
  intro B E D
  have i : B.push D.ker ≤ B.range ⊓ E.ker := by
    rintro _ ⟨w,h : D w = 0,rfl⟩
    refine ⟨⟨w,rfl⟩,?_⟩
    change E (B w) = 0
    rw [← Mor.seq_apply, ← (show D ≫ₐ E = B ≫ₐ E from k.D_E ..), Mor.seq_apply, h, Mor.map_zero]
  have j : D.ker ⊓ B.ker ≤ B.ker ⊓ (aid _ - E).ker := by
    rintro w ⟨h : D w = 0,t : B w = 0⟩
    rw [show D = B ≫ₐ E + (aid _ - E) from k.D_eq .., Mor.add_apply, Mor.seq_apply, t,
      Mor.map_zero, zero_add] at h
    exact ⟨t,h⟩
  rw [abs_sub_comm, ← (len P.H).ker_add_rk D, add_sub_cancel_right,
    abs_of_nonneg (show 0 ≤ (len P.H).sb D.ker from (len P.H).nonneg _), ← (len P.H).sb_push_add B]
  exact add_le_add ((len P.H).sb_mono i) ((len P.H).sb_mono j)

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {j : TFun A K} (hj : j.toAF.Scales 1)
variable {Y : A} {a : Option ι → Mor (j Y) (j Y)} {t : κ} {z : Letters (Dots ι κ) X} {r δ : ℝ}
variable {s : Stamp Y} (hp : p P) (many : Plenty K) (hs : Good s r)
include hj hp many hs

open Transverse

theorem Cert.bound (h : Cert p a t z r δ) (v : Bool)
    {f : Mor s.Z s.Z} (hf : Projects (len A) f (thick (len A Y) r v) 0) :
    rk (bit ((s.ink j a t).B P.S.toBiAF z) v ⊓ (P.S.map (aid X) (j.map f)).ker) ≤ δ := by
  have hb := balanced_of_always v (plate j a t) z many fun b V => (h.act b).bounds hj hp v V
  have proj := hb.project hj hf P.coherent P.meas
  rw [hs.setting.length, mul_one, mul_zero, add_zero, Mor.ker_seq] at proj
  let e := reassoc P.S j X (quad Y) s.C
  rw [← bit_push e (Plate.amp P.S j a t z s), ← map_bit (P.meas.right_exact _),
    ← Mor.push_inf_pull, Sb.rk_eq, Length.sb_push_monic _ e.hom_monic]
  exact proj

theorem Cert.near (hd : 0 ≤ δ) (h : Cert p a t z r (δ / 2)) :
    (s.ink j a t).Near P.S.toBiAF z δ := by
  constructor
  · rw [Plate.read P.S j a t z P.meas hj hs.setting]
    change |(len P.H).rk (eval _ (body z) _) - _| ≤ _
    rw [← score_image, h.rank, sub_self, abs_zero]
    exact hd
  · have i := h.bound hj hp many hs true hs.imProj
    have k := h.bound hj hp many hs false hs.kerProj
    change rk (_ ⊓ ((P.S.left X).map (j.map _)).ker) ≤ _ at k
    rw [AF.map_sub, AF.map_sub, AF.map_aid, AF.map_aid] at k
    exact (loss _ _).trans ((add_le_add i k).trans_eq (add_halves δ))

end OAI.NumberTheory.Langlands.Law.Print
