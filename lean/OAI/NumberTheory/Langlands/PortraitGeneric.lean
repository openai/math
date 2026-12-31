module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Atlas.GenericEmbedding
public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.ERealIntegral

/-!
# Generic embedding of a portrait
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

theorem RankHom.lovasz_le {L M : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice M] [Ranked M] [CutOK M]
    (f : RankHom L M) (D : Degree L) (E : Degree M) {c : ℝ} (hc : 0 ≤ c)
    (lower : ∀ p, ↑c * D p ≤ E (f p)) (total : E ⊤ = ↑c * D ⊤) (x : Score L) :
    ↑c * D.lovasz x ≤ E.lovasz (f.mapScore x) := by
  rw [Degree.lovasz, Degree.lovasz, ← eIntegral_real_mul _ hc]
  apply eIntegral_mono
  intro t
  simp only [Degree.layer, total, RankHom.ge_mapScore]
  split
  · rw [EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top _)]
    exact add_le_add (lower _) le_rfl
  · simpa using lower (x.ge t)

namespace ArithmeticIntersections.Linearize.Portrait

open Geometry.Langlands

open Arith
variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}

@[instance_reducible] def rowF : RowFun C E.B where
  toTFun := P.F
  grade := 1
  active A := A.dim_pos.trans_eq (P.atlas.len_eq A).symm
  dim A := P.atlas.len_eq A

@[instance_reducible] def bundle (A : Row C) : E.Bundle := (P.rowF.row A).bdl

abbrev cut (a : Lamp (G A)) : (P.bundle A).Cut := P.atlas.cut a

theorem rk_cut (a : Lamp (G A)) : rk (P.cut a) = A.dim * rk a.val := by
  rw [G.rk_lamp_val]
  exact P.atlas.rk_cut a

theorem rank (A) : (P.bundle A).rank = A.dim := P.rowF.row_dim A

variable [Full E] [G.Cone] [G.Pure] [∀ A, Recognized (G A)]

attribute [local instance] Measured.rows in
def generic : G.Embedding (E.generic.pull P.rowF) :=
  P.atlas.embedding.trans ((LMS.flags E.G).seqPull P.rowF
    (E.genT.toMeasuredR E.gen_len_row))

theorem toScore (x : G A) :
    (P.rowF.row A).toScore (P.generic x) = P.atlas.flag x := rfl

theorem toScore_lamp (a : Lamp (G A)) :
    (P.rowF.row A).toScore (P.generic a.val) = Score2.ind (P.cut a) :=
  P.atlas.flag_lamp a

theorem lower_lovasz (D : Degree (Lamp (G A)))
    (h : ∀ a, D a = H.d a.val)
    (x : G A) :
    ↑A.dim * D.lovasz (recognition _ x) ≤
      (P.rowF.row A).bdl.degree.lovasz ((P.rowF.row A).toScore (P.generic x)) := by
  have tot : (P.rowF.row A).bdl.degree ⊤ = ↑A.dim * D ⊤ := by
    rw [h]
    change Bundle.d (P.F A.obj) ⊤ = ↑A.dim * H.d (shift (0 : G A) 1)
    rw [H.d_shift, H.d_zero, zero_add, one_mul, ← EReal.coe_mul]
    exact P.top A
  exact (P.atlas.toSb A).lovasz_le D _ A.dim_pos.le
    (fun a => by rw [h]; exact P.lower a) tot _

end ArithmeticIntersections.Linearize.Portrait
end OAI.NumberTheory.Langlands
