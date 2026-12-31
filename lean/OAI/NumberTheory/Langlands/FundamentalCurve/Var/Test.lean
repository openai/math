module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Plus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Folio.Bands

/-!
# Mask test as template
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal

namespace Arc
variable (D)

def ship (m : Machine D.P) (c : Loom D.P m.A) (E : N) : Rule m (E ⊗ₒ cash c) :=
  Rule.push (tBraid _ _).hom ((Rule.link D.S m c).amplify ⊤)

lemma ship_formula (m : Machine D.P) (c : Loom D.P m.A) (E : N) :
    D.Formula (D.ship m c E) :=
  Rule.Template.push ((Rule.Template.link D.scene ..).amplify ⊤) _

lemma ship_apply (m : Machine D.P) (c : Loom D.P m.A) (E : N) (i : m.Emb n) :
    D.ship m c E n i = sail (D.S.link n (shiftL i.a c)) E := rfl

def test (x : Plug D.P m.A) (J : Folio (Rule m E)) : Rule m (E ⊗ₒ x.cash) :=
  J.foldr
    (fun j r => Rule.sortLo (_ ◁ₐ (D.L.window x.stamp j.1.1 j.1.2).map) r
      (Rule.amplify j.2 ⊤))
    (D.ship m (.leaf x) E)

lemma test_formula (x : Plug D.P m.A) (J : Folio (Rule m E))
    (h : J.fees.Uses D.Formula) : D.Formula (D.test x J) := by
  induction J with
  | nil => exact D.ship_formula ..
  | cons p J ih =>
    rw [Folio.fees_cons, CutTilt.uses_cons] at h
    exact Rule.Template.sortLo (ih h.2) (Rule.Template.amplify h.1 _) _

lemma test_apply (x : Plug D.P m.A) (J : Folio (Rule m E)) (i : m.Emb n) :
    D.test x J n i =
      D.L.run D.S n (x.plug i.a) (J.label (fun T => T n i)) := by
  induction J with
  | nil => rfl
  | cons p J ih => exact congrArg (· ⊓ _) ih

variable {D}
variable [SurfaceTheorem]

lemma Legal.mass_ship {X} (h : D.Legal m X) (c : Loom D.P m.A) (E : N) :
    D.mass (D.ship m c E) X = len N E * D.L.fare c X := by
  have u := Rule.Template.link (B := D.B) D.scene m c
  rw [ship, h.mass_push_iso (u.amplify _), h.mass_amplify u, Sb.rk_top, h.mass_link, mul_comm]

lemma Legal.test_drop {X Y} (h : D.Legal m X) (g : D.Legal m Y) (p : M.PSD (Y-X))
    (x : Plug D.P m.A) (hx : D.L.spread x.stamp = false)
    (J : Folio (Rule m E)) (ht : J.fees.Uses D.Formula) (hf : J.Fits (len N x.cash)) :
    D.mass (D.test x J) X - D.mass (D.test x J) Y ≤
      len N E * (D.L.fare (.leaf x) X - D.L.fare (.leaf x) Y) +
      (tariff J.fees X - tariff J.fees Y) := by
  induction J with
  | nil =>
    change D.mass (D.ship m (.leaf x) E) _ - D.mass (D.ship m (.leaf x) E) _ ≤ _ + (0-0)
    rw [h.mass_ship, g.mass_ship, mul_sub, sub_self, add_zero]
  | cons j J ih =>
    rcases j with ⟨⟨a,b⟩, t⟩
    rw [Folio.fees_cons] at ht ⊢
    rw [CutTilt.uses_cons] at ht
    let c := D.L.window x.stamp a b
    have hj : 0 ≤ a ∧ a ≤ b ∧ b ≤ len N x.cash := hf.1 _ List.mem_cons_self
    have lenC : len N c.code = ((b-a).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hj.2.1)]
      exact (D.meter.window ⟨hx, hj⟩).1
    refine (h.sort_le g p (D.test_formula _ _ ht.2)
      (Rule.Template.amplify ht.1 ⊤) (_ ◁ₐ c.map)).trans ?_
    refine (add_le_add (ih ht.2 hf.tail) le_rfl).trans ?_
    rw [h.mass_amplify ht.1, g.mass_amplify ht.1, Sb.rk_top, lenC]
    simp only [tariff, List.map_cons, List.sum_cons]
    exact le_of_eq (by ring)

end Arc

lemma tariff_extend [SurfaceTheorem] (i : m.Emb n) (hi : D.Free i) (J : CutTilt (Rule m E))
    (ht : J.Uses D.Formula) {Y} (hy : D.Legal n Y) :
    tariff (J.refMap (fun T => T.extend i)) Y = tariff J (Y.submatrix i.a i.a) := by
  simp only [tariff, CutTilt.refMap, List.map_map]
  congr 1
  refine List.map_congr_left (fun j hj => ?_)
  simp only [Function.comp_apply, hy.mass_extend hi (ht j hj)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
