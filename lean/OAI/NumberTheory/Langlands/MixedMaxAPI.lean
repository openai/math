module

public import OAI.NumberTheory.Langlands.LMS.MaxAPI
public import OAI.NumberTheory.Langlands.LMS.HullAPI
public import OAI.NumberTheory.Langlands.LMSPull

/-!
# Mixed-row maximal height theorem

Extension of the height construction to the mixed hull, with density of
finite-height points. Used for Paper 1 separation existence and relative
realization.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {G : LMS C}

/-- Generation by dilations of quoted points. -/
def Quotes.Generates (q : G.Quotes) : Prop :=
  G.Generates fun x => ∃ y c t, q.cap y c ∧ 0 < t ∧ dilate t y = x

/-- A maximal height on a mixed hull realizing pure-row quotes. -/
structure HullKit.Result [Rows.MixedData C] (k : HullKit C)
    (q : G.Quotes) (p : G.Section) (n : I → ℝ)
    {L : I → LMS C} (R : ∀ i, G.Solar (L i)) where
  map : ∀ i, (k.hull G).sys.Solar (k.hull (L i)).sys
  solar (i) {A} (x : G A) : map i ((k.hull G).emb x) = (k.hull (L i)).emb (R i x)
  K : (k.hull G).sys.Section
  ext (A : Row C) : K A.mix = (k.hull G).emb (p A)
  zero : p = 0 → K = 0
  bounded : (∀ A, IsScalarBound 0 (p A)) → ∀ A, IsScalarBound 0 (K A)
  H : (k.hull G).sys.Height n _ map
  exact : H.Exact
  regular : H.Regular
  dense (h : q.Generates) (A) : Dense {x : (k.hull G).sys A | H.d x ≠ ⊥}
  top_eq (A) : H.top A = rk (K A)
  upper {A} (x : (k.hull G).sys A) : H.d x ≤ pairing x (K A)
  lower {A} {x : G A} {c} (hx : q.cap x c) :
    ↑(pairing x (p A) - c) ≤ H.d ((k.hull G).emb x)

/-- See `haveMixedMax` in `LMS.MixedMaxClosure`. -/
class HaveMixedMax : Prop where
  dense {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v}
      {G : LMS C} [G.Cone] {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      (H : G.Height n L R)
      (gen : G.Generates fun x => H.d x ≠ ⊥) (A) :
    Dense {x : G A | H.d x ≠ ⊥}
  general {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
      [IsLeftCancelMul (Rows.Grade C)] (k : HullKit C)
      {I : Type v} {G : LMS C} [G.Cone] [G.Pure] {n : I → ℝ} (hn : ∀ i, 0 < n i)
      {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      {q : G.Quotes} {p} {s₀} (hq : q.Budget n R p s₀) :
    Nonempty (k.Result q p n R)
  neutral {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
      [IsLeftCancelMul (Rows.Grade C)] (k : HullKit C)
      {I : Type v} {G : LMS C} [G.Cone] [G.Pure] {n : I → ℝ} (hn : ∀ i, 0 < n i)
      {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      {q : G.Quotes} (hq : q.Balanced n R) :
    Nonempty (k.Result q 0 n R)

end OAI.NumberTheory.Langlands.LMS

namespace OAI.NumberTheory.Langlands

universe u

variable {C D : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C]
  [Tensor D] [Rows D] {b c : Bool}

/-- Restrict domain from mixed to pure rows. Note `Mixed` itself is only
semireducible, so the unmix definitional equalities often need
`change` / `rfl` / `erw` / `simpa using!`. -/
def RowFun.unmix (F : RowFun (Mixed C) D) : RowFun C D where
  toTFun := F.toTFun
  grade := F.grade.comp 1
  active A := F.active A.mix
  dim A := (F.dim A.mix).trans A.dim_mix

theorem RowFun.unmix_row (F : RowFun (Mixed C) D) (A : Row C) :
    F.unmix.row A = F.row A.mix := rfl

namespace LMS

def Embedding.unmix {S : LMS (Mixed C) b} {T : LMS (Mixed C) c}
    (e : S.Embedding T) : S.unmix.Embedding T.unmix where
  toFun x := e x
  dist_map _ _ := e.dist_map _ _
  map_zero _ := e.map_zero _
  map_act _ _ := e.map_act _ _
  map_shift _ _ := e.map_shift _ _
  map_sum _ _ _ := e.map_sum _ _ _
  map_mul _ _ := e.map_mul _ _

def Embedding.unmixPull {S : LMS (Mixed C) b} {T : LMS D c}
    {F : RowFun (Mixed C) D} (e : S.Embedding (T.pull F)) :
    S.unmix.Embedding (T.pull F.unmix) :=
  e.unmix

theorem unmix_pull (T : LMS D c) (F : RowFun (Mixed C) D) :
    (T.pull F).unmix = T.pull F.unmix := rfl

end LMS
end OAI.NumberTheory.Langlands
