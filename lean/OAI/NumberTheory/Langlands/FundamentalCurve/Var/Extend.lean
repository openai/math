module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Plus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Mass

/-!
# Price compatibility
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

section
variable {N : Ac.{0}} {P : Palette N} {m n : Machine P} {A B : Shape}

/-- Extend by fresh anchors. -/
abbrev Machine.Emb.more (i : m.Emb n) (f : A.pos ↪ B.pos) :
    (m.plus A).Emb (n.plus B) :=
  ⟨i.a.sumMap f, i.p.relabel (Plug.plug (fstA n.A B))⟩

end

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc
variable {B : Shape}

lemma Free.more {i : m.Emb n} (hi : D.Free i) (f : A.pos ↪ B.pos) :
    D.Free (i.more f) := by
  rw [D.free_iff] at *
  intro κ q hq
  obtain ⟨x, hx, hx'⟩ := hi q hq
  refine ⟨fromCols x 0, ?_, ?_⟩
  · rw [M.mul_entry] at hx ⊢
    refine Matrix.ext fun a k => ?_
    cases k with
    | inl k => exact congrArg (fun z => z a k) hx
    | inr => rfl
  · change fromCols x 0 * D.L.queries (shiftL (fstA n.A B) n.pins) = q
    rw [D.L.queries_shiftL, ← Matrix.mul_assoc, M.mul_entry]
    exact hx'

end Arc

namespace Voice
variable [SurfaceTheorem] {V : Voice D}

namespace Audible

/-- Any legal interface and any link can be sized for a unit pulse. -/
lemma quote_exists {X} (h : D.Legal m X) (z : M.Rect m.A.pos Unit) :
    ∃ w, D.Legal (m.plus .leaf) (M.attach X z w) ∧
      ∃ n, ∃ i : (m.plus .leaf).Emb n, D.At i (M.attach X z w) := by
  obtain ⟨_, g⟩ := (h.eventually_plus (A := Shape.leaf) z).exists
  exact ⟨_, g, g.exists_at⟩

variable [PriceTheorem] (v : V.Audible)
include v

omit [SurfaceTheorem] in
lemma rules : V.Priced := PriceTheorem.priced v

omit [SurfaceTheorem] in
lemma key_price {p : V.Air .leaf} (hp : V.col p = M.eye _)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    {X z w} (hx : D.Legal (m.plus .leaf) (M.attach X z w))
    {i : (m.plus .leaf).Emb n} (hi : D.At i (M.attach X z w)) (t : ℝ) :
    V.price X z t J = V.tune i p t J := by
  have e := v.rules.consistent J p t i ht hx hi
  rw [hp, M.mul_eye] at e
  exact e

lemma price_extend {i : m.Emb n} (hi : D.Free i) {Y} (h : D.Legal n Y)
    (z : M.Rect n.A.pos Unit) (t : ℝ) (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula) :
    V.price Y z t (J.refMap (fun T => T.extend i)) =
      V.price (Y.submatrix i.a i.a) (z.submatrix i.a id) t J := by
  obtain ⟨p, _, hp⟩ := v.key
  obtain ⟨w, hw, _, j, hj⟩ := quote_exists h z
  let s := i.more (Function.Embedding.refl Shape.leaf.pos)
  have e : (M.attach Y z w).submatrix s.a s.a =
      M.attach (Y.submatrix i.a i.a) (z.submatrix i.a id) w :=
    M.attach_submatrix _ _ _ _ id
  have h' := hw.restrict s
  have hj' := hj.restrict (hi.more (Function.Embedding.refl Shape.leaf.pos))
  rw [e] at h' hj'
  have ht' : (J.refMap (fun T => T.extend i)).Uses D.Formula :=
    (CutTilt.uses_refMap ..).mpr (ht.mono fun _ hy => Rule.Template.extend hy _)
  rw [v.key_price hp _ ht' hw hj, v.key_price hp J ht h' hj', tune, report, ← CutTilt.refMap_comp]
  rfl

end Audible
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
