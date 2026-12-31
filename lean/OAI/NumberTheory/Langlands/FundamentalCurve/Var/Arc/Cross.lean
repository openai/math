module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Scroll

/-!
# Crossing by grant: short against any subcontract
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Rule
namespace Arc
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {c p : Loom D.P m.A} {w u : c.pos → Portion M}
variable {v : p.pos → Portion M} {Y : M.Sq m.A.pos}

variable (D) in
structure Cross (m : Machine D.P) (p : Loom D.P m.A) (X Y : M.Sq m.A.pos) : Prop where
  legal : D.Legal m X
  sp : D.L.AllSpread p
  pd : M.PD (M.resp X (D.L.queries p))
  eqn : Y = M.install X (D.L.queries p)

variable (D) in
def rate (p : Loom D.P A) (v) (X) := D.paylen p v / D.L.fare p X

variable (D) in
def Slick (m : Machine D.P) (X : M.Sq m.A.pos) (c p : Loom D.P m.A)
    (v : p.pos → Portion M) (η : ℝ) :=
  ∀ {n} (i : m.Emb n), D.At i X →
    D.L.defect D.S (n.take (shiftL i.a c)) (shiftL i.a p) v ≤
      D.S.total (n.take (shiftL i.a p)) * η

namespace Cross
variable (C : D.Cross m p X Y)

lemma pos (h : D.Cross m p X Y) : 0 < D.L.fare p X := D.fare_pos h.sp h.pd

lemma rate_nn (h : D.Cross m p X Y) (v) : 0 ≤ D.rate p v X :=
  div_nonneg ((len N).nonneg _) h.pos.le

lemma post (h : D.Cross m p X Y) : D.Legal (m.take p) Y :=
  h.eqn.symm ▸ h.legal.add h.sp h.pd

lemma add (h : D.Cross m p X Y) {i : m.Emb n} (hi : D.At i X) :
    D.At (i.add p) Y := h.eqn.symm ▸ hi.add h.sp h.pd

include C

lemma rew {i : m.Emb n} (hi : D.At i X) (v a) :
    D.S.total (n.take (shiftL i.a p)) * (a * D.rate p v X) =
      D.S.total n * a * D.paylen p v := by
  rw [D.total_take _ _ hi.green, hi.cov, rate]
  field_simp [C.pos.ne']

variable [SurfaceTheorem]

lemma transfer {A : Rule m E} {W : Rule (m.take p) E}
    (h : Grant A T (D.L.batch p v).map W)
    (ht : D.Formula T) (hw : D.Formula W)
    (hu : D.Formula U) (hua : U ≤ A) :
    D.short (U.fat p) W Y ≤ D.short U T X * D.rate p v X := by
  obtain ⟨n,i,hi⟩ := C.legal.exists_at
  apply le_of_mul_le_mul_left _ (C.add hi).pos
  rw [← (C.add hi).gauge C.post (Template.extend hu _) hw,C.rew hi,← hi.gauge C.legal hu ht]
  exact h.gap_fat (Template.structural D.scene D.badge hu) hua i

lemma upper {T : Rule m (E ⊗ₒ cash c)} {W : Rule (m.take p) (E ⊗ₒ cash c)}
    (h : Grant (D.hold m c E) T (D.L.batch p v).map W)
    (ht : D.Formula T) (hw : D.Formula W)
    {η} (s : D.Slick m X c p v η) :
    D.mass W Y ≤ D.mass T X * D.rate p v X + η * len N E := by
  obtain ⟨n,i,hi⟩ := C.legal.exists_at
  apply le_of_mul_le_mul_left _ (C.add hi).pos
  rw [← (C.add hi).measure C.post hw, mul_add,C.rew hi,← hi.measure C.legal ht,
    ← mul_assoc, paylen,← Sb.rk_top,← Sb.rk_tensor]
  exact (D.L.pay_swing D.scene (shiftL i.a p) (shiftL i.a c) (h.le i) v).trans
    (add_le_add (rk_mono (h.push i))
      (mul_le_mul_of_nonneg_right (s i hi) ((len N).nonneg E)))

end Cross

lemma grant_inside {A : Rule m E} {W : Rule (m.take p) E} {f : Mor (cash p) F}
    (h : Grant A T f W) (ha : D.Formula A) (hw : D.Formula W) :
    W ≤ A.fat p :=
  (curry_le_iff _ hw.natural (Template.extend ha _).natural).mp
    (fun _ i => Mor.push_mono _ (h.le i))

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
