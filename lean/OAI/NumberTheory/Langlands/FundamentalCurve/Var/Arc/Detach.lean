module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pair
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Decoupled scroll mass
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

lemma scroll_keeps (ht : D.Formula T) (i : m.Emb n) (c : Loom D.P m.A) (w) :
    rk (T _ (i.trans (.take _ (shiftL i.a c)))) ≤ rk (D.scroll c w T n i) := by
  rw [← rk_iso (unfurl n (shiftL i.a c) E)]
  refine rk_mono (le_inf ((Mor.push_mono _ (ht.le ..)).trans (unfurl_apply ..).le) ?_)
  rw [← Mor.push_le_iff, ← Mor.seq_push]
  have e : (unfurl n (shiftL i.a c) E).hom ≫ₐ n.amb ◁ₐ (E ◁ₐ (D.L.batch c w).map) =
      pay n (shiftL i.a c) (D.L.batch c w).map E ≫ₐ (tAssoc ..).hom := by
    unfold unfurl hatch pay leanRight
    strings!
  rw [e,Mor.seq_push]
  exact Mor.push_mono _ ((Template.structural D.scene D.badge ht).pay_le ..)

lemma detached (ht : D.Formula T) (i : m.Emb n) (d : Machine D.P) (c : Loom D.P d.A) :
    rk (T _ ((i.trans (.left n d)).trans (.take _ (shiftL (sndA n.A d.A) c)))) =
      rk (T n i) * D.S.total (d.take c) ∧
    D.S.total ((n.pair d).take (shiftL (sndA n.A d.A) c)) =
      D.S.total n * D.S.total (d.take c) := by
  let u : ((n.pair d).take (shiftL (sndA n.A d.A) c)).Iso (n.pair (d.take c)) :=
    .pins ((Ctx.Iso.assoc ..).trans ((Ctx.Iso.refl _).pair (Ctx.Iso.relabelPair ..)))
  rw [← Scene.total_iso D.scene u, Scene.total_pair D.scene]
  refine ⟨?_, rfl⟩
  rw [← rk_iso (u.coh.tensor (IsoA.refl E))]
  erw [ht.natural _ u, (Template.structural D.scene D.badge ht).pair i (d.take c)]
  rw [tote,rk_iso,Sb.rk_tensor]
  rfl

variable [SurfaceTheorem]

lemma detach (ht : D.Formula T) (hx : D.Legal m X) {Y} (hy : D.Legal d Y)
    (c : Loom D.P d.A) (w) :
    let c' := shiftL (sndA m.A d.A) c
    let Z := M.attach X 0 Y
    D.mass T X * D.L.fare c' Z ≤ D.mass (D.scroll c' w (T.extend (.left m d))) Z := by
  intro c' Z
  obtain ⟨n,i,hi⟩ := hx.exists_at
  obtain ⟨l,j,hj⟩ := hy.exists_at
  have h := hi.pair hj
  have ht' := Template.extend ht (.left m d)
  apply le_of_mul_le_mul_left _ h.pos
  have z := D.total_take c' (i.pair j) h.green
  rw [h.cov] at z
  obtain ⟨a,b⟩ := detached ht i l (shiftL j.a c)
  rw [← h.measure (hx.pair hy) (scroll_formula ht' ..),
    mul_left_comm, ← z]
  erw [b,← mul_assoc, mul_comm _ (D.S.total n), ← hi.measure hx ht, ← a]
  exact scroll_keeps ht' (i.pair j) c' w

/-- Shift by any free embedding, preserving scroll mass and fare. -/
lemma Legal.scroll_shift {Y} (hy : D.Legal n Y) (ht : D.Formula T) {i : m.Emb n}
    (hi : D.Free i) (e : Y.submatrix i.a i.a = X) (c : Loom D.P m.A) (w) :
    D.mass (D.scroll (shiftL i.a c) w (T.extend i)) Y = D.mass (D.scroll c w T) X ∧
    D.L.fare (shiftL i.a c) Y = D.L.fare c X := by
  subst X
  rw [← hy.mass_link, ← (hy.restrict i).mass_link]
  exact ⟨hy.mass_extend hi (scroll_formula ht c w),hy.mass_extend hi (Template.link D.scene m c)⟩

lemma detached_shift {Y Z} (hz : D.Legal n Z) (ht : D.Formula T)
    {i : (m.pair d).Emb n} (hi : D.Free i)
    (e : Z.submatrix i.a i.a = M.attach X 0 Y) (c : Loom D.P d.A) (w) :
    let c' := shiftL i.a (shiftL (sndA m.A d.A) c)
    D.mass T X * D.L.fare c' Z ≤
      D.mass (D.scroll c' w (T.extend ((Machine.Emb.left m d).trans i))) Z := by
  have h := hz.restrict i
  rw [e] at h
  obtain ⟨a,b⟩ := hz.scroll_shift (Template.extend ht (.left m d)) hi e _ w
  dsimp only
  erw [a,b]
  exact detach ht (h.restrict (.left m d)) (h.restrict (.right m d)) c w

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
