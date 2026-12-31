module

public import OAI.NumberTheory.Langlands.Rack.Panel
import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Signed families

Closure rules and Jensen inequalities. A positive family transfers
above its central value, a negative family transfers below. Combining
signs (or just harmonicity of rank) yields a mark.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Rack

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v} {A B : Row C}
  {J : JensenTest Ω} {S : LMS C} {g g' : Gens S Ω}
  {x : Ω → S A} {y : Ω → S B} {w : Ω → S A}
  {P : Panel J S} {i : Side}

lemma Signed.performs (hx : Signed J S g i x) (h : g ≤ P.m) :
    Performs P.T {i} x :=
  (hx.face _ h).performs

lemma Mark.signed (hx : Mark J S g x) (i : Side) : Signed J S g i x :=
  signed_of_face fun P h => P.face_of_mem (hx.panel P h)

lemma Mark.of_sum [NatTransferWorks.{u,v}] {a : A.Same B}
    (h : Mark J S g (fun t => S.sum a (x t) (y t))) :
    Mark J S g x ∧ Mark J S g y :=
  ⟨mark_of_panel fun P e => ((Panel.Face.sum_iff _).mp (P.face_of_mem (h.panel P e))).1.mem,
    mark_of_panel fun P e => ((Panel.Face.sum_iff _).mp (P.face_of_mem (h.panel P e))).2.mem⟩

namespace Signed

lemma transfers (hx : Signed J S g i x)
    (h : ∀ {A} {x}, x ∈ g A → Mark J S g' x) :
    Signed J S g' i x :=
  signed_of_face fun P hg => hx.face _ (fun _ _ hy => (h hy).panel P hg)

lemma mono (hx : Signed J S g i x) (h : g ≤ g') : Signed J S g' i x :=
  signed_of_face fun P hg => hx.face P (h.trans hg)

lemma act (hx : Signed J S g i x) (e : A.Iso B) :
    Signed J S g i (fun t => S.act e (x t)) :=
  signed_of_face fun P h => (hx.face P h).act e

lemma sum (hx : Signed J S g i x) (a : A.Same B) (hy : Signed J S g i y) :
    Signed J S g i (fun t => S.sum a (x t) (y t)) :=
  signed_of_face fun P h => (hx.face P h).sum a (hy.face P h)

lemma of_sum {a : A.Same B}
    (h : Signed J S g i (fun t => S.sum a (x t) (y t))) :
    Signed J S g i x ∧ Signed J S g i y :=
  ⟨signed_of_face fun P e => ((Panel.Face.sum_iff _).mp (h.face P e)).1,
    signed_of_face fun P e => ((Panel.Face.sum_iff _).mp (h.face P e)).2⟩

lemma mul (hx : Signed J S g i x) (hy : Signed J S g i y) :
    Signed J S g i (fun t => S.mul (x t) (y t)) :=
  signed_of_face fun P h => (hx.face P h).mul (hy.face P h)

lemma shift (hx : Signed J S g i x) {h} (hh : h ∈ J.h) :
    Signed J S g i (fun t => shift (x t) (h t)) :=
  signed_of_face fun P e => (hx.face P e).shift hh

end Signed

lemma Performs.pos {T : NatTransfer J S} (hx : Performs T {.pos} x) :
    x J.center ≤ T.map A x :=
  hx.le .pos rfl

lemma Performs.neg {T : NatTransfer J S} (hx : Performs T {.neg} x) :
    T.map A x ≤ x J.center :=
  hx.le .neg rfl

namespace Signed

variable [NatTransferWorks.{u,v}]

lemma bounded (hx : Signed J S g i x) (hg : Joint J S g) : HasBound x := by
  obtain ⟨_, h⟩ := hg.panel
  exact (hx.performs h).bounded

lemma rank_le (hx : Signed J S g .pos x) (hg : Joint J S g) :
    rk (x J.center) ≤ J.source (fun t => rk (x t)) := by
  obtain ⟨P, h⟩ := hg.panel
  exact (rk_mono (hx.performs h).pos).trans_eq ((P.T.map A).rank (hx.bounded hg))

lemma le_rank (hx : Signed J S g .neg x) (hg : Joint J S g) :
    J.source (fun t => rk (x t)) ≤ rk (x J.center) := by
  obtain ⟨P, h⟩ := hg.panel
  rw [← (P.T.map A).rank (hx.bounded hg)]
  exact rk_mono (hx.performs h).neg

lemma mark (hx : Signed J S g i x)
    (hr : J.source (fun t => rk (x t)) = rk (x J.center)) :
    Mark J S g x :=
  mark_of_panel fun P h => (hx.face P h).mem_of_rank ⟨i, rfl⟩ hr

lemma gap (hx : Signed J S g .pos x) (hw : Signed J S g .neg w) (hg : Joint J S g) :
    gap (x J.center) (w J.center) ≤ J.source (fun t => gap (x t) (w t)) := by
  obtain ⟨P, h⟩ := hg.panel
  exact (gap_mono_left (hx.performs h).pos _).trans
    ((gap_anti_right (hw.performs h).neg _).trans
      ((P.T.map A).gap_le (hx.bounded hg) (hw.bounded hg)))

end Signed

lemma mark_of_signed [NatTransferWorks.{u,v}] (hp : Signed J S g .pos x)
    (hn : Signed J S g .neg x) : Mark J S g x := by
  by_cases hg : Joint J S g
  · exact hp.mark (le_antisymm (hn.le_rank hg) (hp.rank_le hg))
  · exact fun _ h hm => (hg (hm.1.mono h)).elim

lemma Panel.Face.sup (hx : P.Face {.pos} x) (hw : P.Face {.pos} w) :
    P.Face {.pos} (fun t => x t ⊔ w t) := by
  have b := hx.bounded.btSup hw.bounded
  refine P.face b ?_
  intro _ y hy
  refine ⟨b.lmsMul hy.bounded, ?_⟩
  rintro _ rfl
  rw [S.mul_sup_left]
  refine sup_le ((hx.check hy).pos.trans ?_) ((hw.check hy).pos.trans ?_)
  · exact (P.T.map _).mono (hx.check hy).bounded (b.lmsMul hy.bounded)
      (fun _ => S.mul_mono le_sup_left le_rfl)
  · exact (P.T.map _).mono (hw.check hy).bounded (b.lmsMul hy.bounded)
      (fun _ => S.mul_mono le_sup_right le_rfl)

lemma Panel.Face.inf (hx : P.Face {.neg} x) (hw : P.Face {.neg} w) :
    P.Face {.neg} (fun t => x t ⊓ w t) := by
  have b := hx.bounded.btInf hw.bounded
  refine P.face b ?_
  intro _ y hy
  refine ⟨b.lmsMul hy.bounded, ?_⟩
  rintro _ rfl
  rw [S.mul_inf_left]
  refine le_inf (le_trans ?_ (hx.check hy).neg) (le_trans ?_ (hw.check hy).neg)
  · exact (P.T.map _).mono (b.lmsMul hy.bounded) (hx.check hy).bounded
      (fun _ => S.mul_mono inf_le_left le_rfl)
  · exact (P.T.map _).mono (b.lmsMul hy.bounded) (hw.check hy).bounded
      (fun _ => S.mul_mono inf_le_right le_rfl)

lemma Signed.sup (hx : Signed J S g .pos x) (hw : Signed J S g .pos w) :
    Signed J S g .pos (fun t => x t ⊔ w t) :=
  signed_of_face fun P h => (hx.face P h).sup (hw.face P h)

lemma Signed.inf (hx : Signed J S g .neg x) (hw : Signed J S g .neg w) :
    Signed J S g .neg (fun t => x t ⊓ w t) :=
  signed_of_face fun P h => (hx.face P h).inf (hw.face P h)

lemma Performs.error_le {T : NatTransfer J S} (hw : Performs T {i} w) (bx : HasBound x) :
    i.gap (x J.center) (T.map A x) ≤ i.gap (x J.center) (w J.center) +
      J.source (fun t => i.gap (w t) (x t)) := by
  cases i
  · exact (gap_triangle _ (w J.center) _).trans (add_le_add le_rfl
      ((gap_mono_left hw.pos _).trans ((T.map A).gap_le hw.bounded bx)))
  · rw [add_comm]
    exact (gap_triangle _ (w J.center) _).trans (add_le_add
      ((gap_anti_right hw.neg _).trans ((T.map A).gap_le bx hw.bounded)) le_rfl)

lemma Side.gap_mul_left (i : Side) (x w : S A) (y : S B) :
    i.gap (S.mul x y) (S.mul w y) = i.gap x w := by
  cases i <;> exact S.gap_mul_left ..

/-- Approximate on the good side (above on center, below on source,
for positive expressions). -/
lemma signed_of_approx (bx : HasBound x)
    (h : ∀ ε > 0, ∃ w, Signed J S g i w ∧
      i.gap (x J.center) (w J.center) + J.source (fun t => i.gap (w t) (x t)) ≤ ε) :
    Signed J S g i x := by
  refine signed_of_face fun P hg => P.face bx ?_
  intro B y hy
  let u t := S.mul (x t) (y t)
  have bu : HasBound u := bx.lmsMul hy.bounded
  have e : i.gap (u J.center) (P.T.map _ u) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, he⟩ := h ε hε
    rw [zero_add]
    refine (((hw.face P hg).check hy).error_le bu).trans ?_
    simpa only [u, Side.gap_mul_left] using he
  refine ⟨bu, ?_⟩
  intro j hj
  have : j = i := hj
  subst j
  cases i <;> exact gap_nonpos.mp e

lemma mark_of_approx [NatTransferWorks.{u,v}] (bx : HasBound x)
    (h : ∀ (i : Side), ∀ ε > 0, ∃ w, Mark J S g w ∧
      i.gap (x J.center) (w J.center) + J.source (fun t => i.gap (w t) (x t)) ≤ ε) :
    Mark J S g x := by
  have hs (i) : Signed J S g i x := by
    refine signed_of_approx bx ?_
    intro ε hε
    obtain ⟨w, hw, he⟩ := h i ε hε
    exact ⟨w, hw.signed _, he⟩
  exact mark_of_signed (hs _) (hs _)

end OAI.NumberTheory.Langlands.Rack
