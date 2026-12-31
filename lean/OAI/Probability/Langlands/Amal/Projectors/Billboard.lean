module

public import OAI.Probability.Langlands.Amal.Bridge
public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Port.Joint
import OAI.NumberTheory.Langlands.Port.EndRank
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.Probability.Langlands.Amal.Projectors.Telescope
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Arbitrarily large grids of cells

Ports for rows and columns determine each cell, whenever they are
pairwise apart. In this generality we still have the finite tests of
a bridge (commutation and rank law).
-/

@[expose] public section
noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open Bridge Port Ctx
open scoped Ac

variable {A B : Ac.{0}} [Tensor A]
variable {R C W : A}

theorem insert_edge (x : Mor (R ⊗ₒ C) (R ⊗ₒ C)) {u : Ctx Bool} (e : edge.Emb u) :
    (e.port (obj R C)).insert x = place x e := by
  rw [Emb.port, insert_mk]
  rfl

variable [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ} (b : Bridge j prob)

open Classical in
@[no_expose] def cell (r : Port b.row W) (c : Port b.col W) : Mor W W :=
  if h : r.Apart c then h.choose.insert b.p else 0

variable {r : Port b.row W} {c : Port b.col W}

theorem cell_joint (q : Port (b.row ⊗ₒ b.col) W)
    (hr : (inl ..).trans q = r) (hc : (inr ..).trans q = c) :
    cell b r c = q.insert b.p := by
  have h : r.Apart c := ⟨q,hr,hc⟩
  rw [cell, dite_eq_left h]
  by_cases hw : 0 < len A W
  · have hq := joint_trans_inl h.choose q (h.choose_spec.1.trans hr.symm)
      (h.choose_spec.2.trans hc.symm)
    apply (inl W b.col).insert_injective
      (by rw [len_tObj,b.col_len,mul_one]; exact hw)
    rw [← insert_trans, ← insert_trans, hq]
  · apply sub_eq_zero.mp
    apply (len_faithful A).rk_eq_zero.mp
    exact le_antisymm (((len A).rk_le_src _).trans (not_lt.mp hw)) ((len A).rk_nonneg _)

theorem cell_idem (h : r.Apart c) : cell b r c ≫ₐ cell b r c = cell b r c := by
  obtain ⟨q,h₁,h₂⟩ := h
  rw [cell_joint b q h₁ h₂, ← insert_seq, b.idempotent]

theorem insert_cell (h : r.Apart c) {V : A} (p : Port W V) :
    p.insert (cell b r c) = cell b (r.trans p) (c.trans p) := by
  obtain ⟨q,h₁,h₂⟩ := h
  rw [cell_joint b q h₁ h₂, ← insert_trans, cell_joint b (q.trans p)]
  · rw [← trans_assoc, h₁]
  · rw [← trans_assoc, h₂]

structure Billboard (W : A) where
  seat : ∀ c : Bool, ℕ → Port (obj b.row b.col c) W
  apart : ∀ c i d j, (c,i) ≠ (d,j) → (seat c i).Apart (seat d j)
  len_one : len A W = 1

namespace Billboard

variable {b} (P : Billboard b W)

def lamp (t : ℕ × ℕ) := cell b (P.seat false t.1) (P.seat true t.2)

theorem idem (t) : P.lamp t ≫ₐ P.lamp t = P.lamp t :=
  cell_idem _ (P.apart _ _ _ _ (by simp))

/-- Any finite set of cells comes from a common context, after
further amplification of W. -/
private theorem realize (s : Finset (ℕ × ℕ)) :
    ∃ (u : Ctx Bool) (x : u.pos → ℕ) (V : A)
      (q : Port (u.eval (obj b.row b.col)) V) (d : Port W V),
      len A V = 1 ∧ len A (u.eval (obj b.row b.col)) = 1 ∧
      Function.Injective (fun k => (u.lab k, x k)) ∧
      ∀ t ∈ s, ∃ e : edge.Emb u,
        coords x e = t ∧ d.insert (P.lamp t) = q.insert (place b.p e) := by
  obtain ⟨u,x,V,q,d,hv,hu,hx,-,h⟩ := telescope P.seat P.len_one
    (fun | false => b.row_len | true => b.col_len) P.apart
    (s.image (fun t => (false,t.1)) ∪ s.image (fun t => (true,t.2)))
  refine ⟨u,x,V,q,d,hv,hu,hx, fun t ht => ?_⟩
  obtain ⟨f,hf,fq⟩ := h false t.1
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  obtain ⟨g,hg,gq⟩ := h true t.2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
  have hd : f.Disjoint g := by
    intro i j he
    exact Bool.false_ne_true ((f.lab i).symm.trans ((congrArg u.lab he).trans (g.lab j)))
  let e : edge.Emb u := f.join g hd
  refine ⟨e, Prod.ext hf hg, ?_⟩
  rw [lamp, insert_cell _ (P.apart _ _ _ _ (by simp)), ← insert_edge, ← insert_trans]
  apply cell_joint
  · rw [← fq, show f = (Emb.inl ..).trans e from rfl, Emb.port_trans, Emb.port_inl,
      trans_assoc]
  · rw [← gq, show g = (Emb.inr ..).trans e from rfl, Emb.port_trans, Emb.port_inr,
      trans_assoc]

theorem comm (t t') : P.lamp t ≫ₐ P.lamp t' = P.lamp t' ≫ₐ P.lamp t := by
  obtain ⟨u,x,V,q,d,hv,-,-,h⟩ := P.realize {t,t'}
  obtain ⟨e,-,he⟩ := h t (by simp)
  obtain ⟨f,-,hf⟩ := h t' (by simp)
  apply d.insert_injective (by rw [hv]; exact zero_lt_one)
  rw [insert_seq, insert_seq, he,hf, ← insert_seq, ← insert_seq, b.commute]

theorem law (l : List (ℕ × ℕ)) :
    (len A).rk (l.map P.lamp).prod = prob l := by
  obtain ⟨u,x,V,q,d,hv,hu,hx,h⟩ := P.realize l.toFinset
  obtain ⟨es,he,hq⟩ : ∃ es : List (edge.Emb u),
      es.map (coords x) = l ∧
      d.insert (l.map P.lamp).prod = q.insert (es.map (place b.p)).prod := by
    induction l with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons t l ih =>
      rw [List.toFinset_cons] at h
      obtain ⟨es,he,hq⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
      obtain ⟨e,hc,he'⟩ := h t (by simp)
      exact ⟨e :: es, by rw [List.map_cons,hc,he], by
        simp only [List.map_cons, List.prod_cons, map_mul, he',hq]⟩
  rw [← d.rk_insert_eq (by rw [hv,P.len_one]), hq,
    q.rk_insert_eq (by rw [hu,hv]), b.law x hx, he]

end Billboard
end OAI.Probability.Langlands.Amal.Projectors
