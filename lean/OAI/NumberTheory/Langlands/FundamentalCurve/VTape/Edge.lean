module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Placement
public import OAI.NumberTheory.Langlands.SectionContext

/-! Single constraints placed in a tensor context. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h
open Ctx
variable {x : Ctx R.Bundle} (r d : t.Seat x) (F H : LProfile G)

lemma test_zero : t.test r 0 = ⊤ := by
  cases r with
  | blank => rfl
  | put hu _ => rw [test, h.kernel_zero hu, Emb.insertA_top]

lemma test_anti : Antitone (t.test r) := by
  intro P Q hp
  cases r with
  | blank => exact le_rfl
  | put hu e => exact e.insertA_mono (fun A => A) (h.kernel_anti hu hp)

lemma test_sup : t.test r (F ⊔ H) = t.test r F ⊓ t.test r H := by
  cases r with
  | blank => simp [test]
  | put hu _ => rw [test, test, test, t.kernel_sup h.ranks hu, Emb.insertA_inf]

lemma edge_zero : t.edge r d 0 = ⊤ := by
  cases r <;> cases d <;> try rfl
  rename_i hu _ _ hv _
  simp [edge, h.diagonal_zero hv hu]
  intro; rw [Emb.insertA_top]

lemma edge_anti : Antitone (t.edge r d) := by
  intro P Q hp
  cases r <;> cases d <;> try exact le_rfl
  rename_i hu e _ hv f
  simp only [edge]
  split
  · exact Emb.insertA_mono (fun A => A) _ (h.diagonal_anti hv hu hp)
  · exact le_rfl

lemma edge_sup : t.edge r d (F ⊔ H) = t.edge r d F ⊓ t.edge r d H := by
  cases r <;> cases d <;> try simp only [edge]
  all_goals try rw [inf_idem]
  rename_i hu e _ hv f
  split
  · rw [h.diagonal_sup hv hu, Emb.insertA_inf]
  · rw [inf_idem]

lemma edge_rev : t.edge r d F = t.edge d r F.rev := by
  cases r <;> cases d <;> try rfl
  rename_i hu e _ hv f
  simp only [edge]
  split
  next hf =>
    rw [dite_eq_left hf.symm]
    have he : (e.join f hf.symm) = (Iso.braid ..).symm.emb.trans (f.join e hf) :=
      Emb.ext (by rintro (i|i) <;> rfl)
    rw [he, Emb.insertA_trans, Emb.insertA_iso, IsoA.push_eq_pull,
      Iso.cohGen_symm, Iso.cohGen_braid, h.diagonal_rev hv hu]
    rfl
  next hf => rw [dite_eq_right (fun h' => hf h'.symm)]

lemma core_test (hx : x.Neutral) : t.s.Core x.space (t.test r F) := by
  cases r with
  | blank => exact h.act.core_top hx.space
  | put hu e => exact h.core_insert e hx (h.core_kernel hu F)

lemma act_test (hx : x.Neutral) (z : TimeGroup G) :
    t.s.act x.space z (t.test r F) = t.test r (F.right z) := by
  cases r with
  | blank => exact h.act.act_top hx.space z
  | put hu e => rw [test, h.act_insert e hx (h.core_kernel hu F), h.act_kernel hu, test]

lemma clear_edge (hx : x.Neutral) : x.space.Clear (t.edge r d F) := by
  cases r <;> cases d <;> try exact h.clear_top hx.space
  rename_i hu e _ hv f
  simp only [edge]
  split
  · exact h.clear_insert _ hx (h.clear_diagonal hv hu F)
  · exact h.clear_top hx.space

lemma sections_test (hx : x.Neutral) {u : ℝ} (hu : 0 ≤ u) :
    t.k.sections t.s u x.space (t.test r F) =
      t.edge (t.last hu x) (r.map (.inl ..)) F := by
  cases r with
  | blank => exact h.sect.sections_top hu hx.space
  | put hv f =>
    simp only [test, last, Seat.map, edge]
    rw [h.sections_insert f hx (h.core_kernel hv F) hu]
    split
    next hd =>
      have he : (f.trans (.inl ..)).join (.inr ..) hd = f.pair (.refl _) :=
        Emb.ext (by rintro (i|i) <;> rfl)
      rw [he, diagonal]
    next hd =>
      exfalso
      apply hd
      intro i j he
      cases he

lemma edge_masked (hd : d.pos ≠ r.pos)
    {F a b : LProfile G} (hr : F.Rect a b) (M N : LProfile G) :
    t.edge r d F ⊓ (t.test d M ⊓ t.test r N) ≤
      t.test d (M + a) ⊔ t.test r (N + b) := by
  cases r with
  | blank => simp [test]
  | put hu e =>
    cases d with
    | blank => simp [test]
    | put hv f =>
      have hd' : f.Disjoint e := by
        rintro ⟨⟩ ⟨⟩ he
        exact hd (congrArg some he)
      let g := f.join e hd'
      have he : (Emb.inr ..).trans g = e := Emb.ext (fun _ => rfl)
      have hf : (Emb.inl ..).trans g = f := Emb.ext (fun _ => rfl)
      rw [edge, dite_eq_left hd']
      have hh := g.insertA_mono (fun A => A) (h.diagonal_masked hv hu hr M N)
      rw [Sb.tensor_eq_inf, Sb.boxPlus, Emb.insertA_inf, Emb.insertA_inf, Emb.insertA_sup] at hh
      simp only [test]
      conv =>
        enter [1,2]
        rw [← hf, ← he]
      conv =>
        enter [2]
        rw [← hf, ← he]
      rw [Emb.insertA_trans, Emb.insertA_trans, Emb.insertA_trans, Emb.insertA_trans,
        Emb.insertA_inl, Emb.insertA_inl, Emb.insertA_inr, Emb.insertA_inr]
      exact hh

lemma edge_le (hd : d.pos ≠ r.pos) {F a b : LProfile G} (hr : F.Rect a b) :
    t.edge r d F ≤ t.test d a ⊔ t.test r b := by
  simpa [h.test_zero] using h.edge_masked r d hd hr 0 0

end Valid

lemma test_last (t : VTape R G) (F : LProfile G) (x : Ctx R.Bundle) {u : ℝ} (hu : 0 ≤ u) :
    t.test (t.last hu x) F = (tLeft x.space.gen).sub (t.kernel u F) :=
  Ctx.Emb.insertA_inr (fun A => A) _

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
