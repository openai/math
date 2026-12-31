module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Exit
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeMatrix

/-! A single layer estimate for raw tape volumes. Increase profile
F along edge from i to probe, keeping all actual widths fixed. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}

abbrev starColumn (i : ι) (A : ι → LProfile G) (F : LProfile G) :=
  Function.update A i F.rev

def price (t : VTape R G) (w : ι → ℝ) (u : ℝ)
    (P : ι → ι → LProfile G) (i : ι) (A : ι → LProfile G) (F : LProfile G) :=
  t.rank univ (Sum.elim w (fun _ => u)) (probe P (starColumn i A F))

/-- B can relay increments (at j) of prior during a layer:
either no increments or via a rectangle. -/
def Routes (F F' A B : LProfile G) : Prop :=
  B = 0 ∨ ∃ H, A.Rect B H ∧ F' ≤ F + H

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h
variable {x : Ctx R.Bundle} {s : ι → t.Seat x}

private lemma price_eq (hs : t.Whole (univ.erase i) s w)
    (hp : SymEdges univ P) (hu : 0 ≤ u) :
    t.price w u P i A F =
      (x.pair (t.leaf u)).space.degree.capacity
        (t.lens (t.query (univ.erase i) s P A) (t.tests (univ.erase i) s (P i)) u F) (w i) /
        (t.k.mult * t.k.mult ^ (univ.erase i).card) := by
  let S := (univ.erase i).image (Sum.inl : ι → ι ⊕ Unit)
  let j : ι ⊕ Unit := .inr ()
  let f : ι ⊕ Unit → ι := Sum.elim id (fun _ => i)
  let v := Sum.elim w (fun _ : Unit => u)
  let Q := probe P (starColumn i A F)
  have hi : Sum.inl i ∉ insert j S := by simp [S,j]
  have hj : j ∉ S := by simp [S,j]
  have he : univ = insert (.inl i) (insert j S) := by
    ext (k|⟨⟩)
    · by_cases hki : k = i <;> simp [S,j,hki]
    · simp [j]
  have hf : Set.BijOn f S (univ.erase i : Finset ι) := by
    refine ⟨fun k hk => ?_,fun k hk l hl => ?_,fun k hk => ?_⟩
    · obtain ⟨_,h,rfl⟩ := mem_image.mp hk; exact h
    · obtain ⟨_,_,rfl⟩ := mem_image.mp hk
      obtain ⟨_,_,rfl⟩ := mem_image.mp hl
      exact congrArg Sum.inl
    · exact ⟨_,mem_image_of_mem _ hk,rfl⟩
  have hs' : t.Whole S (fun k => s (f k)) v := by
    refine hs.reindex hf (fun _ _ => rfl) fun k hk => ?_
    obtain ⟨_,_,rfl⟩ := mem_image.mp hk
    rfl
  have hq : SymEdges (insert (.inl i) (insert j S)) Q := he ▸ hp.probe _
  change t.rank univ v Q = _
  rw [he, h.rank_double hi hj hs' hu hq, card_insert_of_notMem hj, card_reindex hf,
    pow_succ']
  have h₁ : Q (.inl i) j = F := by simp [Q,j,probe,starColumn]
  rw [h₁, query,
    sec_reindex (p := s) (P := P) hf (fun _ _ => rfl),
    tests_reindex (p := s) (A := A) hf (fun _ _ => rfl),
    tests_reindex (p := s) (A := P i) hf (fun _ _ => rfl)]
  · rfl
  · intro k hk
    obtain ⟨_,_,rfl⟩ := mem_image.mp hk
    rfl
  · intro k hk
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hk
    exact Function.update_of_ne (mem_erase.mp hk').1 _ _
  · intro k hk l hl
    obtain ⟨_,_,rfl⟩ := mem_image.mp hk
    obtain ⟨_,_,rfl⟩ := mem_image.mp hl
    rfl

private lemma routed_test {A B : LProfile G} (hx : x.Neutral) (hu : 0 ≤ u) (r : t.Seat x)
    (hr : Routes F F' A B) (Z : LProfile G) :
    t.lens (t.test r A) (t.test r Z) u F ≤
      (t.test r (Z + B)).boxPlus (t.kernel u F') := by
  rw [lens,Sb.tensor_eq_inf,Sb.boxPlus]
  rcases hr with rfl | ⟨H,hR,hF⟩
  · rw [add_zero]
    exact inf_le_right.trans (inf_le_left.trans le_sup_left)
  have hd : (r.map (.inl ..)).pos ≠ (t.last hu x).pos := by
    cases r <;> intro e <;> cases e
  have e := h.edge_masked _ _ hd hR Z F
  rw [← h.sections_test _ _ hx hu, ← insert_test, test_last, ← insert_test, test_last,
    Emb.insertA_inl, Emb.insertA_inl] at e
  exact e.trans (sup_le_sup le_rfl ((tLeft _).sub_mono (h.kernel_anti hu hF)))

omit [Fintype ι] in
private lemma routed (hx : x.Neutral) (hu : 0 ≤ u)
    (hr : ∀ j ∈ S, Routes F F' (A j) (B j)) (Z : ι → LProfile G) :
    t.lens (t.query S s P A) (t.tests S s Z) u F ≤
      (t.query S s P (Z+B)).boxPlus (t.kernel u F') := by
  conv_rhs => rw [query,Sb.inf_boxPlus,tests,Sb.finset_inf_boxPlus]
  refine le_inf ?_ (Finset.le_inf_iff.mpr ?_)
  · have e := h.sect.sections_mono hu (h.core_query hx) (h.core_sec hx)
      (query_le_sec (S := S) (p := s) (P := P) (A := A))
    rw [h.sect.sections_clear hu hx.space (h.clear_sec hx)] at e
    exact inf_le_left.trans (e.trans le_sup_left)
  · intro j hj
    apply le_trans _ (h.routed_test hx hu _ (hr j hj) (Z j))
    rw [lens,lens]
    refine inf_le_inf (h.sect.sections_mono hu (h.core_query hx) (h.core_test _ _ hx)
      (query_le_tests.trans (Finset.inf_le hj))) ?_
    rw [Sb.tensor_eq_inf,Sb.tensor_eq_inf]
    exact inf_le_inf ((tRight _).sub_mono (Finset.inf_le hj)) le_rfl

theorem raw_layer (hp : SymEdges univ P) (hu : 0 ≤ u)
    (hf : F ≤ F') (hr : ∀ j ≠ i, Routes F F' (A j) (B j))
    (hq : SymEdges univ Q)
    (hq₀ : ∀ j ≠ i, ∀ l ≠ i, Q j l = P j l)
    (hq₁ : ∀ j ≠ i, Q i j = P i j + B j)
    (hw : w = k + cost univ P) (hw₀ : ∀ j, 0 ≤ w j) (hd : 0 ≤ δ)
    (hb : Exit (t.k.T u) (t.kernel u F) (t.kernel u F') δ t.k.mult b) :
    t.price w u P i A F - t.price w u P i A F' ≤
      ∑ r, b.w r * t.rank univ (Function.update w i (w i + b.val r)) Q +
        δ * b.mass * ∏ j ∈ univ.erase i, max (k j) 0 := by
  let S := univ.erase i
  have hi : i ∉ S := notMem_erase _ _
  have he : insert i S = univ := insert_erase (mem_univ i)
  obtain ⟨y,d,hs⟩ := t.exists_whole (S := S) (fun j _ => hw₀ j)
  let U := t.query S d P (P i + B)
  let X := fun F => t.lens (t.query S d P A) (t.tests S d (P i)) u F
  have e : X F ⊓ (tLeft _).sub (t.kernel u F') = X F' := by
    unfold X
    rw [lens,lens,Sb.tensor_eq_inf,Sb.tensor_eq_inf,inf_assoc,inf_assoc,
      inf_eq_right.mpr ((tLeft _).sub_mono (h.kernel_anti hu hf))]
  have h₀ : X F ≤ (tLeft _).sub (t.kernel u F) := by
    unfold X; rw [lens,Sb.tensor_eq_inf]; exact inf_le_right.trans inf_le_right
  have ez := hb.estimate (A := y.space) (w i) h₀ (U := U)
    (h.routed (h.neutral_whole hs) hu (fun j hj => hr j (mem_erase.mp hj).1) (P i))
  rw [e] at ez
  have hm := pow_nonneg h.mult_pos.le S.card
  rw [h.price_eq hs hp hu, h.price_eq hs hp hu, ← sub_div, ← div_div]
  refine (div_le_div_of_nonneg_right ez hm).trans ?_
  rw [add_div,sum_div,mul_div_assoc (δ * b.mass)]
  refine add_le_add (sum_congr rfl ?_).le
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd (sum_nonneg (fun r _ => hb.nonneg r))))
  · intro r _
    rw [mul_div_assoc, ← he, h.rank_insert hi (hs.congr ?_) (he.symm ▸ hq),
      Function.update_self, query_congr (Q := P) (B := P i + B)
        (fun _ _ => rfl)
        (fun j hj l hl => hq₀ j (mem_erase.mp hj).1 l (mem_erase.mp hl).1)
        (fun j hj => hq₁ j (mem_erase.mp hj).1)]
    exact fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  · have hU : U ≤ t.query S d P (P i) := inf_le_inf le_rfl
      (h.tests_antitone (fun j _ x => le_add_of_nonneg_right ((B j).nonneg x)))
    refine (div_le_div_of_nonneg_right (rk_mono hU) hm).trans ?_
    rw [h.rk_opposite (k := k) hi (he.symm ▸ hp) (by rwa [he,← hw])]
    exact h.vol_le_prod (hp.mono (subset_univ _))

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
