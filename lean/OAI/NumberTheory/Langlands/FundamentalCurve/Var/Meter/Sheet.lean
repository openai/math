module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Compression

/-!
# Meter sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

open Matrix
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable {A B : Shape}
variable (L : Meter M P)

section
variable (c d : Loom P A)

lemma queries_apply (i j) : L.queries c i j = L.query (c.lab j) i () := rfl

lemma diag_apply [DecidableEq c.pos] (i j) :
    L.diag c i j = if i = j then (1 + L.charge (c.lab i).stamp) • 1 else 0 := by
  simp [diag, Matrix.one_apply, diagonal_apply, add_smul, ite_add_ite]

lemma queries_one :
    L.queries (.one : Loom P A) = 0 :=
  Matrix.ext fun _ (j : Empty) => j.elim

lemma diag_one :
    L.diag (.one : Loom P A) = M.eye Empty :=
  Matrix.ext fun (i : Empty) => i.elim

lemma bonuses_one :
    L.bonuses (.one : Loom P A) = 1 := rfl

lemma queries_leaf (x : Plug P A) :
    L.queries (.leaf x) = L.query x := rfl

lemma diag_leaf (x : Plug P A) :
    L.diag (.leaf x) = (1 + L.charge x.stamp) • M.eye Unit := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [L.diag_apply, ite_eq_left rfl, Matrix.smul_apply, M.eye_apply, ite_eq_left rfl]

lemma bonuses_leaf (x : Plug P A) :
    L.bonuses (.leaf x) = L.bonus x.stamp :=
  show (∏ _ : Unit, L.bonus x.stamp) = _ by simp

lemma queries_pair :
    L.queries (c.pair d) = fromCols (L.queries c) (L.queries d) :=
  Matrix.ext fun _ j => by cases j <;> rfl

lemma diag_pair :
    L.diag (c.pair d) = M.attach (L.diag c) 0 (L.diag d) := by
  classical
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;> simp [diag_apply, ModeAlg.attach]
  · exact if_congr (Sum.inl.injEq ..).to_iff rfl rfl
  · exact if_congr (Sum.inr.injEq ..).to_iff rfl rfl

lemma bonuses_pair :
    L.bonuses (c.pair d) = L.bonuses c * L.bonuses d :=
  Fintype.prod_sum_type fun i => L.bonus ((c.pair d).lab i).stamp

lemma query_plug (f : A.pos ↪ B.pos) (x : Plug P A) :
    L.query (x.plug f) = M.entry f * L.query x := by
  rw [query, query, ← Matrix.mul_assoc, M.entry_mul_entry]
  rfl

lemma queries_shiftL (f : A.pos ↪ B.pos) :
    L.queries (shiftL f c) = M.entry f * L.queries c := by
  refine Matrix.ext fun i j => ?_
  change L.query ((c.lab j).plug f) i () = _
  rw [L.query_plug]
  rfl

lemma diag_shiftL (f : A.pos ↪ B.pos) :
    L.diag (shiftL f c) = L.diag c := rfl

lemma bonuses_shiftL (f : A.pos ↪ B.pos) :
    L.bonuses (shiftL f c) = L.bonuses c := rfl

variable {c d}

lemma queries_emb (e : c.Emb d) :
    (L.queries d).submatrix id e = L.queries c := by
  refine Matrix.ext fun i j => ?_
  rw [submatrix_apply, queries_apply, queries_apply, e.lab]
  rfl

lemma diag_emb (e : c.Emb d) :
    (L.diag d).submatrix e e = L.diag c := by
  classical
  refine Matrix.ext fun i j => ?_
  simp [diag_apply, e.lab, e.injective.eq_iff]

lemma bonuses_iso (e : c.Iso d) :
    L.bonuses d = L.bonuses c := by
  unfold bonuses
  rw [← e.equiv.prod_comp]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun x => L.bonus x.stamp) (e.lab i)

end

lemma sheet_eq (m : Machine P) :
    L.sheet m = M.attach (M.eye _) (L.queries m.pins) (L.diag m.pins) := rfl

lemma hermitian_diag (c : Loom P A) : (L.diag c).IsHermitian := by
  classical
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [diag_apply, h, Ne.symm]

lemma hermitian_sheet (m : Machine P) : (L.sheet m).IsHermitian :=
  (M.hermitian_attach ..).mpr ⟨M.hermitian_eye, L.hermitian_diag _⟩

section
variable {m n : Machine P}

lemma queries_hop (e : m.Emb n) :
    (L.queries n.pins).submatrix id e.p = M.entry e.a * L.queries m.pins :=
  (L.queries_emb e.p).trans (L.queries_shiftL ..)

lemma diag_hop (e : m.Emb n) :
    (L.diag n.pins).submatrix e.p e.p = L.diag m.pins :=
  L.diag_emb e.p

lemma bonuses_hop (e : m.Iso n) : L.bonuses n.pins = L.bonuses m.pins :=
  L.bonuses_iso e.p

lemma sheet_hop (e : m.Emb n) :
    (L.sheet n).submatrix (Sum.map e.a e.p) (Sum.map e.a e.p) = L.sheet m := by
  have q : (L.queries n.pins).submatrix e.a e.p = L.queries m.pins := by
    change ((L.queries n.pins).submatrix id e.p).submatrix e.a id = _
    rw [L.queries_hop, ← M.entryH_mul, ← Matrix.mul_assoc,
      M.entry_isometry e.a.injective, M.eye_mul]
  rw [sheet_eq, sheet_eq, M.attach_submatrix, M.eye_submatrix e.a.injective,
    q, L.diag_hop]

lemma flags_hop (e : m.Emb n) : L.flags n ∘ Sum.map e.a e.p = L.flags m := by
  funext i; cases i with
  | inl _ => rfl
  | inr j => exact congrArg (fun x => L.spread x.stamp) (e.p.lab j)

end

section
variable (m n : Machine P)

lemma queries_take (c : Loom P m.A) :
    L.queries (m.take c).pins = fromCols (L.queries m.pins) (L.queries c) :=
  L.queries_pair ..

lemma diag_take (c : Loom P m.A) :
    L.diag (m.take c).pins = M.attach (L.diag m.pins) 0 (L.diag c) :=
  L.diag_pair ..

lemma bonuses_take (c : Loom P m.A) :
    L.bonuses (m.take c).pins = L.bonuses m.pins * L.bonuses c :=
  L.bonuses_pair ..

lemma queries_pair_machine :
    L.queries (m.pair n).pins = M.box (L.queries m.pins) (L.queries n.pins) := by
  classical
  change L.queries (.pair (shiftL (fstA ..) _) (shiftL (sndA ..) _)) = _
  have ea : M.entry (fstA m.A n.A) = fromRows 1 0 := M.entry_inl
  have eb : M.entry (sndA m.A n.A) = fromRows 0 1 := M.entry_inr
  rw [queries_pair, queries_shiftL, queries_shiftL, ea, eb, fromRows_mul, fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul]
  exact Matrix.ext fun i j => by cases i <;> cases j <;> rfl

lemma diag_pair_machine :
    L.diag (m.pair n).pins = M.attach (L.diag m.pins) 0 (L.diag n.pins) :=
  L.diag_pair (shiftL (fstA ..) _) (shiftL (sndA ..) _)

lemma bonuses_pair_machine :
    L.bonuses (m.pair n).pins = L.bonuses m.pins * L.bonuses n.pins :=
  L.bonuses_pair (shiftL (fstA ..) _) (shiftL (sndA ..) _)

end

variable [Abel N] [Tensor N] [Measured N]
variable {L} {S : Scene P}

lemma Sound.bonuses_pos (h : L.Sound S) (c : Loom P A) :
    0 < L.bonuses c :=
  Finset.prod_pos fun _ _ => h.bonus _

lemma Sound.diag_spread (h : L.Sound S) {c : Loom P A}
    (hc : ∀ i, L.spread (c.lab i).stamp = true) : L.diag c = M.eye _ := by
  classical
  refine Matrix.ext fun i j => ?_
  simp [diag_apply, (h.isSpread (hc i)).1, M.eye_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
