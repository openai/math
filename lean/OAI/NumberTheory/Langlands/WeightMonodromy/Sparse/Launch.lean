module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Sheet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Equal

/-!
# Equal-cell high side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Incidence

variable {G : Type*}

/-- High side with labels `S`, log-radius interval (y,y+len], split into n cells.
Typically `len` is the coarse residue degree times log p. -/
def launch (S : Finset G) (len y : ℝ) (n : ℕ) : Meshed G (Fin n) :=
  Side.splitN ⟨⟨-y - len, -y⟩, S⟩ n

variable (S : Finset G) (len y : ℝ) (n : ℕ)

@[simp]
theorem span_launch : (launch S len y n).I.span = len := by
  simp [launch, Side.splitN, Seg.span]

@[simp]
theorem span_cell_launch (i : Fin n) :
    ((launch S len y n).cell i).span = len / n := by
  change ((launch S len y n).I.splitN n i).span = _
  rw [Seg.span_splitN, span_launch]

theorem fine_launch {η : ℝ} (h : len / n ≤ η) : (launch S len y n).Fine η := by
  intro i
  simpa only [span_cell_launch]

theorem good_launch (hs : S.Nonempty) (hl : 0 < len) (hn : 0 < n) :
    (launch S len y n).Good := by
  exact Side.good_splitN _ ⟨sub_lt_self _ hl, hs⟩ hn

theorem sheet_launch {P : PhaseData G} {f k : ℕ}
    (hs : P.Regular S f k) (hL : 0 < P.L)
    (he : len = f * P.L) (hf : len / n ≤ 1 / 10) (hn : 0 < n) :
    (launch S len y n).Sheet P f k where
  good := good_launch _ _ _ _ hs.nonempty (he ▸ mul_pos (Nat.cast_pos.mpr hs.f_pos) hL) hn
  fine := fine_launch _ _ _ _ hf
  span_eq := (span_launch ..).trans he
  regular := hs

variable {G' : Type*}

theorem shift_cell_launch (S' : Finset G') (y' : ℝ) (i : Fin n) :
    ((launch S len y n).cell i).shift (y - y') = (launch S' len y' n).cell i := by
  have h : (launch S len y n).I.shift (y - y') = (launch S' len y' n).I := by
    ext <;> simp [launch, Side.splitN, Seg.shift] <;> abel
  change ((launch S len y n).I.splitN n i).shift _ = _
  rw [Seg.shift_splitN, h]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
