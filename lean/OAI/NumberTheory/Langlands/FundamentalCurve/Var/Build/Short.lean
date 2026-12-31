module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Tile
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Width

/-!
# Single-leaf shortening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {D : Deck t} {ι : Type}

variable [DecidableEq ι] {p : ι → Tile D y} {s : Finset ι} {i : ι}
  {P : ι → ι → LProfile G}

lemma cyl_screen (v : t.Valid) (hi : i ∉ s)
    (sym : SymEdges (insert i s) P) (hx : x.Neutral)
    (f : Emb (x.pair (D.cell (p i).w)) y) (h : (inr ..).trans f = (p i).e)
    {q : ι → t.Seat x}
    (hq : ∀ j ∈ s, (q j).map ((inl ..).trans f) = seats p j) :
    cyl[f] (D.screen (p i).w x (t.query s q P (P i))) =
      t.sec (insert i s) (seats p) P := by
  rw [Deck.screen, ← v.sec_snoc hx hi (p i).pos.le sym,
    ← insertA_trans, insert_sec]
  apply sec_congr _ (fun _ _ _ _ ↦ rfl)
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [snoc_same]
    change Seat.put _ ((D.leg _).trans ((inr ..).trans f)) = _
    rw [h]
    rfl
  · rw [snoc_mem hi hj, ← Seat.map_trans]
    exact hq j hj

omit [DecidableEq ι] [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] in
private lemma splitSeats (sp : Separate p) (hi : i ∉ s)
    (f : Iso (x.pair (D.cell (p i).w)) y) (h : (inr ..).trans f.emb = (p i).e)
    {w : ι → ℝ} (he : ∀ j ∈ s, w j = (p j).w) :
    ∃ q, Scatter s q w ∧
      ∀ j ∈ s, (Seat.map ((inl ..).trans f.emb) (q j)) = seats p j := by
  classical
  let l := (inl ..).trans f.emb
  have sub (j) (hj : j ∈ s) : (p j).e.Sub l := by
    intro k
    obtain ⟨a|a,ha⟩ := f.equiv.surjective ((p j).e k)
    · exact ⟨a,ha⟩
    · have eq : (p i).e a = (p j).e k := by rw [← h]; exact ha
      exact (sp (ne_of_mem_of_not_mem hj hi) k a eq.symm).elim
  let q := fun j ↦ if hj : j ∈ s then
      (Seat.put (t := t) (p j).pos.le ((D.leg _).trans ((p j).e.factor l (sub j hj))))
    else .blank
  have oq (j) (hj : j ∈ s) : (q j).map l = seats p j := by
    rw [show q j = _ from dite_eq_left hj, Seat.map_put, trans_assoc, factor_trans]
    rfl
  refine ⟨q, ⟨?_,?_,?_⟩, oq⟩
  · intro j hj; rw [he j hj]; exact (p j).pos
  · intro j hj; rw [he j hj]; exact ⟨_,_,dite_eq_left hj⟩
  · intro j hj k hk eq
    apply (sp.scatter s).inj hj hk
    dsimp only at eq ⊢
    rw [← oq j hj, ← oq k hk, Seat.pos_map, Seat.pos_map, eq]

variable {b : Band}

private lemma single (v : t.Valid) (sp : Separate p) (hi : i ∉ s)
    (sym : SymEdges (insert i s) P) (hy : y.Neutral)
    {w : ι → ℝ} (he : ∀ j ∈ s, w j = (p j).w)
    (cut : D.Cuts (p i).w b (w i)) :
    rk (t.sec (insert i s) (seats p) P ⊓ (p i).kern b) ≤
      extra p (insert i s) * t.rank (insert i s) w P := by
  rcases cut with bot|⟨hw,cut⟩
  · rw [Tile.kern, bot, insertA_bot, inf_bot_eq, Sb.rk_bot]
    exact mul_nonneg (extra_nonneg ..) v.rank_nonneg
  obtain ⟨x,f,h⟩ := splitLast (p i).e
  obtain ⟨q,g,hq⟩ := splitSeats sp hi f h he
  have hx := hy.restrict ((inl ..).trans f.emb)
  rw [← cyl_screen v hi sym hx f.emb h hq,
    Tile.kern, ← h, insertA_trans, ← insertA_inf, rk_insert_iso]
  refine (cut _ _ hx (v.core_query hx)).trans (le_of_eq ?_)
  rw [g.rk_sections v hi sym hw hx, mul_div_cancel_left₀ _ v.mult_pos.ne',
    extra, ← mass_iso f, mass_pair, D.space (p i).pos, Finset.prod_insert hi,
    mul_comm (mass x), mul_div_mul_left _ _ (p i).pos.ne', Finset.prod_congr rfl he]

omit [DecidableEq ι] in
lemma single_vol (v : t.Valid) (sp : Separate p) (hy : y.Neutral)
    (hi : i ∈ s) (sym : SymEdges s P)
    {r : ℝ} (cut : D.Cuts (p i).w b r)
    {k : ι → ℝ} (hk : r ≤ k i + cost s P i)
    (hk' : ∀ j ∈ s, j ≠ i → (p j).w ≤ k j + cost s P j) :
    rk (t.sec s (seats p) P ⊓ (p i).kern b) ≤ extra p s * t.vol s k P := by
  classical
  let w := fun j ↦ if j = i then r else (p j).w
  have l : t.rank s w P ≤ t.vol s k P := by
    refine v.rank_mono sym fun j hj ↦ ?_
    by_cases h : j = i
    · subst j; simpa [w] using hk
    · simpa [w,h] using hk' j hj h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (extra_nonneg ..))
  rw [← Finset.insert_erase hi] at sym ⊢
  exact single v sp (Finset.notMem_erase _ _) sym hy
    (fun _ hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1) (by simpa [w] using cut)

omit [DecidableEq ι] in
lemma single_disjoint (v : t.Valid) (sp : Separate p) (hy : y.Neutral)
    (hi : i ∈ s) (sym : SymEdges s P)
    {r : ℝ} (cut : D.Cuts (p i).w b r) (l : r ≤ cost s P i) :
    Disjoint ((p i).kern b) (t.sec s (seats p) P) := by
  classical
  let k := fun j ↦ if j = i then 0 else (p j).w
  have ki : k i = 0 := ite_eq_left rfl
  have e := single_vol v sp hy hi sym cut (k := k)
    (by simpa [ki] using l) (fun j _ hj ↦ by
      rw [show k j = _ from ite_eq_right hj]
      exact le_add_of_nonneg_right cost_nonneg)
  rw [v.vol_eq_zero sym hi ki.le, mul_zero] at e
  rw [disjoint_iff, inf_comm, eq_comm]
  exact eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; exact e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
