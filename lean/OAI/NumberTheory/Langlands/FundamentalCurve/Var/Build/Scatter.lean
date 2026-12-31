module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Query
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Rank formulas with passive factors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

abbrev mass (x : Ctx R.Bundle) := len R.G x.space.gen

lemma mass_nonneg (x : Ctx R.Bundle) : 0 ≤ mass x := (len R.G).nonneg _

lemma mass_pair (x y : Ctx R.Bundle) : mass (x.pair y) = mass x * mass y :=
  len_tObj ..

lemma mass_iso (e : x.Iso y) : mass x = mass y :=
  (len R.G).iso (e.cohGen (fun A ↦ A))

lemma mass_one : mass (R := R) .one = 1 := len_tUnit _

/-- Split an embedding to be last leg. -/
lemma splitLast (e : y.Emb x) :
    ∃ u, ∃ f : Iso (u.pair y) x, (inr u y).trans f.emb = e :=
  ⟨_, (Iso.braid ..).trans e.split.iso, Emb.ext e.split.spec⟩

open VTape

/-- Peel the last kernel from the rank bound. -/
lemma peel (e : y.Emb x) (K : y.space.Cut) (hy : 0 < mass y)
    {X Y Z : x.space.Cut} (h : X ≤ Y)
    (o : Lives (Set.range e)ᶜ Y) (p : Lives (Set.range e)ᶜ Z) :
    rk (X ⊓ (Z ⊔ cyl[e] K)) ≤
      rk (X ⊓ cyl[e] K) + rk (Y ⊓ Z) / mass y * (mass y - rk K) := by
  let L := cyl[e] K
  have g : gap (X ⊓ (Z ⊔ L)) L ≤ gap ((Y ⊔ L) ⊓ (Z ⊔ L)) L :=
    gap_mono_left (inf_le_inf_right _ (h.trans le_sup_left)) _
  rw [gap, inf_assoc, inf_of_le_right (le_sup_right : L ≤ Z ⊔ L), sub_le_iff_le_add'] at g
  refine g.trans (add_le_add le_rfl ?_)
  unfold L
  obtain ⟨u, f, rfl⟩ := splitLast e
  have cov : (Set.range ((inr u y).trans f.emb))ᶜ ⊆ Set.range ((inl u y).trans f.emb) := by
    intro i hi
    obtain ⟨j|j,rfl⟩ := f.equiv.surjective i
    · exact ⟨j,rfl⟩
    · exact (hi ⟨j,rfl⟩).elim
  obtain ⟨Y,rfl⟩ := o _ cov
  obtain ⟨Z,rfl⟩ := p _ cov
  simp only [insertA_trans, gap, ← insertA_sup, ← insertA_inf, rk_insert_iso]
  simp only [insertA_inl, insertA_inr]
  change gap (Sb.boxPlus Y K ⊓ Sb.boxPlus Z K) ((tLeft _).sub K) ≤ _
  rw [← Sb.inf_boxPlus, Sb.gap_boxPlus_tLeft_sub, Sb.rk_tRight_sub,
    mul_div_cancel_right₀ _ hy.ne']

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}
variable {ι : Type}

/-- Partial placement. All widths positive. -/
structure Scatter (S : Finset ι) (p : ι → t.Seat x) (w : ι → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < w i
  put : ∀ i ∈ S, ∃ h : 0 ≤ w i, ∃ e, p i = .put h e
  inj : Set.InjOn (fun i ↦ (p i).pos) S

namespace Scatter

variable {S : Finset ι} {p : ι → t.Seat x} {w : ι → ℝ}

lemma mono (h : Scatter S p w) {S'} (l : S' ⊆ S) : Scatter S' p w where
  pos i hi := h.pos i (l hi)
  put i hi := h.put i (l hi)
  inj := h.inj.mono l

lemma prod_pos (h : Scatter S p w) : 0 < ∏ i ∈ S, w i :=
  Finset.prod_pos h.pos

lemma snoc (h : Scatter S p w) [DecidableEq ι] {i} (hi : i ∉ S) (u : 0 < w i) :
    Scatter (insert i S) (t.snoc p i u.le) w where
  pos := by rw [Finset.forall_mem_insert]; exact ⟨u,h.pos⟩
  put j hj := by
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨_,_, snoc_same ..⟩
    · obtain ⟨_,_,eq⟩ := h.put j hj
      rw [snoc_mem hi hj, eq]
      exact ⟨_,_,rfl⟩
  inj := by
    have ne (j : ι) (hj : j ∈ S) :
        (t.snoc p i u.le i).pos ≠ (t.snoc p i u.le j).pos := by
      rw [snoc_same, snoc_mem hi hj, Seat.pos_map, pos_last]
      cases (p j).pos <;> rintro ⟨⟩
    intro j hx k hk he
    dsimp only at he
    rcases Finset.mem_insert.mp hx with rfl|hj <;> rcases Finset.mem_insert.mp hk with rfl|hk
    · rfl
    · exact (ne _ hk he).elim
    · exact (ne _ hj he.symm).elim
    · rw [snoc_mem hi hj, snoc_mem hi hk, Seat.pos_map, Seat.pos_map] at he
      exact h.inj hj hk (Option.map_injective (inl ..).injective he)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Compatible R]

lemma mass_leaf (v : t.Valid) {a : ℝ} (ha : 0 ≤ a) :
    mass (t.leaf a) = t.k.mult * a := v.ranks.source.rank ha

private lemma factor (h : Scatter S p w) (v : t.Valid) :
    ∃ y, ∃ e : Emb y x, ∃ q : ι → t.Seat y, t.Whole S q w ∧
      (∀ i ∈ S, (q i).map e = p i) ∧
      mass y = t.k.mult ^ S.card * ∏ i ∈ S, w i := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨_, Emb.one _, fun _ ↦ .blank, Whole.empty _, ?_, ?_⟩ <;> simp [mass_one]
  | @insert i S hi ih =>
    obtain ⟨y,e,q,g,qp,m⟩ := ih (h.mono (Finset.subset_insert ..))
    obtain ⟨w0,f,pf⟩ := h.put i (Finset.mem_insert_self ..)
    have d : e.Disjoint f := by
      rintro k ⟨⟩ hk
      obtain ⟨j,hj,qk⟩ := g.onto k
      apply ne_of_mem_of_not_mem hj hi
      apply h.inj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self ..)
      dsimp only
      rw [← qp j hj, Seat.pos_map, qk, pf, Option.map_some, hk]
      rfl
    refine ⟨_, e.join f d, _, g.snoc hi w0, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [snoc_same, pf]
        rfl
      · rw [snoc_mem hi hj, ← Seat.map_trans]
        exact qp j hj
    · rw [mass_pair, m, mass_leaf v w0, Finset.card_insert_of_notMem hi,
        pow_succ, Finset.prod_insert hi]
      ring

lemma rk_sec (h : Scatter S p w) (v : t.Valid) (P : ι → ι → LProfile G) :
    rk (t.sec S p P) = (mass x / ∏ i ∈ S, w i) * t.rank S w P := by
  obtain ⟨y,e,q,g,qp,m⟩ := h.factor v
  obtain ⟨u,f,rfl⟩ := splitLast e
  rw [← mass_iso f, mass_pair, m, ← mul_assoc,
    mul_div_cancel_right₀ _ h.prod_pos.ne', mul_assoc, g.rank_eq,
    mul_div_cancel₀ _ (pow_ne_zero _ v.mult_pos.ne')]
  rw [← sec_congr qp (fun _ _ _ _ ↦ rfl), ← insert_sec, insertA_trans,
    rk_insert_iso, insertA_inr, Sb.rk_tLeft_sub]

/-- The shortened leaf's sections rank, after removing tape multiplier. -/
lemma rk_sections [DecidableEq ι] (h : Scatter S p w) (v : t.Valid)
    {P : ι → ι → LProfile G} {i} (hi : i ∉ S)
    (sym : SymEdges (insert i S) P) (hw : 0 < w i) (hx : x.Neutral) :
    rk (t.k.sections t.s (w i) x.space (t.query S p P (P i))) =
      t.k.mult * ((mass x / ∏ j ∈ S, w j) * t.rank (insert i S) w P) := by
  rw [← v.sec_snoc hx hi hw.le sym, (h.snoc hi hw).rk_sec v,
    mass_pair, mass_leaf v hw.le, Finset.prod_insert hi]
  have := h.prod_pos
  field_simp

end Scatter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
