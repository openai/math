module

public import OAI.NumberTheory.Langlands.Price.SeqConv
public import OAI.NumberTheory.Langlands.Price.SeqCap
public import OAI.NumberTheory.Langlands.Price.BandCost

/-!
# Interleaving with a summit in the band case

For X in the band, choose k(i) far enough to realize the eventual
rank from i up to ε(i). Using the transition image at floor p as new
sequence entry gives a direct summit; no subsequence is necessary in
this variant of the P4 presentations proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits DG Filter Topology

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {X : Diag seq D} {p v : ℝ}

/-- Realize the eventual rank up to tolerance. -/
lemma Cap.near (h : P.Cap X p v) {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, ∃ d : i ≤ k i, P.rk p (X.go d) ≤ v + ε i ∧
      ∀ j (w : i ≤ j), P.rk p (X.go d) ≤ P.rk p (X.go w) + ε i := by
  apply extraction_forall_of_eventually
    (P := fun i n => ∃ d : i ≤ n, P.rk p (X.go d) ≤ v + ε i ∧
      ∀ j (w : i ≤ j), P.rk p (X.go d) ≤ P.rk p (X.go w) + ε i)
  intro i
  let f (j : Set.Ici i) := P.rk p (X.go j.2)
  have b : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr (fun j => P.rk_nonneg ..)⟩
  obtain ⟨j,w⟩ := exists_lt_of_ciInf_lt (show (⨅ j, f j) < (⨅ j, f j) + ε i by linarith [he i])
  filter_upwards [eventually_ge_atTop (j : ℕ), h.eventually (lt_add_of_pos_right v (he i)) i] with n le a
  obtain ⟨d,hd⟩ := a
  refine ⟨d,hd.le,fun m u => ?_⟩
  rw [← X.go_go j.2 le]
  exact (P.rk_comp_le_left ..).trans
    (w.le.trans (add_le_add (ciInf_le b ⟨m,u⟩) le_rfl))

private lemma image_seq (hx : ∀ i : ℕ, P.InBand p (X.ob i))
    {k : ℕ → ℕ} (mk : Monotone k) (d : ∀ i, i ≤ k i) :
    ∃ K Y, (seq ⤇ D).triCat.ext K X Y ∧ seq.ProZero K ∧
      (∀ i : ℕ, P.InBand p (Y.ob i)) ∧
      (∀ i : ℕ, P.r p (Y.ob i) = P.rk p (X.go (d i))) ∧
      (∀ i : ℕ, P.rk p (X.go ((Nat.le_succ i).trans (d _))) ≤ P.rk p (Y.step i)) := by
  choose A I B a e j b fac ta tb hi lo rk band using fun i =>
    P.factor_band (p := p) (X.go (d i)) (hx i).1 (hx (k i)).2 (by linarith) (by linarith)
  have tk (i : ℕ) : X.step i ≫ X.go (d (i+1)) = X.go ((Nat.le_succ i).trans (d _)) := by
    rw [← X.go_succ, X.go_go]
  have step (i : ℕ) : ∃ s : I i ⟶ I (i+1), e i ≫ s = X.step i ≫ e (i+1) := by
    apply (ta i).desc
    apply P.lift_ext (tb (i+1)) (lo (i+1)) (hi i)
    rw [zero_comp, Category.assoc, Category.assoc, fac, tk,
      ← X.go_go (d i) (mk (Nat.le_succ i)), ← fac, ← Category.assoc, ← Category.assoc,
      (ta i).comp, zero_comp, zero_comp]
  choose s hs using step
  let Y := seq.mk I s
  have stepY (i : ℕ) : Y.step i = s i := seq.mk_step ..
  obtain ⟨g,hg⟩ := seq.full X Y e (fun i => by rw [stepY, hs])
  obtain ⟨K,f,t⟩ := (seq ⤇ D).triCat.fiber g
  refine ⟨K,Y,t.ext,?_,band,rk,?_⟩
  · intro i
    have h : P.High p (K.ob i) := by
      have v := t.vertex i
      rw [hg] at v
      exact P.high_iso (hi i) ((ta i).fiber_iso v).choose
    refine ⟨k i,d i,P.lift_ext (t.vertex (k i)) (InBand.low (band (k i))) h ?_⟩
    rw [zero_comp, seq.go_naturality, ← fac, ← hg, ← Category.assoc, (t.vertex i).comp, zero_comp]
  · intro i
    rw [stepY, ← tk, ← fac, ← Category.assoc, ← hs]
    exact (P.rk_comp_le_left ..).trans (P.rk_comp_le_right ..)

lemma Cap.summit (h : P.Cap X p v) (hx : ∀ i : ℕ, P.InBand p (X.ob i)) :
    ∃ K Y, (seq ⤇ D).triCat.ext K X Y ∧ seq.ProZero K ∧ P.SeqSummit Y ∧
      (v = 0 → P.MassNull Y.ob) := by
  obtain ⟨ε,pos,sm⟩ := positive_summable
  obtain ⟨k,mk,est⟩ := h.near pos
  choose d b near using est
  obtain ⟨K,Y,t,z,band,rk,le⟩ := image_seq hx mk.monotone d
  have bd (i : ℕ) : P.r p (Y.ob i) ≤ v + ε i := (rk i).trans_le (b i)
  obtain ⟨c,hc⟩ := sm.tendsto_atTop_zero.bddAbove_range
  have s : P.SeqSummit Y := by
    refine P.summit_band band (r := v+c) (fun i =>
      (bd i).trans (add_le_add le_rfl (hc ⟨i,rfl⟩))) ?_
    refine Summable.of_nonneg_of_le (fun _ => sub_nonneg.mpr (P.rk_le_source ..)) (fun i => ?_) sm
    rw [sub_le_iff_le_add', rk]
    exact (near i _ _).trans (add_le_add (le i) le_rfl)
  refine ⟨K,Y,t,z,s,fun e => ⟨s.bounded,?_⟩⟩
  refine squeeze_zero (g := fun i => 4 * ε i) (fun _ => P.mass_nonneg _) (fun i => ?_) ?_
  · exact (band i).mass.trans (mul_le_mul_of_nonneg_left (by simpa [e] using bd i) (by norm_num))
  · simpa using sm.tendsto_atTop_zero.const_mul 4

lemma Cap.isNull (h : P.Cap X p 0) (hx : ∀ i : ℕ, P.InBand p (X.ob i))
    (dc : P.DirectComplete) : seq.IsNull X := by
  obtain ⟨_,_,t,z,_,n⟩ := h.summit hx
  exact seq.stable_isNull.mid t z.isNull (dc.isNull (n rfl))

end OAI.NumberTheory.Langlands.Price
