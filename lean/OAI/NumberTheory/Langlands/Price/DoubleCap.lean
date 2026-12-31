module

public import OAI.NumberTheory.Langlands.Price.SeqProfile

/-!
# Fubini for profiles via caps on the product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

/-- The eventual rank from any fixed source equals rank after mapping to
the profile colimit (lower bound automatic by composition). -/
lemma ProfileConv.approx {X Y : Diag seq D} {f : X ⟶ Y}
    (hf : P.ProfileConv f) (p : ℝ) {i : ℕ} {A : D.Obj} (a : A ⟶ X.ob i)
    {w : ℝ} (h : P.rk p (a ≫ atV f i) < w) :
    ∃ j, ∃ e : i ≤ j, P.rk p (a ≫ X.go e) < w := by
  obtain ⟨K,k,t⟩ := (seq ⤇ D).triCat.fiber f
  have n : P.NullProfile K :=
    (P.stable_nullProfile.susp (t.susp ((seq ⤇ D).triCat.coneObj_tri f).choose_spec)).mp hf.null
  obtain ⟨j,e,z⟩ := n p _ (sub_pos.mpr h) i
  refine ⟨j,e,(P.rk_five p (t.vertex i) a (X.go e)).trans_lt ?_⟩
  rw [← seq.go_naturality]
  exact lt_sub_iff_add_lt.mp ((P.rk_comp_le_left ..).trans_lt z)

/-- A profile bound on the product. The condition concerns the underlying
grid of vertex maps only; in particular doesn't involve any choice of
diagonal coherences. -/
def DoubleCap (P : Price D.triCat) (X : Diag seq (seq ⤇ D)) (p v : ℝ) : Prop :=
  ∀ w, v < w → ∀ i j : ℕ, ∃ k l, ∃ d : i ≤ k, ∃ e : j ≤ l,
    P.rk p (atV (X.go d) j ≫ (X.ob k).go e) < w

private lemma rk_at_eq {X Y : Diag seq D} (hx : seq.IsConst X) (hy : seq.IsConst Y)
    (g : X ⟶ Y) (p : ℝ) (i j : ℕ) :
    P.rk p (atV g i) = P.rk p (atV g j) := by
  have k (n : ℕ) : P.rk p (atV g n) = P.rk p (atV g 0) := by
    have := hx.go (Nat.zero_le n)
    have := hy.go (Nat.zero_le n)
    exact P.rk_square p (seq.go_naturality g (Nat.zero_le n)).symm
  exact (k i).trans (k j).symm

variable {X Y : Diag seq (seq ⤇ D)} {f : X ⟶ Y}

lemma doubleCap_iff (h : ∀ i, P.ProfileConv (atV f i)) (n : ℕ) (p v : ℝ) :
    P.DoubleCap X p v ↔ P.Cap (((vert D (K := seq) n).post seq).obj Y) p v := by
  unfold Cap
  simp only [DG.Strict.post_go]
  change P.DoubleCap X p v ↔ ∀ w, v < w → ∀ i : ℕ, ∃ k, ∃ d : i ≤ k, P.rk p (atV (Y.go d) n) < w
  have nat {i k : ℕ} (d : i ≤ k) (j : ℕ) :
      atV (atV f i) j ≫ atV (Y.go d) j = atV (X.go d) j ≫ atV (atV f k) j := by
    rw [← atV_comp,← seq.go_naturality,atV_comp]
  constructor
  · intro c w vw i
    obtain ⟨u,a,b⟩ := exists_between vw
    obtain ⟨j,r⟩ := ((h i).target_defect p).eventually (gt_mem_nhds (sub_pos.mpr b)) |>.exists
    change P.r p _ - P.rk p (atV (atV f i) j) < w-u at r
    obtain ⟨k,l,d,e,z⟩ := c _ a i j
    have low : P.rk p (atV (atV f i) j ≫ atV (Y.go d) j) < u := by
      have := (h k).isConst.go e
      rw [nat, ← P.rk_comp_iso p _ ((Y.ob k).go e), Category.assoc,
        ← seq.go_naturality, ← Category.assoc]
      exact (P.rk_comp_le_left ..).trans_lt z
    refine ⟨k,d,?_⟩
    rw [rk_at_eq (h i).isConst (h k).isConst (Y.go d) p n j]
    linarith only [P.rk_le_comp_add p (atV (atV f i) j) (atV (Y.go d) j),low,r]
  · intro c w vw i j
    obtain ⟨k,d,b⟩ := c _ vw i
    rw [rk_at_eq (h i).isConst (h k).isConst (Y.go d) p n j] at b
    obtain ⟨l,e,z⟩ := (h k).approx p (atV (X.go d) j)
      (w := w) (by rw [← nat]; exact (P.rk_comp_le_right ..).trans_lt b)
    exact ⟨k,l,d,e,z⟩

end OAI.NumberTheory.Langlands.Price
