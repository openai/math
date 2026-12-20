module

public import OAI.NumberTheory.RankCircuits.Aero.Sector

/-! # Approximation from menus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open scoped Pointwise

variable {S K α : Type} [Field K] {P : Market S K} {s : Finset S} {x y : Ledger P α}


/-- Device supported on these sites. -/
def Here (s : Finset S) (x : Ledger P α) : Prop :=
  ∃ D, mint P D = x ∧ D.loc.supp ⊆ s

lemma Here.add (h : Here s x) (g : Here s y) : Here s (x + y) := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  exact ⟨_,mint_prod ..,(Layout.supp_prod ..).trans (Set.union_subset h g)⟩


lemma here_zero : Here s (0 : Ledger P α) :=
  ⟨_,mint_zero _,by simp [Layout.supp]⟩

lemma here_coin (c : ℝ) : Here s (coin c : Ledger P α) :=
  ⟨_,rfl,by simp [Layout.supp]⟩

lemma here_stamp {i} (hi : i ∈ s) {B : Type} (f : α → B) :
    Here s (stamp P i f) :=
  ⟨_,rfl,(Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hi)⟩

variable [Finite α] {c d : ℝ} {X Y : Set (Ledger P α)}


/-- Every finite payoff achievable with x can be matched with an entry from X
up to c, in any context supported on s. -/
structure Hunt (s : Finset S) (x : Ledger P α) (X : Set (Ledger P α)) (c : ℝ) : Prop where
  here : Here s x
  offer {z : Ledger P α} (hz : Here s z) {r : ℝ} (e : cost (z+x) = r) :
    ∃ y ∈ X, Here s y ∧ ∃ b : ℝ, cost (z+y) = b ∧ r ≤ b+c


lemma hunt_refl (hx : Here s x) (hm : x ∈ X) (hc : 0 ≤ c) : Hunt s x X c :=
  ⟨hx,by intro _ _ _ e; exact ⟨_,hm,hx,_,e,le_add_of_nonneg_right hc⟩⟩

lemma Hunt.add (h : Hunt s x X c) (g : Hunt s y Y d) :
    Hunt s (x+y) (X+Y) (c+d) := by
  refine ⟨h.here.add g.here,?_⟩
  intro z hz r e
  rw [← add_assoc] at e
  obtain ⟨y',hy,sy,a,ea,hra⟩ := g.offer (hz.add h.here) e
  rw [add_right_comm] at ea
  obtain ⟨x',hx,sx,b,eb,hab⟩ := h.offer (hz.add sy) ea
  exact ⟨_,Set.add_mem_add hx hy, sx.add sy,b,by rw [← add_assoc, add_right_comm, eb], by linarith⟩

lemma Hunt.mono (h : Hunt s x X c) (hd : c ≤ d) : Hunt s x X d := by
  refine ⟨h.here,?_⟩
  intro z hz r e
  obtain ⟨y,hy,sy,a,ea,hra⟩ := h.offer hz e
  exact ⟨_,hy,sy,_,ea,hra.trans (add_le_add le_rfl hd)⟩


omit [Finite α] in
abbrev replace (D : Device S (α → K)) (f : D.X → α → K) :=
  { D with val := f }

variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
  {I : Type} [Fintype I]


lemma fragment (hs : s.Nonempty)
    (D : Device S (α → K)) (hD : D.loc.supp ⊆ s)
    (f : I → D.X → α → K) (hf : ∀ a, D.val a = ∑ i, f i a)
    {z : Ledger (sectorMarket p) α} (hz : Here s z) {r b : ℝ}
    (e : cost (z + mint _ D) = r) (h : b + W s * Real.log (Fintype.card I) < r) :
    ∃ i, b < cost (z + mint _ (replace D (f i))) := by
  by_contra! hc
  obtain ⟨Z,rfl,hZ⟩ := hz
  let A (d : Device S (α → K)) := (Z.prod d).map (readAll α)
  have eq (d) : cost (mint (sectorMarket p) Z + mint _ d) =
      p.sector (A d).loc (A d).w (A d).val := by rw [← mint_prod, cost_mint]; rfl
  have ha : (A D).val = ∑ i, (A (replace D (f i))).val := by
    ext
    simp [A,replace,hf,Finset.sum_apply,Finset.mul_sum]
  refine not_le.mpr (EReal.coe_lt_coe_iff.mpr h) ?_
  rw [← e,eq,ha]
  exact p.sector_sum_le hs ((Layout.supp_prod ..).trans (Set.union_subset hZ hD))
    (A D).isScore (fun i => (eq _).ge.trans (hc i))


lemma hunt_fragments (hs : s.Nonempty)
    (D : Device S (α → K)) (hD : D.loc.supp ⊆ s)
    (f : I → D.X → α → K) (hf : ∀ a, D.val a = ∑ i, f i a)
    (hd : W s * Real.log (Fintype.card I) < d)
    (X : Set (Ledger (sectorMarket p) α))
    (hx : ∀ i,
      (∃ y ∈ X, Here s y ∧
        mint _ (replace D (f i)) ≤ y + coin (c-d) ∧
        (∃ fee, y ≤ mint _ D + coin fee)) ∨
      mint (sectorMarket p) (replace D (f i)) ≤ mint _ D + coin (-d)) :
    Hunt s (mint _ D) X c := by
  refine ⟨⟨_,rfl,hD⟩,?_⟩
  intro z hz r e
  obtain ⟨i,hi⟩ := fragment p hs D hD f hf hz e (b:=r-d) (by linarith)
  rcases hx i with ⟨y,hy,sy,lo,fee,hfee⟩|tail
  swap
  · have t := hi.trans_le (cost_mono (add_le_add le_rfl tail))
    rw [← add_assoc, cost_coin,e, ← EReal.coe_add,← sub_eq_add_neg] at t
    exact lt_irrefl _ t |>.elim
  have upper := cost_mono (add_le_add (le_refl z) hfee)
  rw [← add_assoc,cost_coin,e,← EReal.coe_add] at upper
  have lower := hi.trans_le (cost_mono (add_le_add le_rfl lo))
  rw [← add_assoc, cost_coin] at lower

  refine ⟨_,hy,sy,?_⟩
  generalize cost (z+y) = u at *
  induction u
  · simp at lower
  swap; · exact (EReal.coe_ne_top _ (top_unique upper)).elim
  refine ⟨_,rfl,?_⟩
  rw [← EReal.coe_add,EReal.coe_lt_coe_iff] at lower
  linarith
