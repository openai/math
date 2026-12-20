module

public import OAI.NumberTheory.RankCircuits.Freeze.Thin
public import OAI.NumberTheory.RankCircuits.Spectral.Fund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Spectral
open scoped Surf

variable {E : Env}

variable {I : Type} [Fintype I]

theorem Keys.deck {j : Job E} {u v : Board j → j.K} (d : I → Board j → j.K)
    (h : Below (cell (j.incl ∘ (u/v))) (cards (fun i => j.incl ∘ d i)))
    {H : ℝ} (hH : 1 ≤ H) (hS : Real.log (Fintype.card (Board j)) ≤ H)
    (hu : ∀ p, ht ((u/v) p) ≤ H) (hv : ∀ p, v p ≠ 0)
    (hd : ∀ i p, ht (d i p) ≤ H) :
    let toll := ((Fintype.card I:ℝ) + Fintype.card Unit * Fintype.card I)^2 * (4*H)
    ∃ a b : I → j.K,
      (∀ i, ht (a i) ≤ toll) ∧ (∀ i, ht (b i) ≤ toll) ∧
      (∀ p, ∑ i, a i * d i p ≠ 0) ∧
      ∀ p, u p * (∑ i, a i * d i p) = v p * (∑ i, b i * d i p) := by
  have r : ReadsWith j.incl (fun _ : Unit => u/v) d d := by
    rw [below_cell] at h
    obtain ⟨k,hk,r,t⟩ := h
    exact ⟨k,hk,r,fun _ => t⟩
  obtain ⟨a,b,n,x,f,g⟩ := r.descend hH hS (fun _ => hu) hd hd
  refine ⟨a,b (),f,g (),n,fun p => ?_⟩
  rw [← x, Pi.div_apply]
  field_simp [hv p]

@[internal] def Dealt (d : fixed I ⟶ᵢ Wave E) (u v : Wave E) : Prop :=
  ★[j := job E](Below (cell (j.incl ∘ (u/v))) (cards (fun i => j.incl ∘ d i)))

@[internal] private def pile (s : Finset I) (d : fixed I ⟶ᵢ Wave E)
    (a : fixed I ⟶ᵢ (field E).K) : Wave E :=
  ★(fun p => ∑ i ∈ s, a i * d i p)

omit [Fintype I] in
private theorem pile_eq (s : Finset I) (d : fixed I ⟶ᵢ Wave E)
    (a : fixed I ⟶ᵢ (field E).K) :
    pile s d a = ∑ i ∈ s, foam (a (std i)) * d (std i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    standardize; funext; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    standardize
    funext p
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_insert hi]

theorem std_covers {α : Type*} [Finite α] (i : Hy α) : ∃ x, std x = i := by
  classical
  cases nonempty_fintype α
  suffices ∀ s : Finset α, ★(i ∈ s) → ∃ x, std x = i from
    this Finset.univ (by standardize; simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro h
    exfalso
    standardize with h
    simp at h
  | insert x s _ ih =>
    intro h
    have e : i = std x ∨ ★(i ∈ s) := by standardize with h; simpa using h
    exact e.elim (fun j => ⟨_,j.symm⟩) ih

variable [Nonempty I] {d : fixed I ⟶ᵢ Wave E} {u v : Wave E}

private theorem ceiling (hu : Thin u) (hv : Thin v) (hd : ∀ i, Thin (d (std i))) :
    ∃ H : ℝˢ, H ≼ allot ∧ 1 ≤ H ∧ hlog (groupOrder E) ≤ H ∧
      (∀ p, NF.weil ((u/v) p) ≤ H) ∧ ∀ i p, NF.weil (d i p) ≤ H := by
  have f : ∃ p, ∀ q, NF.weil ((u/v) q) ≤ NF.weil ((u/v) p) := by
    standardize
    exact Finite.exists_max _
  have g : ∃ i p, ∀ k q, NF.weil (d k q) ≤ NF.weil (d i p) := by
    standardize
    obtain ⟨⟨i,p⟩,h⟩ := Finite.exists_max fun ip : I × _ => ht (d ip.1 ip.2)
    exact ⟨i,p,fun k q => h (k,q)⟩
  obtain ⟨p,f⟩ := f
  obtain ⟨i,q,g⟩ := g
  obtain ⟨i,rfl⟩ := std_covers i
  have b : Light ((u/v) p) := by
    rw [NF.row_div]; exact (hu.light p).div (hv.light p)
  refine ⟨max (max 1 _) (max _ _), ?_,
    le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right,
    fun x => (f x).trans (le_sup_of_le_right le_sup_left),
    fun k y => (g k y).trans (le_sup_of_le_right le_sup_right)⟩
  trop [(hd i).light q]

def ink (d : I → Wave E) (a : I → (field E).K) : Wave E :=
  ∑ i, foam (a i) * d i

omit [Nonempty I] in
theorem Thin.ink {d : I → Wave E} {a : I → (field E).K}
    (hd : ∀ i, Thin (d i)) (ha : ∀ i, Light (a i)) :
    Thin (ink d a) :=
  sum (fun i => (salt (ha i)).mul (hd i)) _

theorem Dealt.print
    (h : Dealt d u v) (hu : Buoy u) (hv : Buoy v) (hd : ∀ i, Thin (d (std i))) :
    ∃ a b : I → (field E).K, (∀ i, Light (a i)) ∧ (∀ i, Light (b i)) ∧
      Buoy (ink (fun i => d (std i)) a) ∧ Buoy (ink (fun i => d (std i)) b) ∧
      u * ink (fun i => d (std i)) a = v * ink (fun i => d (std i)) b := by
  obtain ⟨H,hm,hp,hS,hU,hD⟩ := ceiling hu.thin hv.thin hd
  have hvL := hv.lit
  have huL := hu.lit
  let toll := std (((Fintype.card I:ℝ) + Fintype.card Unit * Fintype.card I)^2) * (4*H)
  have m : toll ≼ allot := by unfold toll; trop
  have r : ∃ a b : fixed I ⟶ᵢ (field E).K, (∀ i, NF.weil (a i) ≤ toll) ∧
      (∀ i, NF.weil (b i) ≤ toll) ∧
      Lit (pile Finset.univ d a) ∧ Lit (pile Finset.univ d b) ∧
      u * pile Finset.univ d a = v * pile Finset.univ d b := by
    unfold toll
    standardize with hp hS hU hD h hvL huL
    rw [Nat.card_eq_fintype_card] at hS
    obtain ⟨a,b,f,g,n,e⟩ := Keys.deck d h hp hS hU hvL hD
    refine ⟨a,b,f,g,n,?_,funext e⟩
    intro p h0
    exact mul_ne_zero (huL p) (n p) ((e p).trans (mul_eq_zero_of_right _ h0))
  obtain ⟨a,b,f,g,n,o,e⟩ := r
  have f' (i) : Light (a (std i)) := by trop [f (std i)]
  have g' (i) : Light (b (std i)) := by trop [g (std i)]
  rw [pile_eq] at n o
  rw [pile_eq,pile_eq] at e
  exact ⟨_,_,f',g',⟨Thin.ink hd f',n⟩,⟨Thin.ink hd g',o⟩,e⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
