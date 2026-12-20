module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Sum
public import OAI.NumberTheory.RankCircuits.Spectral.Fund

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)

open Tariff Spectral

private theorem descendants {K Ω I : Type} [Field K] [NumberField K] [Fintype I] [Finite Ω]
    (x : Ω → K) (y : I → Ω → K)
    (φ : K →+* ℂ)
    (h : Below (cell (φ ∘ x)) (cards (fun i => φ ∘ y i)))
    {H : ℝ} (hH : 1 ≤ H) (hS : Real.log (Nat.card Ω) ≤ H)
    (htx : ∀ p, ht (x p) ≤ H) (hty : ∀ i p, ht (y i p) ≤ H) :
    ∃ a b : I → K,
      (∀ i, ht (a i) ≤ (Nat.card I + (Nat.card I : ℝ))^2 * (4*H)) ∧
      (∀ i, ht (b i) ≤ (Nat.card I + (Nat.card I : ℝ))^2 * (4*H)) ∧
      (∀ p, (∑ i, a i • y i) p ≠ 0) ∧
      (∑ i, a i • y i) * x = ∑ i, b i • y i := by
  let := Fintype.ofFinite Ω
  have r : ReadsWith φ (fun _ : Unit => x) y y := by
    obtain ⟨k,n,t⟩ := below_cell.mp h
    exact ⟨k,n,t.1,fun _ => t.2⟩
  rw [Nat.card_eq_fintype_card] at hS ⊢
  obtain ⟨a,b,n,t,pa,pb⟩ := r.descend hH hS (fun _ => htx) hty hty

  exact ⟨a,b (),by simpa using pa, by simpa using pb (), fun p => by simpa using n p,
    by ext p; simpa using t () p⟩

variable {I : Obj.{0}}

@[internal] def ReadsOf (x : C.Line) (y : I ⟶ᵢ C.Line) : Prop :=
  ★[j := C.job](Below (cell (j.incl ∘ x)) (cards (fun i => j.incl ∘ y i)))

@[internal] def comb (a : I ⟶ᵢ C.k.K) (y : I ⟶ᵢ C.Line) : I ⟶ᵢ C.Line := ★(fun i => a i • y i)

theorem comb_at (a : I ⟶ᵢ C.k.K) (y : I ⟶ᵢ C.Line) (i) :
    C.comb a y i = C.const (a i) * y i := by standardize; rfl

variable {C} {g : Scale}

private theorem uniform [n : HFinite I] {y : I ⟶ᵢ C.Line} (h : ∀ i, C.Quiet g (y i)) :
    ∃ H, g.Mod (H / C.n) ∧ ∀ i p, logHt (y i p) ≤ H := by
  by_cases a : Nonempty I
  · obtain ⟨j,q,k⟩ : ∃ j q, ∀ i p, logHt (y i p) ≤ logHt (y j q) := by
      have b := C.seats; have c := C.stock
      standardize with a b c n
      obtain ⟨t,k⟩ := Finite.exists_max (fun t : I × _ => ht (y t.1 t.2))
      exact ⟨_,_,fun i p => k (i,p)⟩
    exact ⟨_,h j q,k⟩
  · exact ⟨0,by trop,fun i => (a ⟨i⟩).elim⟩


theorem ReadsOf.fund [n : HFinite I] {x : C.Line} {y : I ⟶ᵢ C.Line}
    (d : C.ReadsOf x y) (hx : C.Quiet g x) (hy : ∀ i, C.Quiet g (y i))
    (m : g.Mod (hcard I)) :
    ∃ a b : I ⟶ᵢ C.k.K,
      (∀ i, g.Mod (logHt (a i) / C.n)) ∧
      (∀ i, g.Mod (logHt (b i) / C.n)) ∧
      C.Bright (C.join (C.comb a y)) ∧
      C.join (C.comb a y) * x = C.join (C.comb b y) := by
  obtain ⟨H,q,p,t,h⟩ :
      ∃ H : ℝˢ, g.Mod (H / C.n) ∧ (1 ≤ H ∧ hlog (hcard C.Ω) ≤ H) ∧
        (∀ i, logHt (x i) ≤ H) ∧ ∀ i j, logHt (y i j) ≤ H := by
    obtain ⟨H,q,t⟩ := hx.bound
    obtain ⟨K,r,v⟩ := uniform hy
    exact ⟨max (max 1 (hlog (hcard C.Ω))) (max H K),
      by trop [C.space], ⟨le_max_of_le_left (le_max_left ..),le_max_of_le_left (le_max_right ..)⟩,
      fun i => le_max_of_le_right (le_max_of_le_left (t i)),
      fun i j => le_max_of_le_right (le_max_of_le_right (v i j))⟩

  have s := C.seats
  let W : ℝˢ := ((hcard I:ℝˢ) + hcard I)^2 * (4*H)
  obtain ⟨a,b,r,v,e⟩ :
      ∃ a b : I ⟶ᵢ C.k.K, (∀ i, logHt (a i) ≤ W) ∧ (∀ i, logHt (b i) ≤ W) ∧
        C.Bright (C.join (C.comb a y)) ∧
        C.join (C.comb a y) * x = C.join (C.comb b y) := by
    unfold W
    standardize with d p t h n s
    let := Fintype.ofFinite I
    exact descendants _ _ _ d p.1 p.2 t h
  have budget (z : C.k.K) (hz : logHt z ≤ W) : g.Mod (logHt z / C.n) := by
    unfold W at hz; trop [logHt_nn z]
  exact ⟨a,b,fun i => budget _ (r i),fun i => budget _ (v i),e⟩
