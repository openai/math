module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI
public import OAI.NumberTheory.Transcendence.Eff.EliminateSpec

/-!
# Passing a period-ideal oracle to rational functions

Elementary elimination argument. Write down a graph, including
auxiliary coordinates for inverses of denominators. Any polynomial
identity on the second tuple, over algebraic numbers, holds on the
entire graph: clear denominators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PIMath

open MvPolynomial

variable {ι κ : Type}

abbrev Poly (ι : Type) := MvPolynomial ι qbar

/-- A formula for the second tuple with denominator guards. -/
def Graph (p : κ → Poly ι × Poly ι) (x : ι → ℂ) (y : κ → ℂ) : Prop :=
  ∀ i, aeval x (p i).2 ≠ 0 ∧ y i = aeval x (p i).1 / aeval x (p i).2

/-- Clear denominators, keeping the denominator nonzero on the graph. -/
lemma clear (p : κ → Poly ι × Poly ι)
    {K : IntermediateField ℚ ℂ} (h : K ≤ qbar) (f : MvPolynomial κ K) :
    ∃ a b : Poly ι, ∀ x y, Graph p x y →
      aeval x b ≠ 0 ∧ aeval y f = aeval x a / aeval x b := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C ⟨c.val, h c.property⟩, 1, fun x y _ => ?_⟩
    rw [map_one, div_one, aeval_C, aeval_C]
    exact ⟨one_ne_zero, rfl⟩
  | add f g hf hg =>
    obtain ⟨a,b,hf⟩ := hf
    obtain ⟨c,d,hg⟩ := hg
    refine ⟨a*d + b*c, b*d, fun x y h => ?_⟩
    obtain ⟨hb,hf⟩ := hf x y h
    obtain ⟨hd,hg⟩ := hg x y h
    rw [map_add, map_add, map_mul, map_mul, map_mul, hf, hg, div_add_div _ _ hb hd]
    exact ⟨mul_ne_zero hb hd, rfl⟩
  | mul_X f i hf =>
    obtain ⟨a,b,hf⟩ := hf
    refine ⟨a * (p i).1, b * (p i).2, fun x y h => ?_⟩
    obtain ⟨hb,hf⟩ := hf x y h
    obtain ⟨hd,he⟩ := h i
    rw [map_mul, map_mul, map_mul, hf, aeval_X, he, div_mul_div_comm]
    exact ⟨mul_ne_zero hb hd, rfl⟩

lemma Graph.vanish {p : κ → Poly ι × Poly ι}
    {x x' : ι → ℂ} {y y' : κ → ℂ} (h : Graph p x y) (h' : Graph p x' y')
    (sp : periodIdeal qbar x ≤ periodIdeal qbar x')
    {K : IntermediateField ℚ ℂ} (hK : K ≤ qbar)
    (f : MvPolynomial κ K) (hf : aeval y f = 0) :
    aeval y' f = 0 := by
  obtain ⟨a,b,e⟩ := clear p hK f
  obtain ⟨hb,hf'⟩ := e x y h
  rw [eq_div_iff hb, hf, zero_mul] at hf'
  have : aeval x' a = 0 := sp (show a ∈ periodIdeal qbar x from hf'.symm)
  rw [(e x' y' h').2, this, zero_div]

abbrev Index (ι κ : Type) := ι ⊕ (κ ⊕ κ)
abbrev right : κ → Index ι κ := fun j => .inr (.inl j)
abbrev aux : κ → Index ι κ := fun j => .inr (.inr j)

/-- Equations on variables x, y and auxiliaries. -/
def equations (l : List (Poly ι)) (p : κ → Poly ι × Poly ι) (m : List κ) :
    List (Poly (Index ι κ)) :=
  l.map (rename Sum.inl) ++
  m.map (fun j => X (right j) * rename Sum.inl (p j).2 - rename Sum.inl (p j).1) ++
  m.map (fun j => X (aux j) * rename Sum.inl (p j).2 - 1)

def projZero (ps : List (Poly (Index ι κ))) : Set (κ → ℂ) :=
  (fun z => z ∘ right) '' {z | ∀ p ∈ ps, aeval z p = 0}

/-- Correctness of elimination on the given equations. -/
theorem elimination {x : ι → ℂ} {l : List (Poly ι)}
    (hl : Ideal.span {p | p ∈ l} = periodIdeal qbar x)
    {p : κ → Poly ι × Poly ι} {y : κ → ℂ} (hy : Graph p x y)
    {m : List κ} (hm : ∀ j, j ∈ m)
    {K : IntermediateField ℚ ℂ} (hK : K ≤ qbar) :
    vanIdeal K (projZero (equations l p m)) = periodIdeal K y := by
  ext f
  rw [mem_vanIdeal]
  constructor
  · intro h
    apply h y
    refine ⟨Sum.elim x (Sum.elim y (fun j => (aeval x (p j).2)⁻¹)), ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, equations, List.forall_mem_append, List.forall_mem_map,
      map_sub, map_mul, map_one, aeval_X, aeval_rename, Sum.elim_comp_inl, sub_eq_zero]
    refine ⟨⟨?_, fun j _ => (eq_div_iff (hy j).1).mp (hy j).2⟩,
      fun j _ => inv_mul_cancel₀ (hy j).1⟩
    intro q hq
    change q ∈ periodIdeal qbar x
    rw [← hl]
    exact Ideal.subset_span hq
  · rintro hf _ ⟨z,hz,rfl⟩
    simp only [Set.mem_ofPred_eq, equations, List.forall_mem_append, List.forall_mem_map,
      map_sub, map_mul, map_one, aeval_X, aeval_rename, sub_eq_zero] at hz
    rcases hz with ⟨⟨hl', hp⟩, hd⟩
    refine hy.vanish (x' := z ∘ Sum.inl) ?_ ?_ hK f hf
    · intro j
      have h : aeval (z ∘ Sum.inl) (p j).2 ≠ 0 :=
        right_ne_zero_of_mul ((hd j (hm j)).symm ▸ one_ne_zero)
      exact ⟨h, (eq_div_iff h).mpr (hp j (hm j))⟩
    · rw [← hl, Ideal.span_le]
      exact hl'

end OAI.NumberTheory.Transcendence.Effective.PIMath
