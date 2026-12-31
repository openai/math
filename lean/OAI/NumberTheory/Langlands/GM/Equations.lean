module

public import OAI.NumberTheory.Langlands.GM.Forms

/-!
# Defined over B
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open MvPolynomial

variable {n k : Type} [Field k] [Fintype n] [DecidableEq n]

def entries (x : Gl n k) : Bool × n × n → k
  | (false,i,j) => x.val i j
  | (true,i,j) => x⁻¹.val i j

variable (n k) in
abbrev Polys := MvPolynomial (Bool × n × n) k

variable {B : Subfield k} {G : Subgroup (Gl n k)}

theorem formulas_poly {p : Gl n k → k} (h : p ∈ formulas n B) :
    ∃ f : Polys n B, ∀ x, eval (entries x) (map B.subtype f) = p x := by
  induction h using Subring.closure_induction with
  | mem p h =>
    rcases h with (⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨a,ha,rfl⟩
    · exact ⟨X (false,i,j), by simp [entries]⟩
    · exact ⟨X (true,i,j), by simp [entries]⟩
    · exact ⟨C ⟨a,ha⟩, by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,h⟩ := i
    obtain ⟨b,e⟩ := j
    exact ⟨a+b, by simp [h,e]⟩
  | mul _ _ _ _ i j =>
    obtain ⟨a,h⟩ := i
    obtain ⟨b,e⟩ := j
    exact ⟨a*b, by simp [h,e]⟩
  | neg _ _ i =>
    obtain ⟨a,h⟩ := i
    exact ⟨-a, by simp [h]⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩

def ideal (G : Subgroup (Gl n k)) : Submodule k (Polys n k) where
  carrier := {p | ∀ x ∈ G, eval (entries x) p = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb x hx => by rw [map_add,ha x hx,hb x hx,add_zero]
  smul_mem' := fun a _ h x hx => by
    rw [smul_eq_C_mul, map_mul,h x hx,mul_zero]

variable [IsAlgClosed k] [CharZero k]

/-- The whole vanishing ideal is generated (even spanned) over B. -/
theorem Stable.ideal_span (s : Stable B G) :
    ideal G = Submodule.span k
      ((ideal G : Set (Polys n k)) ∩ Set.range (map B.subtype)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr Set.inter_subset_left)
  intro p hp
  let f : (p.support → k) →ₗ[k] Polys n k :=
    ∑ i : p.support, (monomial i.val).comp (LinearMap.proj i)
  let S := Submodule.comap f (ideal G)
  have h : StableSpace B S := by
    intro σ hs a ha
    have e : f (σ ∘ a) = map σ.toRingHom (f a) := by simp [f]
    intro x hx
    obtain ⟨x,rfl⟩ := (glCongr σ).surjective x
    have ent : entries (glCongr σ x) = σ.toRingHom ∘ entries x := by
      ext ⟨_|_,i,j⟩ <;> simp [entries, ← map_inv]
    rw [e,ent,← map_eval,ha x ((s.mem_iff hs).mp hx), map_zero]
  let c (i : p.support) := p.coeff i.val
  have fc : f c = p := by
    simpa [f,c] using (Finset.sum_attach p.support
      (fun i => monomial i (p.coeff i))).trans p.as_sum.symm
  rw [← fc]
  have cm : c ∈ S := show f c ∈ _ by rwa [fc]
  rw [← Submodule.mem_comap]
  refine h.le_of_rational (Submodule.comap f _) ?_ cm
  intro a am ai
  exact Submodule.subset_span ⟨am,∑ i : p.support, monomial i.val ⟨a i,ai i⟩,by simp [f]⟩

/-- This is the zero set (in GL) in the ordinary polynomial sense. -/
theorem Stable.zero_set (s : Stable B G)
    (hc : LAG.ZClosed k (G : Set (Gl n k))) (x : Gl n k) :
    x ∈ G ↔ ∀ p : Polys n k, p ∈ ideal G → eval (entries x) p = 0 := by
  refine ⟨fun hx _ hp => hp _ hx,fun h => (s.equations hc x).mpr ?_⟩
  intro f hf hz
  obtain ⟨p,e⟩ := formulas_poly hf
  rw [← e]
  exact h _ (fun y hy => (e y).trans (hz y hy))

/-- Module action by polynomials over B. -/
theorem Realizes.poly {V : FRep k G} {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : Module.Basis ι k V} (h : Realizes B V b) (hv : V.Algebraic)
    (s : Stable B G) (i j : ι) :
    ∃ p : Polys n B, ∀ x : G, eval (entries x.val) (map B.subtype p) = V.toMatrix b x i j := by
  obtain ⟨f,hf,e⟩ := h.formula hv s i j
  obtain ⟨p,ep⟩ := formulas_poly hf
  exact ⟨p,fun x => (ep _).trans (e x)⟩

end OAI.NumberTheory.Langlands.GM
