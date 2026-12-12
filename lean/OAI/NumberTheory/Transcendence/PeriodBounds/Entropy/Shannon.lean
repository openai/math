module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Entropy

/-!
# Entropy API for wire statistics

For finite alphabets we use uniform labels; statistics valued in any `Type`.
Definition by the existing Shannon entropy (`Law.H`). Natural log throughout.
Simple inequalities here are wrappers around that library; for more, unfold
`shannon` and use `Law` directly (including its joint-law notation `⊔ᵣ`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

variable [Digit]

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {X Y Z A C : Type}

export OAI.NumberTheory.Transcendence.Schanuel (Refines)

namespace Refines
export OAI.NumberTheory.Transcendence.Schanuel.Refines (id refl trans of_injective comp fst snd pair const of_comp reads)
end Refines

/-! ## Uniform law -/

open scoped Alphabet

def unif (X : Type) [Alphabet X] : Law X :=
  letI := Fintype.ofFinite X
  Law.uniform X

variable [Alphabet X]

lemma unif_eq (X : Type) [Alphabet X] [i : Fintype X] :
    unif X = Law.uniform X := by
  have hi : i = @Fintype.ofFinite X (Alphabet.finite) := Subsingleton.elim _ _
  subst i
  rfl

@[simp]
lemma weight_unif (x : X) : (unif X).weight x = (Nat.card X : ℝ)⁻¹ := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.weight_uniform, Nat.card_eq_fintype_card]

@[simp] lemma mem_supp_unif (x : X) : x ∈ (unif X).supp := by
  let := Fintype.ofFinite X
  simp [unif_eq]

lemma prob_unif (p : X → Prop) :
    (unif X).prob p = (Nat.card {x // p x} : ℝ) / Nat.card X := by
  classical
  let := Fintype.ofFinite X
  rw [unif_eq, Law.uniform, Law.prob_uniformOn]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma weight_map_unif (f : X → Y) (y : Y) :
    ((unif X).map f).weight y =
      (Nat.card {x // f x = y} : ℝ) / Nat.card X := by
  rw [Law.weight_map, prob_unif]

lemma factors_of_refines {f : X → Y} {g : X → Z} (h : Refines f g) :
    ∃ a, g = a ∘ f := by
  obtain ⟨a,h⟩ := (h.reads (μ := unif X)).factors
  exact ⟨a, funext (fun x => h x (mem_supp_unif _))⟩

lemma map_unif [Alphabet Y] (e : X ≃ Y) :
    (unif X).map e = unif Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [unif_eq, unif_eq, Law.uniform_map]

lemma unif_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    unif (X × Y) = (unif X).prod (unif Y) :=
  Law.ext fun x => by
    rw [Law.weight_prod, weight_unif, weight_unif, weight_unif, Nat.card_prod, Nat.cast_mul,
      mul_inv]

@[simp] lemma ent_unif (X : Type) [Alphabet X] :
    (unif X).ent = width X := by
  let := Fintype.ofFinite X
  rw [unif_eq, Law.ent_uniform, width, Nat.card_eq_fintype_card]

/-! ## Shannon entropy -/

/-- Shannon entropy of a wire statistic (natural log). -/
def shannon (f : X → Y) : ℝ :=
  (unif X).H f

lemma shannon_nonneg (f : X → Y) : 0 ≤ shannon f :=
  Law.H_nonneg _ _

lemma shannon_mono {f : X → Y} {g : X → Z} (h : Refines f g) :
    shannon g ≤ shannon f :=
  Law.H_mono h.reads

lemma shannon_eq {f : X → Y} {g : X → Z} (h : Refines f g) (k : Refines g f) :
    shannon f = shannon g :=
  le_antisymm (shannon_mono k) (shannon_mono h)

@[simp] lemma shannon_const (X : Type) [Alphabet X] (y : Y) :
    shannon (fun _ : X => y) = 0 :=
  Law.H_const _ _

@[simp] lemma shannon_id (X : Type) [Alphabet X] :
    shannon (id : X → X) = width X :=
  (Law.H_id _).trans (ent_unif X)

lemma shannon_injective {f : X → Y} (h : Function.Injective f) :
    shannon f = width X :=
  (shannon_eq (.of_injective h) .id).trans (shannon_id _)

lemma shannon_le_width (f : X → Y) :
    shannon f ≤ width X :=
  (shannon_mono .id).trans_eq (shannon_id _)

lemma shannon_le_target [Finite Y] (f : X → Y) :
    shannon f ≤ width Y := by
  let := Fintype.ofFinite Y
  rw [width, Nat.card_eq_fintype_card]
  exact Law.H_le_log_fintype _ _

lemma shannon_le_range (f : X → Y) :
    shannon f ≤ Real.log (Set.range f).ncard := by
  let := (Set.finite_range f).fintype
  rw [Set.ncard_eq_toFinset_card']
  exact Law.H_le_log_card_of_mem _ _ _ (by intro x _; simp)

lemma shannon_pair_le (f : X → Y) (g : X → Z) :
    shannon (fun x => (f x, g x)) ≤ shannon f + shannon g :=
  Law.H_pair_le _ _ _

lemma shannon_equiv [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    shannon (fun x => f (e x)) = shannon f := by
  change (unif X).H (f ∘ e) = (unif Y).H f
  rw [← Law.H_map, map_unif]

@[simp] lemma shannon_fst (X Y : Type) [Alphabet X] [Alphabet Y] :
    shannon (Prod.fst : X × Y → X) = width X := by
  rw [shannon, unif_prod, Law.H, Law.map_fst_prod, ent_unif]

@[simp] lemma shannon_snd (X Y : Type) [Alphabet X] [Alphabet Y] :
    shannon (Prod.snd : X × Y → Y) = width Y := by
  rw [shannon, unif_prod, Law.H, Law.map_snd_prod, ent_unif]

lemma shannon_comp_fst (Y : Type) [Alphabet Y] (f : X → Z) :
    shannon (fun x : X × Y => f x.1) = shannon f := by
  change (unif (X × Y)).H (f ∘ Prod.fst) = (unif X).H _
  rw [unif_prod, ← Law.H_map, Law.map_fst_prod]

lemma shannon_comp_snd (Y : Type) [Alphabet Y] (f : X → Z) :
    shannon (fun x : Y × X => f x.2) = shannon f := by
  change (unif (Y × X)).H (f ∘ Prod.snd) = (unif X).H _
  rw [unif_prod, ← Law.H_map, Law.map_snd_prod]

lemma shannon_prod [Alphabet Y] (f : X → A) (g : Y → C) :
    shannon (Prod.map f g) = shannon f + shannon g := by
  unfold shannon Law.H
  rw [unif_prod, ← Law.ent_prod]
  exact congrArg Law.ent (Law.ext_avg fun _ => by simp only [Law.avg_map, Law.avg_prod]; rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds
