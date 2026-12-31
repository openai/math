module

public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMS.GradingRules

/-!
# Subsystem generation and embeddings

`S.span P` generated subsystem; `e.map U` image of subsystem by embedding.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C} {b : Bool}

namespace Subsys

variable {S : LMS C b}

instance : PartialOrder (Subsys S) where
  le_refl _ _ _ := id
  le_trans _ _ _ h k _ _ hx := k (h hx)
  le_antisymm _ _ h k := by ext; exact ⟨fun hx => h hx, fun hx => k hx⟩

def inter (s : Set (Subsys S)) : Subsys S where
  has x := ∀ U ∈ s, U.has x
  zero _ U _ := U.zero _
  act hx _ U h := U.act (hx U h) _
  shift hx _ U h := U.shift (hx U h) _
  sum hx hy _ U h := U.sum (hx U h) (hy U h) _
  mul hx hy U h := U.mul (hx U h) (hy U h)
  sup hx hy U h := U.sup (hx U h) (hy U h)
  inf hx hy U h := U.inf (hx U h) (hy U h)
  proj _ _ hx U h := U.proj _ (hx U h)
  rest _ _ hx U h := U.rest _ (hx U h)
  closed _ := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun _ => U.closed _

instance : InfSet (Subsys S) := ⟨inter⟩

instance : CompleteLattice (Subsys S) :=
  completeLatticeOfInf _ fun _ => ⟨fun U h _ _ hx => hx U h, fun _ h _ _ hx _ hu => h hu hx⟩

@[simp] theorem top_has (x : S A) : (⊤ : Subsys S).has x := by
  rw [← sInf_empty]
  exact fun _ h => h.elim

end Subsys

section

variable (S : LMS C b)

/-- Generated subsystem. -/
def span (P : ∀ {A}, S A → Prop) : Subsys S :=
  sInf {U : Subsys S | ∀ ⦃A⦄ ⦃x : S A⦄, P x → U.has x}

variable {S} {P Q : ∀ {A}, S A → Prop}

theorem span_has {x : S A} (hx : P x) : (S.span P).has x := fun _ h => h hx

theorem span_le {U : Subsys S} :
    S.span P ≤ U ↔ ∀ ⦃A⦄ ⦃x : S A⦄, P x → U.has x :=
  ⟨fun h _ _ hx => h (span_has hx), fun h => sInf_le h⟩

theorem span_mono (h : ∀ ⦃A⦄ ⦃x : S A⦄, P x → Q x) :
    S.span P ≤ S.span Q :=
  span_le.mpr fun _ _ hx => span_has (h hx)

theorem generates_iff : S.Generates P ↔ S.span P = ⊤ := by
  constructor
  · intro h
    exact top_unique (fun _ _ _ => h _ (fun _ _ hx => span_has hx) _)
  · intro h U hU A x
    have le : (⊤ : Subsys S) ≤ U := h ▸ span_le.mpr hU
    exact le (Subsys.top_has _)

end

namespace Embedding

variable {S : LMS C} {T : LMS C b} (e : S.Embedding T)

theorem map_proj (h : A.Same B) (z : S h.sum) :
    e (S.proj h z) = T.proj h (e z) :=
  (S.proj_naturality T h h e.toFun e.toFun e.toFun e.map_sup (e.map_sum h) z).symm

theorem map_rest (h : A.Same B) (z : S h.sum) :
    e (S.rest h z) = T.rest h (e z) :=
  (S.rest_naturality T h h e.toFun e.toFun e.toFun e.map_inf (e.map_sum h) z).symm

def comap (U : Subsys T) : Subsys S where
  has x := U.has (e x)
  zero A := by rw [map_zero]; exact U.zero A
  act hx i := by rw [map_act]; exact U.act hx i
  shift hx t := by rw [map_shift]; exact U.shift hx t
  sum hx hy h := by rw [map_sum]; exact U.sum hx hy h
  mul hx hy := by rw [map_mul]; exact U.mul hx hy
  sup hx hy := by rw [map_sup]; exact U.sup hx hy
  inf hx hy := by rw [map_inf]; exact U.inf hx hy
  proj h _ hx := by rw [map_proj]; exact U.proj h hx
  rest h _ hx := by rw [map_rest]; exact U.rest h hx
  closed A := (U.closed A).preimage (e.continuous A)

def map (U : Subsys S) : Subsys T where
  has y := ∃ x, U.has x ∧ e x = y
  zero A := ⟨_, U.zero A, e.map_zero A⟩
  act := by rintro _ _ _ ⟨_, hx, rfl⟩ i; exact ⟨_, U.act hx i, e.map_act ..⟩
  shift := by rintro _ _ ⟨_, hx, rfl⟩ t; exact ⟨_, U.shift hx t, e.map_shift ..⟩
  sum := by
    rintro _ _ _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ h
    exact ⟨_, U.sum hx hy h, e.map_sum ..⟩
  mul := by rintro _ _ _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩; exact ⟨_, U.mul hx hy, e.map_mul ..⟩
  sup := by rintro _ _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩; exact ⟨_, U.sup hx hy, e.map_sup ..⟩
  inf := by rintro _ _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩; exact ⟨_, U.inf hx hy, e.map_inf ..⟩
  proj := by rintro _ _ h _ ⟨_, hx, rfl⟩; exact ⟨_, U.proj h hx, e.map_proj ..⟩
  rest := by rintro _ _ h _ ⟨_, hx, rfl⟩; exact ⟨_, U.rest h hx, e.map_rest ..⟩
  closed A := (e.isometry A).isClosedEmbedding.isClosedMap _ (U.closed A)

theorem map_le_iff_le_comap {U V} : e.map U ≤ V ↔ U ≤ e.comap V := by
  refine ⟨fun h _ _ hx => h ⟨_, hx, rfl⟩, ?_⟩
  rintro h _ _ ⟨_, hx, rfl⟩
  exact h hx

@[simp] theorem comap_map (U) : e.comap (e.map U) = U := by
  ext A x
  refine ⟨?_, fun hx => ⟨_, hx, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  exact e.injective _ h ▸ hy

theorem map_span (P : ∀ {A}, S A → Prop) :
    e.map (S.span P) = T.span (fun y => ∃ x, P x ∧ e x = y) := by
  refine eq_of_forall_ge_iff fun V => ?_
  rw [map_le_iff_le_comap, span_le, span_le]
  refine ⟨?_, fun h _ _ hx => h ⟨_, hx, rfl⟩⟩
  rintro h _ _ ⟨_, hx, rfl⟩
  exact h hx

def range : Subsys T := e.map ⊤

theorem range_has {y : T A} : e.range.has y ↔ ∃ x, e x = y := by
  simp [range, map]

def equalizer (f : S.Embedding T) : Subsys S where
  has x := e x = f x
  zero A := by rw [map_zero, map_zero]
  act hx _ := by rw [map_act, map_act, hx]
  shift hx _ := by rw [map_shift, map_shift, hx]
  sum hx hy _ := by rw [map_sum, map_sum, hx, hy]
  mul hx hy := by rw [map_mul, map_mul, hx, hy]
  sup hx hy := by rw [map_sup, map_sup, hx, hy]
  inf hx hy := by rw [map_inf, map_inf, hx, hy]
  proj _ _ hx := by rw [map_proj, map_proj, hx]
  rest _ _ hx := by rw [map_rest, map_rest, hx]
  closed A := isClosed_eq (e.continuous A) (f.continuous A)

theorem ext_of_generates {P : ∀ {A}, S A → Prop} (gen : S.Generates P)
    {e f : S.Embedding T} (h : ∀ ⦃A⦄ ⦃x : S A⦄, P x → e x = f x) : e = f := by
  ext A x
  exact gen (e.equalizer f) h x

end Embedding
end OAI.NumberTheory.Langlands.LMS
