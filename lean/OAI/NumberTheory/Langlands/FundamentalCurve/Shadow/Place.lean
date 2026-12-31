module

public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Injections preserving colors
For Paper 2, construction fc:stack:chart.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

/-- Injections respecting labels. Use `Place c c` as a monoid.
For records with token pullback `f`, use `Place (f ∘ c) c'`. -/
structure Place {I J T : Type*} (src : I → T) (dst : J → T) where
  emb : I ↪ J
  keeps (i : I) : dst (emb i) = src i

namespace Place

variable {I J K T : Type*} {a : I → T} {b : J → T} {c : K → T}

instance : FunLike (Place a b) I J where
  coe p := p.emb
  coe_injective := by
    rintro ⟨f,hf⟩ ⟨g,hg⟩ h
    have hfg : f = g := DFunLike.coe_injective h
    cases hfg
    rfl

@[ext]
theorem ext {p q : Place a b} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext _ _ h

@[simp]
theorem emb_apply (p : Place a b) (i : I) : p.emb i = p i := rfl

@[simp]
theorem mk_apply (e : I ↪ J) (h : ∀ i, b (e i) = a i) (i : I) :
    Place.mk e h i = e i := rfl

theorem injective (p : Place a b) : Function.Injective p :=
  p.emb.injective

theorem label (p : Place a b) (i : I) : b (p i) = a i :=
  p.keeps i

/-- Relabel along any function. -/
def relabel {S : Type*} (f : T → S) (p : Place a b) : Place (f ∘ a) (f ∘ b) :=
  ⟨p.emb, fun i => congrArg f (p.label i)⟩

@[simp]
theorem relabel_apply {S : Type*} (f : T → S) (p : Place a b) (i : I) :
    p.relabel f i = p i := rfl

/-- Composition of injections. -/
def comp (q : Place b c) (p : Place a b) : Place a c :=
  ⟨p.emb.trans q.emb, fun i => (q.label (p i)).trans (p.label i)⟩

@[simp]
theorem comp_apply (q : Place b c) (p : Place a b) (i : I) :
    q.comp p i = q (p i) := rfl

instance : Monoid (Place a a) where
  one := ⟨Function.Embedding.refl _, fun _ => rfl⟩
  mul := comp
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp]
theorem one_apply (i : I) : (1 : Place a a) i = i := rfl

@[simp]
theorem mul_apply (p q : Place a a) (i : I) : (p * q) i = p (q i) := rfl

end Place

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
