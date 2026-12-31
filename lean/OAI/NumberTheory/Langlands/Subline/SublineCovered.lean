module

public import OAI.NumberTheory.Langlands.Subline
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # A subline covering trick -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Subline

variable {R ι M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Covered (f : M →ₗ[R] (ι → R)) (a : Subline R (ι → R)) (b : Subline R M) : Prop :=
  a.sub ≤ b.sub.map f

variable [Finite ι]

lemma surj_of_covered (f : M →ₗ[R] (ι → R)) (h : ∀ a, ∃ b, Covered f a b) :
    Function.Surjective f := by
  classical
  let := Fintype.ofFinite ι
  let e := Pi.basisFun R ι
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  let g := LinearMap.toSpanSingleton R _ (e i)
  have hg : LeftSplit g :=
    ⟨e.coord i,fun x => by change e.coord i (x • e i) = x; simp⟩
  obtain ⟨b,hb⟩ := h (range (HasRank.self R) hg)
  obtain ⟨x,-,hx⟩ := hb ⟨1,one_smul R (e i)⟩
  exact ⟨x,hx⟩


lemma chart_of_covered (f : M →ₗ[R] (ι → R)) (h : ∀ a, ∃ b, Covered f a b)
    (hr : HasRank R M (Nat.card ι)) (n : Subline R M) :
    ∃ l, ∀ a b, Covered f a b → (a = l ↔ b = n) := by
  have surj := surj_of_covered f h
  have inj := hr.injective_of_surjective (HasRank.pi ..) surj
  let e := LinearEquiv.ofBijective f ⟨inj,surj⟩
  have sp : LeftSplit f := ⟨e.symm.toLinearMap,e.symm_apply_apply⟩
  refine ⟨range n.rank (sp.comp n.split),fun a b c => ⟨?_,?_⟩⟩
  · rintro rfl
    symm; apply n.unique; intro x hx
    obtain ⟨y,hy,eq⟩ := c ⟨⟨x,hx⟩,rfl⟩
    rwa [← show y = x from inj eq]
  · rintro rfl
    apply a.unique
    intro x hx
    obtain ⟨y,hy,e⟩ := c hx
    exact ⟨⟨y,hy⟩,e⟩

end OAI.NumberTheory.Langlands.Subline
