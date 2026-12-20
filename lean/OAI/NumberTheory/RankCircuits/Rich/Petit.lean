module
public import OAI.NumberTheory.EllipticRank.Oracle.Context
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- Relation holds whenever the pair agrees on some internal test
taking values in a probe. -/
def OnKernel {I : Obj} (R : I → I → Prop) :=
  ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∀ i j, r i = r j → R i j

/-- Family obtained by pullback of a legal family on a probe, up to HEq. -/
structure Petit {I : Obj} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    (x : ∀ i, α i) : Prop where
  legal : Legal x
  small : OnKernel (fun i j => x i ≍ x j)

variable {I : Obj} {R W : I → I → Prop}

theorem OnKernel.mp (h : OnKernel R) (f : ∀ i j, R i j → W i j) : OnKernel W :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,fun _ _ e => f _ _ (h _ _ e)⟩

theorem OnKernel.pull (h : OnKernel R) {J : Obj} {f : J → I} (hf : IsInternal f) :
    OnKernel (fun i j => R (f i) (f j)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨_,r,h⟩ := h
  exact ⟨_,icomp r f,fun _ _ e => h _ _ (by simpa using e)⟩

theorem OnKernel.test {J : Obj} [Testable J] {f : I → J} (hf : IsInternal f) :
    OnKernel (fun i j => f i = f j) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,icomp s f,fun _ _ h => by simpa only [icomp_apply,e] using congrArg r h⟩

theorem OnKernel.all (h : ∀ i j, R i j) : OnKernel R :=
  ⟨.solo, iconst I (std .unit),fun _ _ _ => h _ _⟩

theorem OnKernel.and (h : OnKernel R) (g : OnKernel W) :
    OnKernel (fun i j => R i j ∧ W i j) := by
  obtain ⟨_,r,h⟩ := h
  obtain ⟨_,s,g⟩ := g
  apply (test (f := fun i => ipair (r i) (s i)) (by is_internal)).mp
  intro i j e
  exact ⟨h i j (by simpa using congrArg ifst e),g i j (by simpa using congrArg isnd e)⟩

/-- Compression along a probe. -/
theorem OnKernel.factor (h : OnKernel R) :
    ∃ P : Probe, ∃ u : P ⟶ᵢ I, ∃ r : I ⟶ᵢ P, ∀ i, R (u (r i)) i := by
  obtain ⟨P,r,h⟩ := h
  let t : IPred P := ★(fun p => ∃ i, r i = p)
  obtain ⟨u,v,hv⟩ : ∃ u : ISub t ⟶ᵢ I, ∃ v : I ⟶ᵢ ISub t,
      ∀ i, r (u (v i)) = r i := by
    unfold t
    standardize
    refine ⟨fun p => p.property.choose,fun i => ⟨r i,i,rfl⟩,fun i => ?_⟩
    exact (show ∃ j, r j = r i from ⟨i,rfl⟩).choose_spec
  exact ⟨⟨ISub t,inferInstance⟩,u,v,fun i => h _ _ (hv i)⟩

variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}

theorem Legal.petit [Testable I] (h : Legal x) : Petit x :=
  ⟨h,(OnKernel.test (f := fun i : I => i) (by is_internal)).mp (by rintro i _ rfl; rfl)⟩

theorem Petit.pull (h : Petit x) {J : Obj} (f : J → I) (hf : IsInternal f := by is_internal) :
    Petit (fun j => x (f j)) :=
  ⟨by obtain ⟨_,rfl⟩ := hf; exact legal_fun fun _ _ _ => h.legal.map (by legal),h.small.pull hf⟩

theorem Petit.factor {α : Type u} {S : Space} [Law α S] {x : I → α} (h : Petit x) :
    ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∃ y : P → α, Legal y ∧ x = fun i => y (r i) :=
  let ⟨_,u,r,e⟩ := h.small.factor
  ⟨_,r,_,(h.pull u).legal,funext fun _ => (eq_of_heq (e _)).symm⟩

theorem Petit.internal {J : Obj} {x : I → J} (h : Petit x) : IsInternal x := by
  obtain ⟨_,_,_,l,rfl⟩ := h.factor
  obtain ⟨_,rfl⟩ := l.internal
  is_internal

end OAI.NumberTheory.RankCircuits.NSA
