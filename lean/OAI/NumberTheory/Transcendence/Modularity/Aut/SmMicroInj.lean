module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmPi

/-! # Intertwiners injective on given finitely generated submodules
-/

@[expose] public section
noncomputable section

namespace Rep


variable {R G : Type*} [CommRing R] [Group G]

/-- For every finitely generated submodule, a global intertwiner
injective there. -/
def MicroInj (V : Rep R G) (W : Rep R G) : Prop :=
  ∀ (L : Submodule R V), Module.Finite R L → ∃ f : V.Hom' W, Set.InjOn f L

variable {V : Rep R G} {W : Rep R G} {X : Rep R G}

lemma microInj_of_injective (f : V.Hom' W) (hf : Function.Injective f) :
    V.MicroInj W := fun _ _ => ⟨f,hf.injOn⟩

lemma IsEquiv.microInj : V.IsEquiv W → V.MicroInj W :=
  fun ⟨f⟩ => microInj_of_injective f.toIntertwiningMap f.injective

lemma MicroInj.trans (h : V.MicroInj W) (k : W.MicroInj X) : V.MicroInj X := by
  intro L hL
  obtain ⟨f,hf⟩ := h L hL
  obtain ⟨g,hg⟩ := k (L.map f.toLinearMap) inferInstance
  exact ⟨g.comp f,hg.comp hf (fun _ hx => ⟨_,hx,rfl⟩)⟩

lemma MicroInj.exists_injective (h : V.MicroInj W) [Module.Finite R V] :
    ∃ f : V.Hom' W, Function.Injective f := by
  obtain ⟨f,hf⟩ := h ⊤ inferInstance
  exact ⟨f, fun _ _ => hf Submodule.mem_top Submodule.mem_top⟩

lemma MicroInj.pi {ι : Type*} {σ : ι → Rep R G} {τ : ι → Rep R G}
    (h : ∀ i, (σ i).MicroInj (τ i)) :
    (pi σ).MicroInj (pi τ) := by
  intro L hL
  choose f hf using (fun i => h i (L.map (piProj σ i).toLinearMap) inferInstance)
  exact ⟨piMap f, fun _ hx _ hy e => funext fun i =>
    hf i ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ (congrFun e i)⟩

end Rep
