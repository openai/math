module
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

/-- The generic pullbacks after a split. -/
theorem split_after {I J : Obj.{3}} (p : IPred I) {M : ∀ {K : Obj.{3}}, (K → I) → Prop}
    (l : ∀ {K : Obj.{3}} (r : K → ISub p), IsInternal r → M (fun k => ival (r k)))
    (r : ∀ {K : Obj.{3}} (r : K → ISub (otherSide p)), IsInternal r → M (fun k => ival (r k)))
    {f : J → I} (hf : IsInternal f) :
    ∃ q : IPred J, M (fun k : ISub q => f (ival k)) ∧
                    M (fun k : ISub (otherSide q) => f (ival k)) := by
  obtain ⟨f,rfl⟩ := hf
  refine ⟨icomp p f,?_,?_⟩
  · obtain ⟨v,e⟩ : ∃ v : ISub (icomp p f) ⟶ᵢ ISub p, ∀ j, ival (v j) = f (ival j) := by
      standardize; exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
    rw [←funext e]
    exact l _ (by rich)
  · obtain ⟨v,e⟩ : ∃ v : ISub (otherSide (icomp p f)) ⟶ᵢ ISub (otherSide p),
        ∀ j, ival (v j) = f (ival j) := by
      standardize; exact ⟨fun j => ⟨_,j.property⟩,fun _ => rfl⟩
    rw [←funext e]
    exact r _ (by rich)

/-- Rich function spaces over an internal index. -/
def RSpace.tuple (U : RSpace.{v}) : RSpace where
  carrier := Σ D : Obj.{u}, D → U.carrier
  live x := Petit (fun i => (x i).1) ∧
    ∀ {J : Obj.{3}} (r : J → _) (_ : IsInternal r) (k : ∀ j, (x (r j)).1),
      Petit k → U.live (fun j => (x (r j)).2 (k j))
  pull f h hf := ⟨h.1.pull f hf, fun _ hr => h.2 _ (IsInternal.comp hf hr)⟩
  split p x l r := by
    refine ⟨Petit.split p l.1 r.1, ?_⟩
    intro J f hf k hk
    obtain ⟨q,a,b⟩ := split_after (M := fun g =>
      ∀ k : ∀ j, (x (g j)).1, Petit k → U.live (fun j => (x (g j)).2 (k j))) p l.2 r.2 hf
    exact U.split q (a _ (hk.pull _)) (b _ (hk.pull _))

instance {D : Obj} {α : D → Type v} {U : RSpace} [∀ k, RLaw (α k) U] :
    RLaw (∀ k, α k) U.tuple := ⟨fun x => ⟨D,fun k => RLaw.mark (x k)⟩⟩

variable {I : Obj.{3}} {D : I → Obj} {α : ∀ i, D i → Type v}
    {S : Space} [∀ i k, Law (α i k) S] {U : RSpace} [∀ i k, RLaw (α i k) U]
    {x : ∀ i k, α i k}

@[rich] theorem Richly.tuple (hd : Petit D)
    (h : ∀ (J : Obj.{3}) (r : J → I), IsInternal r → ∀ k : ∀ j, D (r j),
       Petit k → Richly (fun j => x (r j) (k j))) :
    Richly (fun i k => x i k) := by
  refine ⟨?_, hd, fun _ hr _ hk => (h _ _ hr _ hk).live⟩
  legal_intro P r hr k hk
  exact plot_iff_legal.mpr (h _ _ hr.internal k (by rich)).legal

theorem Richly.petit_index (hx : Richly x) : Petit D := hx.live.1

@[rich 300] theorem Richly.eval (hx : Richly x) {k} (hk : Petit k) :
    Richly (fun i => x i (k i)) :=
  ⟨by rich,hx.live.2 (fun i => i) (by rich) _ hk⟩

example (h : Richly x) {k} (hk : Petit k) :
    Richly (fun i => x i (k i)) := by rich

example (h : Richly x) {E : I → Obj} (hd : Petit D) (he : Petit E)
    (f : ∀ i, E i → D i) (hf : Petit f) :
    Richly (fun i k => x i (f i k)) := by rich

end OAI.NumberTheory.RankCircuits.NSA
