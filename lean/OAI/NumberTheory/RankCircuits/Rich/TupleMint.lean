module
public import OAI.NumberTheory.RankCircuits.Rich.Supply

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Extend

private theorem route {I J T : Obj} {D : I → Obj} (h : IsInternal D)
    (r : J ⟶ᵢ I) (g : IsInternal (fun j => D (r j)))
    (t : Extend (fun j => D (r j)) ⟶ᵢ T) (x : T) :
    ∃ s : J ⟶ᵢ (Extend D ⟶ᵢ T), ∀ j k, s j (h.pair (r j) k) = t (g.pair j k) := by
  obtain ⟨D,rfl⟩ := h
  revert x
  standardize; intro x
  classical
  refine ⟨fun j p => if e : p.1 = r j then t ⟨j, e ▸ p.2⟩ else x, ?_⟩
  intro j k
  simp

variable {I : Obj} {α : I → Type v} {S : Space} [∀ i, Law (α i) S]
    {U : RSpace} [∀ i, RLaw (α i) U]

theorem Minted.maker (T : Obj.{3}) (ne : Nonempty T)
    (get : ∀ i, T → α i)
    (base : ∀ i (x : α i), Richly (fun _ : Probe.solo => x))
    (rich : ∀ {J : Obj.{3}} (r : J → I), IsInternal r → ∀ t : J → T, IsInternal t →
      Richly (fun j => get (r j) (t j)))
    (lift : ∀ {J : Obj.{3}} (r : J → I) (x : ∀ j, α (r j)),
      IsInternal r → Richly x → ∃ t : J → T, IsInternal t ∧ x = fun j => get (r j) (t j)) :
    Minted α := by
  refine ⟨⟨T,ne,get,fun r t hr => rich r hr t,?_⟩,lift⟩
  intro i x
  obtain ⟨t,_,e⟩ := lift (fun _ => i) _ (by is_internal) (base i x)
  exact ⟨_,(congrFun e (std .unit)).symm⟩

private theorem tupAux {I : Probe} {α : I → Type v} [∀ i, Law (α i) S] [∀ i, RLaw (α i) U]
    {D : I → Obj.{0}} [∀ i, Testable (D i)] (a : Minted α) (l : Legal D)
    (base : ∀ i (J : Obj.{3}) (x : J → α i), Petit x → Richly x) :
    Minted (fun i => {x : D i → α i // Legal x}) := by
  obtain ⟨a⟩ := a
  have d := l.internal
  refine Minted.maker (Extend D ⟶ᵢ a.T) ⟨iconst _ a.ne.some⟩
    (fun i t => ⟨fun k => a.get i (t (d.pair i k)), ?_⟩) ?_ ?_ ?_
  · have : IsInternal (fun k => d.pair i k) := d.pair_internal (by rich) (by rich)
    rich [a.legal_get]
  · rintro i ⟨x,lx⟩
    apply Richly.subtype
    apply Richly.tuple (by rich)
    intro J _ _ k _
    exact base _ _ _ (by rich)
  · have pair_int (J : Obj.{3}) (r : J → _) := @IsInternal.pair_internal _ _ d J r
    rich
  · intro J r x hr hx
    obtain ⟨r,rfl⟩ := hr
    have g : IsInternal (fun j => D (r j)) := by rich
    have hk : Petit g.slot := by rich [g.boxed_slot,g.index_internal]
    have hh := (hx.subtype_val.pull _ g.index_internal).eval hk
    obtain ⟨t,⟨t,rfl⟩,e⟩ := a.lift _ _ (by rich [g.index_internal]) hh
    obtain ⟨s,es⟩ := route d r g t a.ne.some
    refine ⟨s,by rich,funext fun j => Subtype.ext (funext fun k => ?_)⟩
    dsimp only
    rw [es]
    have u := (g.forall_slot
      (fun j k => (x j).1 k = a.get (r j) (t (g.pair j k))))
    exact u.mpr (fun p => by rw [g.pair_slot]; exact congrFun e p) j k

/-- Minting legal tuples. The token is now a function-token (see tupAux
where we tag the position by the family index). Here's why we can encode
even an enormous rich family of tuples at once: tuple arity is testable,
so the universal tuple-index used in flattening is petit; thus flattening
gives a rich family. Encode by hypothesis; re-package into function-tokens. -/
theorem Minted.tuples [Testable I]
    (a : Minted α) (D : I → Obj.{0}) [∀ i, Testable (D i)] (l : Legal D)
    (base : ∀ i (J : Obj.{3}) (x : J → α i), Petit x → Richly x) :
    Minted (fun i => {x : D i → α i // Legal x}) :=
  Minted.of_probe fun _ r => tupAux (D := fun j => D (r j)) (a.pull r) (by rich)
    (fun j => base (r j))

end OAI.NumberTheory.RankCircuits.NSA
