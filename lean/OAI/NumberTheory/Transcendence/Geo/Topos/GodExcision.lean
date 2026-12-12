module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodData
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Excision for Godement cochains

A pushout of sections domains, along one mono, gives a short exact
sequence on Godement cochains. We express the pushout condition pointwise.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

/-- An excision square of sets:
```
 W --a→ Z
 |      |
 b      i
 ↓      ↓
 Y --f→ X
```
The vertical maps are injective and f identifies the complements. -/
structure Excises {W : Type*} {Z : Type*} {Y : Type*} {X : Type*} (a : W → Z) (b : W → Y)
    (i : Z → X) (f : Y → X) : Prop where
  comm w : i (a w) = f (b w)
  mono : Function.Injective i
  mono' : Function.Injective b
  pull z y : i z = f y → ∃ w, a w = z ∧ b w = y
  lifts x : x ∉ Set.range i → ∃! y, f y = x

namespace Excises

variable {W : Type*} {Z : Type*} {Y : Type*} {X : Type*}
  {a : W → Z} {b : W → Y} {i : Z → X} {f : Y → X}

lemma cover (e : Excises a b i f) (x) : x ∈ Set.range i ∨ x ∈ Set.range f :=
  (em _).imp_right fun h => (e.lifts x h).exists

lemma glue (e : Excises a b i f) {T : Sort*}
    (u : Z → T) (v : Y → T) (hu : ∀ w, u (a w) = v (b w)) :
    ∃ t : X → T, (∀ z, t (i z) = u z) ∧ (∀ y, t (f y) = v y) := by
  have h (x : X) : ∃ t, (∀ z, i z = x → t = u z) ∧ (∀ y, f y = x → t = v y) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      refine ⟨u z,fun _ h => congrArg u (e.mono h.symm),fun y h => ?_⟩
      obtain ⟨w,rfl,rfl⟩ := e.pull z y h.symm
      exact hu w
    · obtain ⟨y,_,un⟩ := e.lifts x hx
      exact ⟨v y,fun z h => (hx ⟨z,h⟩).elim,fun _ h => congrArg v (un _ h).symm⟩
  choose t ht kt using h
  exact ⟨t,fun _ => ht _ _ rfl,fun _ => kt _ _ rfl⟩

end Excises

namespace CxSh

variable {S : Site} (A : CxSh S)
  {W : Sh S} {Z : Sh S} {Y : Sh S} {X : Sh S}
  (a : W.Hom Z) (b : W.Hom Y) (i : Z.Hom X) (f : Y.Hom X)
  (h : ∀ p, Excises (a p) (b p) (i p) (f p))
  {n : ℤ}

lemma dataEval_exists (t : ∀ p, X p → A.godData n p) :
    ∃ s, ∀ p x, A.dataEval X p x n s = t p x := by
  obtain ⟨s,e⟩ := (A.dataEval_bijective X n).2 t
  exact ⟨s,fun p x => congrFun (congrFun e p) x⟩

include h

lemma glue_cochains (u : (A.cochains Z).E n) (v : (A.cochains Y).E n)
    (e : (A.god.res a).f n u = (A.god.res b).f n v) :
    ∃ s, (A.god.res i).f n s = u ∧ (A.god.res f).f n s = v := by
  choose t h₁ h₂ using fun p => (h p).glue
    (fun z => A.dataEval Z p z n u) (fun y => A.dataEval Y p y n v)
    (fun w => congrArg (A.dataEval W p w n) e)
  obtain ⟨s,hs⟩ := A.dataEval_exists t
  exact ⟨s,A.dataEval_ext fun p z => (hs p _).trans (h₁ p z),
    A.dataEval_ext fun p y => (hs p _).trans (h₂ p y)⟩

lemma shortExact_excision :
    Cx.ShortExact (Cx.prod.lift (A.god.res i) (A.god.res f))
      (Cx.MV.diff (A.god.res a) (A.god.res b)) where
  inj n _ _ e := by
    refine section_ext fun p x => ?_
    rcases (h p).cover x with ⟨z,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg ((A.god.sectionEval Z p z).f n) (congrArg Cx.prod.fst e)
    · exact congrArg ((A.god.sectionEval Y p y).f n) (congrArg Cx.prod.snd e)
  exact n uv := by
    rw [Cx.MV.diff_f, sub_eq_zero]
    constructor
    · intro e
      obtain ⟨s,hu,hv⟩ := A.glue_cochains a b i f h _ _ e
      exact ⟨s,Cx.prod.ext hu hv⟩
    · rintro ⟨s,rfl⟩
      exact section_ext fun p w => congrArg
        (fun x => (A.god.sectionEval X p x).f n s) ((h p).comm w)
  surj n t := by
    -- Or use res_god_surj (TopSite.Acyclic)
    obtain ⟨v,hv⟩ := A.dataEval_exists (X := Y) (fun p =>
      Function.extend (b p) (fun w => A.dataEval W p w n (-t)) (fun _ => 0))
    have e : (A.god.res b).f n v = -t := A.dataEval_ext fun p w =>
      (hv p (b p w)).trans ((h p).mono'.extend_apply _ _ w)
    exact ⟨Cx.prod.mk 0 v, by simp [e]⟩

lemma cart_excision :
    Cx.IsCart (A.god.res i) (A.god.res f) (A.god.res a) (A.god.res b) :=
  .of_shortExact (A.shortExact_excision a b i f h)

end CxSh
end OAI.NumberTheory.Transcendence
