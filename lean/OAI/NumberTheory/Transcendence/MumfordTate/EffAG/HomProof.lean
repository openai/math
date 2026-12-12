module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsAP
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Effective search over morphisms

Enumerate Hom sets by candidate graphs. A formula defines a relation
on local point fibers via the frames. Being an actual homomorphism
graph amounts to this relation defining a function:

* it automatically respects base change of local rings;
* a natural transformation comes from an actual morphism,
  by the local Yoneda theorem.

Thus this is a positive test. Since every hom has definable graph,
we get enumeration.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

open AGFrame

namespace Symbolic

/-! ## Additional symbolic tools -/

def EverySp (R : Type) [CommRing R]
    (p : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], (Sp R).pt A → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (s : (Sp R).pt A), p s

@[scoped effect] lemma semiEverySp :
    Can (ER R, ALL p, (LOCALMODEL R A ρ G, kS G (@p A _ _ (Sp.pt ρ))) ⟶ₑ
      semi (EverySp R p)) := by
  eff_intro' R p
  eff_semi_via Every R (fun _ _ _ ρ => p (Sp.pt ρ))
  · eff
  · simp only [Every,EverySp]
    exact ⟨fun h _ _ _ s => by rw [← Sp.pt_toRingHom s]; apply h,
      fun h _ _ _ _ => h _⟩

section
variable {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
  {X Y : SchFT R} [AGFrame X] [AGFrame Y]

lemma graph_fiber (f : X ⟶ Y) (s : (Sp R).pt A) (a) :
    graph f s.toRingHom a ↔ ∃ x : X.pt s,
      names (a ∘ Sum.inl) x.1 ∧ names (a ∘ Sum.inr) (f.pt x).1 := by
  simp [graph,pt_val,and_left_comm]

end


lemma introHom :
    Can (ER R, ESCH R X, SCH R Y, getE (arity Y) ⟶ₑ ALL f : X ⟶ Y,
      (SYMBOLICPT R X A ρ G x _h, kNames G Y (f.hom.pt x)) ⟶ₑ getE f) := by
  eff_intro' R X Y f
  eff_change mapData X Y f.hom
  eff_apply introMapData <;> eff

/-- Compute a hom if we can test its action on fibers. -/
lemma introHomGraph :
    Can (ER R, ESCH R X Y, ALL f : X ⟶ Y,
      (LOCALMODEL R A ρ G, ALL (x : X.pt (Sp.pt ρ)) (y : Y.pt (Sp.pt ρ)),
        kPt G X x.1 ⟶ₑ kPt G Y y.1 ⟶ₑ kP G (f.pt x = y)) ⟶ₑ
      getE f) := by
  eff_intro' R X Y f
  eff_symbolic
  eff_intro' A ρ G a
  eff_kvia ∃ x : X.pt (Sp.pt ρ), ∃ y, f.pt x = y ∧
    names (a ∘ Sum.inl) x.1 ∧ names (a ∘ Sum.inr) y.1
  · eff
  · simp only [exists_eq_left']
    simpa only [Sp.toRingHom_pt] using (graph_fiber f (Sp.pt ρ) a).symm

end Symbolic

open Symbolic PP

namespace SchProof


/-! ## Morphism certificate -/

section
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [IsLocalRing A] [IsLocalRing B]

/-- A candidate graph relation induces a point relation. -/
def candidate (X Y : SchFT R) [AGFrame X] [AGFrame Y]
    (e : Expr R (Vars X ⊕ Vars Y))
    {s : (Sp R).pt A} (x : X.pt s) (y : Y.pt s) : Prop :=
  ∃ a, holds e s.toRingHom a ∧ names (a ∘ Sum.inl) x.1 ∧ names (a ∘ Sum.inr) y.1

variable (X Y : SchFT R) [AGFrame X] [AGFrame Y]
  (e : Expr R (Vars X ⊕ Vars Y))

def realizedBy (f : X ⟶ Y) : Prop :=
  EverySp R fun _ _ _ s => ∀ (x : X.pt s) (y : Y.pt s),
    f.pt x = y ↔ candidate X Y e x y

def valid : Prop :=
  EverySp R fun _ _ _ s => ∀ x : X.pt s,
    (∃ y, candidate X Y e x y) ∧
    ∀ y z, candidate X Y e x y → candidate X Y e x z → y = z

lemma valid_of_realized {f : X ⟶ Y} (h : realizedBy X Y e f) :
    valid X Y e := by
  intro _ _ _ s x
  simp only [← h s]
  exact ⟨⟨_,rfl⟩,fun _ _ e g => e.symm.trans g⟩


variable [IsNoetherianRing R]

lemma exists_realizedBy (f : X ⟶ Y) : ∃ e, realizedBy X Y e f := by
  obtain ⟨e,h⟩ := definable_graph f
  use e
  intro A _ _ s x y
  simp only [candidate,h s.toRingHom,graph_fiber]
  constructor
  · rintro rfl
    obtain ⟨a,ha⟩ := exists_name x.1
    obtain ⟨b,hb⟩ := exists_name (f.pt x).1
    refine ⟨Sum.elim a b, ?_⟩
    rw [Sum.elim_comp_inl,Sum.elim_comp_inr]
    exact ⟨⟨x,ha,hb⟩,ha,hb⟩
  · rintro ⟨_,⟨z,hz,hg⟩,hx,hy⟩
    rw [uniqueNamed hx hz,uniqueNamed hg hy]

lemma candidate_map {s : (Sp R).pt A} {x : X.pt s} {y : Y.pt s}
    (h : candidate X Y e x y) (ψ : A →+* B) :
    candidate X Y e (x.map ψ) (y.map ψ) := by
  obtain ⟨a,h,hx,hy⟩ := h
  exact ⟨ψ ∘ a, by rw [Sp.toRingHom_map]; exact h.map ψ,
    names_map hx ψ, names_map hy ψ⟩

lemma realize (h : valid X Y e) : ∃ f, realizedBy X Y e f := by
  obtain ⟨f,hf⟩ := exists_hom_of_localPt (fun {A} _ _ {s} x => (h s x).1.choose) (by
    intro _ _ _ _ _ _ s x ψ
    exact (h _ _).2 _ _ (h _ (x.map ψ)).1.choose_spec
      (candidate_map X Y e (h _ x).1.choose_spec ψ))
  use f
  intro _ _ _ s x y
  have hx : candidate X Y e x (f.pt x) := by rw [hf x]; exact (h _ x).1.choose_spec
  exact ⟨by rintro rfl; exact hx,(h _ x).2 _ _ hx⟩


end

@[local effect] lemma symbCandidate :
    Can (SL D A δ G, RR R, ESCH R X Y, INPUT e,
      ALL (s : (Sp R).pt A) (x : X.pt s) (y : Y.pt s),
        kSp G s ⟶ₑ kPt G X x.1 ⟶ₑ kPt G Y y.1 ⟶ₑ
        kP G (candidate X Y e x y)) := by
  unfold candidate; eff

@[local effect] lemma validTest :
    Can (ER R, ESCH R X Y, INPUT e, semi (valid X Y e)) := by
  unfold valid; eff

@[scoped effect] lemma homs : GoalOf @SchAPI.homs := by
  eff_intro' R X Y
  eff_enum_rel fun e : {e // valid X Y e} => realizedBy X Y e.1
  · exact fun e => realize X Y e.1 e.2
  · intro f
    obtain ⟨e,h⟩ := exists_realizedBy X Y f
    exact ⟨⟨e,valid_of_realized X Y e h⟩,h⟩
  · eff
  · eff_intro e f h
    eff_apply introHomGraph
    · eff
    · eff
    · eff
    · eff_intro' A ρ G x y
      rw [h _ x y]
      eff


/-! ## Other Hom operations -/

@[scoped effect] lemma compose : GoalOf @SchAPI.comp := by
  eff_intro' R X Y Z f g
  eff_apply introHom
  · eff
  · eff
  · eff
  · simp only [comp_hom, Scheme.pt.pt_comp]; eff

lemma mapComp : GoalOf @SchAPI.mapComp := by
  eff_intro' R S T X Y Z u f g h
  eff_apply introMapData
  · eff
  · eff
  · eff
  eff_intro' A ρ G x _
  rw [Scheme.pt.pt_comp]
  eff_have : kSp G (Y.π.pt (f.pt x))
  · rw [← Scheme.pt.pt_comp,h,Scheme.pt.pt_comp]; eff
  eff

lemma mapEq : GoalOf @SchAPI.mapEq := by
  eff_intro' R S X Y f g h
  eff_semi_via EverySp R (fun _ _ _ s => ∀ x : X.pt s, f.pt x.1 = g.pt x.1)
  · eff_apply semiEverySp
    · eff
    eff_intro' A ρ G
    eff_apply pointForall
    · eff
    · eff
    eff_intro x a _
    -- positive condition
    eff_apply posS
    eff_apply pointEq
    · rw [← Scheme.pt.pt_comp,h, Scheme.pt.pt_comp]
    all_goals eff
  · exact ⟨fun h => Scheme.Hom.ext_local_pt _ _ (fun x => h _ ⟨x,rfl⟩),
      by rintro rfl; intro _ _ _ _ _; rfl⟩

@[scoped effect] lemma eqHom : GoalOf @SchAPI.eqHom := by
  eff_intro' R X Y f g
  eff_apply mapEq
  · simp
  all_goals eff

@[scoped effect] lemma eqTest : GoalOf @SchAPI.eq := by
  eff_intro' R X Y f g
  eff_semi_via f.hom = g.hom
  · eff
  · exact ⟨Hom.ext, congrArg _⟩


@[scoped effect] lemma isIsoHom [CatAPI] : GoalOf @SchAPI.isIsoHom := by
  eff_intro' R X Y f
  eff_semi_via IsIso f
  · eff
  · exact ⟨fun _ => inferInstance,fun _ => isIso_of_hom f⟩

@[scoped effect] lemma terminal : GoalOf @SchAPI.terminal := by
  eff_intro' R X
  eff_apply introHom <;> eff

end SchProof
end OAI.NumberTheory.Transcendence.Effective
