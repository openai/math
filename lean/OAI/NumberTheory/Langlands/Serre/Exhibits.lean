module

public import OAI.NumberTheory.Langlands.Serre.Desc

/-!
# Universal property of the Serre quotient

A criterion `Serre.Exhibits S F`, packaging the universal property (exact
functors and natural transformations) in its identity-on-objects, strict
version. Used e.g. for composing quotients.

Test categories for universality are at a third universe; main lemma
`Quo.exhibits` applies at all test universes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

universe u v w z

variable {C : Ac.{u}} [Abel C] {D : Ac.{v}} [Abel D]

structure Exhibits (S : Serre C) (F : AF C D) : Prop where
  objects : Function.Bijective F.obj
  exact : F.Exact
  null : ∀ X, S.null X ↔ IsZeroA (F X)
  factor : ∀ {E : Ac.{w}} [Abel E] (G : AF C E), G.Exact → (∀ X, S.null X → IsZeroA (G X)) →
    ∃ H : AF D E, H.Exact ∧ F.seq H = G
  natural : ∀ {E : Ac.{w}} (G H : AF D E) (a : ∀ X, Mor (G X) (H X)),
    (∀ {X Y} (f : Mor X Y), G.map (F.map f) ≫ₐ a _ = a _ ≫ₐ H.map (F.map f)) →
    ∀ {X Y} (f : Mor X Y), G.map f ≫ₐ a _ = a _ ≫ₐ H.map f

variable {S : Serre C} {F : AF C D}

/-- Strict uniqueness, even not requiring the factor exact. -/
theorem Exhibits.injective (p : Exhibits.{u,v,w} S F) {E : Ac.{w}} {G H : AF D E}
    (h : F.seq G = F.seq H) : G = H := by
  obtain ⟨b, g, ig, mg, ag⟩ := G
  obtain ⟨c, k, ik, mk, ak⟩ := H
  have e : b = c := by
    funext X
    obtain ⟨X,rfl⟩ := p.objects.2 X
    exact congrFun (congrArg AF.obj h) X
  subst c
  have e : @g = @k := by
    funext X Y u
    have e : g u ≫ₐ aid _ = aid _ ≫ₐ k u := by
      refine p.natural ⟨b, g, ig, mg, ag⟩ ⟨b, k, ik, mk, ak⟩ (fun X => aid (b X)) ?_ u
      intro X Y f
      rw [Mor.aid_seq, Mor.seq_aid]
      have L (A B : AF C E) (he : A = B) : HEq (A.map f) (B.map f) := he ▸ .rfl
      exact eq_of_heq (L _ _ h)
    simpa using e
  subst k
  rfl

theorem Quo.exhibits (Q : S.Quo) : Exhibits.{u,u,w} S Q.F where
  objects := ⟨fun _ _ h => h, fun X => ⟨Q.repr X, rfl⟩⟩
  exact := Q.exact
  null := Q.null_iff_isZero
  factor G h hk :=
    ⟨_, Q.desc_exact G (inverts h hk) h, Q.seq_desc ..⟩
  natural G H a ha _ _ f := Q.rightFrac.natural G H a ha f

/-- Cancel the first quotient. -/
theorem Exhibits.cancel (p : Exhibits.{u,v,w} S F) {T : Serre C} {R : Serre D}
    {E : Ac.{z}} [Abel E] {G : AF D E} (e : G.Exact)
    (n : ∀ X, R.null X ↔ IsZeroA (G X))
    (q : Exhibits.{u,z,w} T (F.seq G)) : Exhibits.{v,z,w} R G where
  objects := by
    constructor
    · intro X Y h
      obtain ⟨X,rfl⟩ := p.objects.2 X
      obtain ⟨Y,rfl⟩ := p.objects.2 Y
      exact congrArg _ (q.objects.1 h)
    · intro X
      obtain ⟨X,rfl⟩ := q.objects.2 X
      exact ⟨_, rfl⟩
  exact := e
  null := n
  factor H h hk := by
    obtain ⟨J, hJ, he⟩ := q.factor (F.seq H) (p.exact.seq h)
      fun X hX => hk _ ((n _).mpr ((q.null X).mp hX))
    exact ⟨J, hJ, p.injective he⟩
  natural H J a ha _ _ f :=
    q.natural H J a (fun k => ha (F.map k)) f

end OAI.NumberTheory.Langlands.Serre
