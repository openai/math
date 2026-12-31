module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Field

/-!
# Lift independence for the field flow

For an individual time, action on the partial quotient stack via
any lifting motion agrees up to canonical isomorphism; here explicit
on presentations. On coefficients and on invariants see separately
the flow results.

Also, for interpreting the relative action quotient: explicit
fibered-in-groupoids property over the base site.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

open CategoryTheory Context

variable {k : Type} [CommRing k] {Z T K : Type} [Group Z] [Group T] [Group K]
         (F : Frame k Z) (ψ : T × K →* Z)

/-- Action by lifting motion: shift label, conjugate tag. -/
abbrev offset (z : T × K) :
    DisplayMap (F.partialCover ψ).quot (F.partialCover ψ).quot :=
  (F.partialAct ψ).map (F.partialAct ψ) (MulAut.conj z.2).toMonoidHom ((F.unaryAct ψ).hom z) (by
    intro g X x
    change ((F.unaryAct ψ).hom (1,z.2 * g * z.2⁻¹)).app _ _
      = ((F.unaryAct ψ).hom z).app _ (((F.unaryAct ψ).hom (1,g)).app _ x)
    rw [← (F.unaryAct ψ).mul, ← (F.unaryAct ψ).mul]
    rw [show (1,z.2 * g * z.2⁻¹) * z = z * (1,g) by ext <;> simp [mul_assoc]])

variable (z : T × K) (X : (F.partialCover ψ).quot.Test)

def offsetLeg :
    (F.running ψ z.1).obj X ⟶ (F.offset ψ z).obj X :=
  (F.partialAct ψ).arr z.2 (𝟙 _) (by
    change (F.space true (free Z 1)).Matches (𝟙 ((F.partialAct ψ).proj.obj X))
      (((F.unaryAct ψ).hom (1,z.2)).app _
        (((F.unaryAct ψ).hom (z.1,1)).app _ ((F.partialAct ψ).label X))) _
    rw [← (F.unaryAct ψ).mul, show (1,z.2) * (z.1,1) = z by ext <;> simp]
    exact (F.space true (free Z 1)).matches_refl _)


theorem offsetLeg_iso : IsIso (F.offsetLeg ψ z X) :=
  (F.partialAct ψ).isIso_of_proj _ (inferInstanceAs (IsIso (𝟙 ((F.partialAct ψ).proj.obj X))))

def offsetComparison :
    (F.running ψ z.1).functor ≅ (F.offset ψ z).functor :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ _ (F.offsetLeg_iso ψ z X)) (fun {X Y} f => by
    apply (F.partialAct ψ).hom_ext
    · let g := (F.partialCover ψ).tag f
      change z.2 * g = z.2 * g * z.2⁻¹ * z.2
      simp
    · let a := (F.partialAct ψ).proj.map f
      exact (Category.comp_id a).trans (Category.id_comp a).symm)

/-- Vertical, prescribed tag; these properties characterize it. -/
theorem offset_unique :
    let leg := (F.offsetComparison ψ z).hom.app X
    ∀ f, f = leg ↔ (F.partialCover ψ).tag f = z.2 ∧ (F.partialAct ψ).proj.map f = 𝟙 _ := by
  intro leg f
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · exact fun h => (F.partialAct ψ).hom_ext h.1 h.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k}

/-- Fibered in groupoids over D: existence of lifts and all arrows strongly
Cartesian. Thus for instance arrows over identity are isomorphisms and, by
composition with D's own projection, vertical covers pull back again using
the usual Cartesian arrows over affines. -/
structure DisplayMap.FiberedOver (p : DisplayMap E D) : Prop where
  lifts {Y : E.Test} {A : D.Test} (f : A ⟶ p.obj Y) :
    ∃ (X : E.Test) (e : p.obj X = A) (u : X ⟶ Y), p.map u = eqToHom e ≫ f
  factors {X Y Z : E.Test} (f : X ⟶ Z) (g : Y ⟶ Z) (h : p.obj X ⟶ p.obj Y) :
    h ≫ p.map g = p.map f → ∃! u : X ⟶ Y, p.map u = h ∧ u ≫ g = f

theorem Presentation.fiberedOver (P : Presentation D) : P.proj.FiberedOver where
  lifts {Y X} f :=
    ⟨P.test X (P.map f (P.label Y)), rfl, P.arr f (P.matches_map _ _), (Category.id_comp f).symm⟩
  factors f g h e := by
    have r := (P.matches_comp_iff (P.proj_matches g) h _).mp
      (e.symm ▸ P.proj_matches f)
    exact ⟨P.arr h r, ⟨rfl,P.hom_ext e⟩, fun _ r => P.hom_ext r.1⟩


theorem Presentation.Act.fiberedOver {P : Presentation D} {G : Type} [Group G]
    (A : P.Act G) : A.proj.FiberedOver where
  lifts {Y _} f := by
    obtain ⟨X,e,u,r⟩ := P.fiberedOver.lifts (Y := A.deck.up Y) f
    exact ⟨A.deck.incl.obj X,e,A.deck.incl.map u,r⟩
  factors f g h e := by
    have r := (P.matches_comp_iff (A.matches_tag g) h _).mp (e.symm ▸ A.matches_tag f)
    let z := (A.deck.tag g)⁻¹ * A.deck.tag f
    have s := (A.hom (A.deck.tag g)⁻¹).resp _ _ _ r
    rw [← A.mul, ← A.mul, inv_mul_cancel, A.one] at s
    refine ⟨A.arr z h s, ⟨rfl, A.hom_ext ?_ e⟩, ?_⟩
    · exact mul_inv_cancel_left _ _
    · rintro u ⟨eu,rfl⟩
      exact A.hom_ext (inv_mul_cancel_left _ _).symm eu

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
