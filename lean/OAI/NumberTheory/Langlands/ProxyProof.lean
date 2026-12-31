module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Dart
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Walk proxy proof -/

public section

namespace OAI.NumberTheory.Langlands.BUP

open DG _root_.CategoryTheory

variable {I : Type} {U : UFrame I}
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {A B D : DGCat.{0}} {f : A ⟶ B} {g : B ⟶ D}
  {a : A ⟶ K.cat} {b : B ⟶ K.cat}
  {r : ℝ} {μ : ∀ i, (C i).Obj → ℂ}

lemma RecallsAt.equal_iso {χ : A.Obj → ℂ} (h : K.RecallsAt a.obj r μ χ)
    {X Y} (e : X ≅ Y) : χ X = χ Y := by
  obtain ⟨ν,c,_,p⟩ := h.priced
  rw [← p, ← p, c.iso (a.h.mapIso e)]

lemma RecallsAt.prev {χ : D.Obj → ℂ} (h : K.RecallsAt b.obj r μ (χ ∘ g.obj))
    (eq : f ≫ b = a) (p : ∀ {X Y} (_ : X ≅ Y), χ X = χ Y) :
    K.RecallsAt a.obj r μ (χ ∘ (f ≫ g).obj) := by
  subst a
  obtain ⟨ν,c,t,k⟩ := h.priced
  refine ⟨?_,ν,c,t,?_⟩
  · intro X
    obtain ⟨l,⟨i⟩⟩ := h.reaches (f.obj X)
    exact ⟨l, ⟨i ≪≫ (DMap.objComp f b X).symm⟩⟩
  · intro X
    rw [c.iso (DMap.objComp f b X), k]
    exact (p (DMap.objComp f g X)).symm

end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}

variable [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Desk W]
  [Theme.GrowLaw] [CableKit] [BareLaw]
  {c : Census}

theorem Bias.proxy (h : Bias W c) : Proxy W c where
  cut := by
    intro P _ _ _ _ G₀ G _ E t
    have E₀ := t.brief E
    have duty := E.viable.duty
    have g {I : Type} (U : UFrame I) :
        (P.seat.years I).Ground (U := U) ⊤ (P.seat.dials I) P.degree (P.patch I) G₀ P.face :=
      ⟨(duty.dawn U).sunrise ⊤,E₀.ne,E₀.sub⟩
    have cut := h.cut E t
    constructor
    · intro I U i hi
      exact ⟨_, ((duty.dawn U).sunrise ⊤).landing E.sub hi.in_time 0,rfl⟩
    · intro mode I U i hi
      unfold Pulp.rankProxy
      rw [((g U).tracks (bareLaw _ mode).toBasicLaw).id hi, CategoryTheory.Category.id_comp]
    · intro mode I J U V b w far i j hi hj le
      have q := cut.rank mode far hj
      have law := (bareLaw W.bg.N.op mode).toBasicLaw
      have x := ((g U).passport law hi (t.fits hj) le).comp q.passport
      rw [one_mul] at x
      exact ⟨⟨inferInstanceAs (Finite ↥G₀),_,law.base.bench ((g U).grown hi)⟩,
        q.right,x,q.admits,q.nominal⟩
    · intro I J U V b w far i j hi hj le mode μ χ ok
      exact (cut.credit far hj ok).prev
        ((duty.finale far).before (bareLaw ..) E₀.ne hi (t.fits hj) le)
        (fun e => ok.equal_iso e)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
