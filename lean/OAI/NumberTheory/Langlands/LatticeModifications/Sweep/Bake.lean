module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Oven

/-!
# Fueling the oven
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

private lemma change_task {X : Dial} {F G J : Enh X.C X.C} (i : J ≅ F)
    (α : F ⟶ G) (home : Set X.C.Obj) (r : ℝ) :
    GateStock.task home ((underlying _ _).map (i.hom ≫ α)) r =
    GateStock.task home ((underlying _ _).map α) r := by
  rw [Functor.map_comp]
  unfold GateStock.task
  congr 1
  funext z v p
  congr 1
  exact (miss_square (C := X.C.triCat) (u := (((underlying _ _).mapIso i).app v).hom)
    (v := 𝟙 _) _ _ (Category.comp_id _)).symm

open scoped Ac

variable [PricingAPI] {X : Dial} {F G : Enh X.C X.C} {A W : Ac.{0}}
    [Tensor A] [Abel W] [Measured W]
    {S : Performance X.C A} {T : ActionA W A}
    {d : ℕ} {p : Stove S T d} {n : A → ℝ}
    {α : F ⟶ G} {r ε y : ℝ} {home : Set X.C.Obj}

lemma Stove.Test.bake {payroll : Set (X.C.Obj → ℂ)}
    (v : p.Valid n) (test : p.Test r n α ε y home)
    (salary : ∀ χ ∈ payroll, ∀ a, 0 < n a →
      ∀ u, χ ((S.actor a).ob u) = n a • χ u) :
    Oven d α r ε y home payroll := by
  obtain ⟨f,b,lamp,dress,slit⟩ := test
  let L := b.flash S (f.i.hom ≫ α)
  intro a c z u k η m hr ha hc cl q

  have pl : 0 < n b.lamp := lamp.symm ▸ one_pos
  have pd : 0 < n b.dress := dress.symm ▸ hr
  have light : L.Alight q r home := by
    refine ⟨⟨a,c,ha,hc,lamp ▸ v.actor _ pl,dress ▸ v.actor _ pd,cl⟩,
      p.s,v.price,W,_,_,p.H,v.zeroth,?_⟩
    intro u hu x hx
    obtain ⟨w,i,s,g,j,h,e⟩ := slit x hx u hu
    have sight := (b.sight_iff T (g := p.ray f α x w) g v.exact _).mpr e
    exact b.lit (d := d) (ε := ε) (v := X.C.triCat.pack u) S (f.i.hom ≫ α) (p.move x) i s
      (v.pure _ _ _ j) (v.pure _ _ _ h) sight
  constructor
  · intro works
    rw [← change_task f.i]
    exact works.has (L := L) light
  · intro χ wage t
    refine ⟨L,r,light,?_,?_⟩
    · have := salary χ wage _ pl t
      rw [lamp,one_smul] at this
      exact this
    · have := salary χ wage _ pd (G.h.obj t)
      rw [dress] at this
      exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
