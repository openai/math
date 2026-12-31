module

public import OAI.NumberTheory.Langlands.PassCurtain
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Harness rails: multiple choices of action, choice-free transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open _root_.CategoryTheory DG

variable {ι κ μ : Type} {L : Lab ι} {M : Lab κ} {P : Lab μ}

/-- A system of suitable actors (possibly empty). -/
structure Rail (V : L.Venue) (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] where
  host : Performance V.C N → Prop
  staffed ⦃e⦄ : host e → V.Staffed
  festive ⦃e⦄ : host e → V.Festive e

namespace Rail
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {V : L.Venue} {W : M.Venue} {X : P.Venue}
    (a : V.Rail N) (b : W.Rail N) (c : X.Rail N)

def Warm : Prop := ∃ e, a.host e

/-- The calibration subspace we will work with.
One could show in our applications that all host choices have
exactly this curtain (if the identity is a ride). -/
def ribbon : Submodule ℂ (V.C.Obj → ℂ) where
  carrier := {q | ∀ ⦃e⦄, a.host e → q ∈ V.curtain e}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' x y _ h := Submodule.add_mem _ (x h) (y h)
  smul_mem' r _ x _ h := Submodule.smul_mem _ r (x h)

/-- A trip through warmed systems. -/
structure Ride (f : V.C ⟶ W.C) : Prop where
  left : a.Warm
  right : b.Warm
  draws ⦃e t⦄ : a.host e → b.host t → V.DrawCurtain W e t f

/-- A trip that compares at base prices, and slides. -/
structure Cruise (f : V.C ⟶ W.C) : Prop where
  left : a.Warm
  right : b.Warm
  slide ⦃e t⦄ : a.host e → b.host t → e.action.DSlide t.action f
  base : ∃ r, f.Shows (V.P.price L.base) (W.P.price M.base) r

variable {a b c} {f : V.C ⟶ W.C} {g : W.C ⟶ X.C}

lemma Ride.pull (r : a.Ride b f) {q} (hq : q ∈ b.ribbon) :
    f.pull q ∈ a.ribbon := by
  obtain ⟨_,t⟩ := r.right
  exact fun _ e => (r.draws e t).pull (hq t)

lemma Ride.collect (r : a.Ride b f) {q} (hq : q ∈ b.ribbon) (z) :
    f.collect z q ∈ a.ribbon := by
  obtain ⟨_,t⟩ := r.right
  exact fun _ e => (r.draws e t).collect (hq t) z

lemma Cruise.trans (r : a.Cruise b f) (t : b.Cruise c g) :
    a.Cruise c (f ≫ g) := by
  obtain ⟨_,u⟩ := r.right
  obtain ⟨_,h⟩ := r.base
  obtain ⟨_,k⟩ := t.base
  exact ⟨r.left, t.right, fun _ _ x y => (r.slide x u).trans (t.slide u y), _, h.trans k⟩

lemma Cruise.inv [IsIso f] (r : a.Cruise b f) : b.Cruise a (inv f) := by
  obtain ⟨_,h⟩ := r.base
  exact ⟨r.right, r.left, fun _ _ x y => (r.slide y x).inv, _, h.inv⟩

variable [CurtainLaw N]

lemma Ride.trans (r : a.Ride b f) (t : b.Ride c g) :
    a.Ride c (f ≫ g) := by
  obtain ⟨_,u⟩ := r.right
  exact ⟨r.left, t.right, fun _ _ x y => (r.draws x u).trans (t.draws u y)⟩

lemma Cruise.ride (r : a.Cruise b f) : a.Ride b f := by
  obtain ⟨_,h⟩ := r.base
  exact ⟨r.left,r.right,fun _ _ x y =>
    CurtainLaw.draws (a.staffed x) (a.festive x) (r.slide x y) L.base_mem M.base_mem h⟩

lemma writer (a : V.Rail N) (d : Writer ι) : (fun x => d (V.P.χ x)) ∈ a.ribbon :=
  fun _ x => CurtainLaw.writer (a.staffed x) (a.festive x) d

lemma invariant (h : a.Warm) {q} (hq : q ∈ a.ribbon)
    {u v : V.C.Obj} (i : u ≅ v) : q u = q v := by
  obtain ⟨_,x⟩ := h
  exact CurtainLaw.invariant (hq x) i

lemma isClosed (h : a.Warm) {z} (hz : z ∈ L.tube) (k) :
    IsClosed {q | q ∈ a.ribbon ∧ V.Funds z k q} := by
  have closed : IsClosed (⋂ e, ⋂ (_ : a.host e),
      {q | q ∈ V.curtain e ∧ V.Funds z k q}) :=
    isClosed_iInter fun _ => isClosed_iInter fun x =>
      CurtainLaw.closed (a.staffed x) (a.festive x) z hz k
  convert closed using 1
  ext q
  simp only [Set.mem_ofPred, Set.mem_iInter]
  obtain ⟨e,x⟩ := h
  exact ⟨fun r _ y => ⟨r.1 y,r.2⟩,
    fun r => ⟨fun _ y => (r _ y).1,(r e x).2⟩⟩

end Rail
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
