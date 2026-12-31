module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rezone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# The normalized print law at a year

Write raw wire values on framed spectators as X ⊗ page. Operations
can be computed directly on these normalized rows. Lay spectators
on the left; following `Column` and `Rollout`, check the
formula on arbitrary fresh columns. No packet coherence needed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Column

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
  {G : Type} [AddCommGroup G] {a : N} (p : Mor (F (tUnit N)) (F a))

abbrev lay (a : N) (x : Atom N G) : Atom N G := ⟨x.g, a ⊗ₒ x.aux⟩

lemma prepend_seq {R : Graded N G} {x y} (f : Ent R A x y) (h : A.Commute f.arr p) :
    Ent.seq (Ent.ofEq (x := x) (y := lay a x) R A rfl (prepend A p x.aux))
      (show Ent R A (lay a x) (lay a y) from f.whiskL a) =
      Ent.seq f (Ent.ofEq (x := y) (y := lay a y) R A rfl (prepend A p y.aux)) := by
  rw [Ent.seq, Ent.ofEq, Car.regrade_thenTo, Ent.seq, Ent.ofEq, Car.thenTo_regrade]
  apply Car.ext
  rw [Car.arr_thenTo, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc]
  refine (congrArg (_ ≫ₐ ·) (Car.eta_act (f.whiskL a))).trans
    (Eq.trans ?_ (congrArg (_ ≫ₐ ·) (Car.act_pure ..).symm))
  rw [Car.whiskL, Car.arr_mk, raₐ% prepend_flip A p _ h, prepend_move]

end Column

theorem Bench.prepend_ext (B : Bench) {t} (ht : B.S.Bank t)
    {x y a : B.N} {f g : B.Arr (a ⊗ₒ x) y}
    (h : ∀ p : B.Arr (tUnit _) a, B.s.Supports t p →
      Column.prepend B.A p x ≫ₐ f = Column.prepend B.A p x ≫ₐ g) : f = g := by
  apply (B.F.map_isIso (tBraid x a).hom_isIso).cancel_left.mp
  apply B.fresh_ext ht
  intro p hp
  apply (B.F.map_isIso (tRUnit x).inv_isIso).cancel_left.mp
  have e := h p hp
  rw [← Column.add_braid, Column.add] at e
  simpa only [Mor.seq_assoc] using e

/-- An active natural family on left spectators is determined at the unit. -/
theorem Bench.by_unit (B : Bench) {x y : B.N}
    (f : ∀ a, B.Arr (a ⊗ₒ x) (a ⊗ₒ y)) (g : B.Arr x y)
    {r : B.S.Region} (hr : B.S.Bank rᶜ)
    (s : B.s.Supports r g)
    (n : ∀ ⦃a⦄ (p : B.Arr (tUnit _) a), B.s.Supports rᶜ p →
      B.A.wr p x ≫ₐ f a = f (tUnit _) ≫ₐ B.A.wr p y)
    (u : f (tUnit _) ≫ₐ B.F.map (tLUnit y).hom = B.F.map (tLUnit x).hom ≫ₐ g)
    (a : B.N) : f a = B.A.wl a g := by
  apply B.prepend_ext hr
  intro p hp
  rw [Column.prepend, Mor.seq_assoc, Mor.seq_assoc, n p hp,
    (hp.commute s disjoint_compl_left).eq]
  have k : f (tUnit _) = B.A.wl (tUnit _) g :=
    (B.F.map_isIso (tLUnit y).hom_isIso).cancel_right.mp (u.trans (B.A.wl_unit g).symm)
  rw [k]

namespace Apron

variable {N C : Ac} [Tensor N] (P : Apron N) {F : AF N C} {A : Active F}

def inn (X : N) : IsoA (X ⊗ₒ P.body) (P.plug X) :=
  (tBraid ..).trans (P.fit X)

def refit : IsoA (P.plug (tUnit N)) P.body :=
  (P.inn _).symm.trans (tLUnit _)

def gain (X : N) : IsoA (X ⊗ₒ P.plug (tUnit N)) (P.plug X) :=
  ((tLeft X).iso P.refit).trans (P.inn X)

theorem gain_unit : (P.gain (tUnit _)).hom = (tLUnit _).hom := by
  apply P.refit.hom_isIso.cancel_right.mp
  change (_ ◁ₐ P.refit.hom ≫ₐ (P.inn _).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, ← tLUnit_nat]
  congr 1
  simp [refit]

theorem gain_swap {X Y} {f : Mor (F X) (F Y)} {g}
    (h : P.Sees A f g) :
    A.wr f _ ≫ₐ F.map (P.gain Y).hom = F.map (P.gain X).hom ≫ₐ g := by
  have e (Z) : (P.gain Z).hom =
      _ ◁ₐ P.refit.hom ≫ₐ (tBraid ..).hom ≫ₐ (P.fit Z).hom := rfl
  unfold Sees at h
  simp only [e, F.map_seq, Mor.seq_assoc]
  rw [raₐ% A.wr_natural, raₐ% A.wr_braid, h]

end Apron

namespace PIT.Rollout
open Supply Column

variable {I : Type} (M : Machine I) (i : I)
    (s p : Pkt (M.N i) Grade)
    {x y z : Atom (M.N i) Grade}

local notation "B" => M.bench i
local notation "R" => M.R i
local notation "N" => M.N i

abbrev page (g) := w M i s ⟨g, tUnit _⟩ p
abbrev row (x : Atom N Grade) := x.aux ⊗ₒ page M i s p x.g

def gain (x) : IsoA (row M i s p x) (w M i s x p) :=
  (apron M i s x.g p).gain x.aux

abbrev key (x) := (B).F.iso (gain M i s p x)

def stroke (f : Ent R (B).A x y) : (B).Arr (row M i s p x) (row M i s p y) :=
  (key M i s p x).hom ≫ₐ edge M i s f p ≫ₐ (key M i s p y).inv

theorem stroke_zone (z : (B).Zone) {f t : Ent R (B).A x y} (h : z.hit f.arr t.arr) :
    z.hit (stroke M i s p f) (stroke M i s p t) := by
  unfold stroke
  apply z.seq
  · exact z.pas _
  apply z.seq
  · apply Bench.Zone.Has.fire
    apply Bench.Zone.Has.wr
    apply Bench.Zone.Has.wl
    intro _ _
    exact h
  exact z.pas _

theorem passive_ray {q} {f : Mat R (B).A p q} (h : (Bench.Zone.passive _).Has f f) (x) :
    ∃ g, (B).F.map g = ray M i s x f := (h.wl _).fire

theorem stroke_gain (f : Ent R (B).A x y) :
    stroke M i s p f ≫ₐ (key M i s p y).hom =
      (key M i s p x).hom ≫ₐ edge M i s f p := by simp [stroke]

variable [Tools]

theorem stroke_seq (f : Ent R (B).A x y) (g : Ent R (B).A y z) :
    stroke M i s p (f.seq g) = stroke M i s p f ≫ₐ stroke M i s p g := by
  simp only [stroke, Mor.seq_assoc, (Tools.facts M i s).seq, raₐ% IsoA.inv_hom]

theorem stroke_plus (g) {X Y} (f : (B).Arr X Y) :
    stroke M i s p (add M i g f) = (B).A.wr f _ := by
  apply (key M i s p ⟨g, Y⟩).hom_isIso.cancel_right.mp
  rw [stroke_gain]
  exact ((apron M i s g p).gain_swap (sees_add M i s g p f)).symm

omit [Tools] in
private def enter (x : Atom N Grade) {a} (c : (B).Arr (tUnit _) a) :
    Ent R (B).A x (lay a x) := add M i x.g (prepend (B).A c x.aux)

abbrev flat (x : Atom N Grade) (a : N) :
    IsoA ((B).F (row M i s p (lay a x))) ((B).F (a ⊗ₒ row M i s p x)) :=
  (B).F.iso (tAssoc ..)

private theorem lay_enter {a} (c : (B).Arr (tUnit _) a) :
    prepend (B).A c (row M i s p x) ≫ₐ (flat M i s p x a).inv =
      stroke M i s p (enter M i x c) :=
  (prepend_move (B).A c (Y := x.aux) (Z := page M i s p x.g)).trans
    (stroke_plus M i s p x.g (prepend (B).A c x.aux)).symm

theorem stroke_lay (f : Ent R (B).A x y) (a : N) :
    stroke M i s p (x := lay a x) (y := lay a y) (f.whiskL a) ≫ₐ (flat M i s p y a).hom =
      (flat M i s p x a).hom ≫ₐ (B).A.wl a (stroke M i s p f) := by
  obtain ⟨t, ht, hf⟩ := (B).s.exists_tiny f.arr
  have hs : (B).s.Supports t (stroke M i s p f) :=
    stroke_zone M i s p (Bench.Zone.placed _ t) (t := f) hf
  apply (flat M i s p x a).inv_isIso.cancel_left.mp
  rw [raₐ% IsoA.inv_hom]
  apply (B).prepend_ext (t := tᶜ) (by simpa using (B).S.bank_top.sdiff ht)
  intro c hc
  have k := hf.commute hc disjoint_compl_right
  rw [raₐ% lay_enter, prepend_flip _ _ _ (hs.commute hc disjoint_compl_right)]
  have e : (enter M i x c).seq (z := lay a y) (f.whiskL a) = f.seq (enter M i y c) :=
    prepend_seq (B).A c f k
  rw [← raₐ% stroke_seq, e, raₐ% stroke_seq, ← lay_enter, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

omit [Tools] in
theorem key_unit (g) :
    (key M i s p ⟨g, tUnit _⟩).hom = (B).F.map (tLUnit _).hom :=
  congrArg (B).F.map ((apron M i s g p).gain_unit)

/-- Compare wire families by recognizing the auxiliary and its unit value. -/
theorem match_aux (s' p' : Pkt N Grade) (g g' : Grade)
    (f : ∀ a, (B).Arr (w M i s ⟨g, a⟩ p) (w M i s' ⟨g', a⟩ p'))
    {r : (B).S.Region} (hr : (B).S.Bank rᶜ)
    (supp : (B).s.Supports r (f (tUnit _)))
    (n : ∀ ⦃a⦄ (c : (B).Arr (tUnit _) a), (B).s.Supports rᶜ c →
      edge M i s (add M i g c) p ≫ₐ f a =
      f (tUnit _) ≫ₐ edge M i s' (add M i g' c) p')
    (a : N) :
    (key M i s p ⟨g, a⟩).hom ≫ₐ f a =
      (B).A.wl a (f (tUnit _)) ≫ₐ (key M i s' p' ⟨g', a⟩).hom := by
  apply (key M i s' p' ⟨g', a⟩).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  refine (B).by_unit (x := page M i s p g) (y := page M i s' p' g')
    (fun a => (key M i s p ⟨g, a⟩).hom ≫ₐ f a ≫ₐ
      (key M i s' p' ⟨g', a⟩).inv) _ hr supp ?_ ?_ a
  · intro a c hc
    rw [← stroke_plus M i s p g c, ← stroke_plus M i s' p' g' c, raₐ% stroke_gain,
      raₐ% n c hc]
    simp only [stroke, Mor.seq_assoc, raₐ% IsoA.inv_hom]
  · rw [← key_unit, ← key_unit]
    simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem ray_gain {q} {f : Mat R (B).A p q} (hf : Held M i ⊥ f) (g) (a : N) :
    (key M i s p ⟨g, a⟩).hom ≫ₐ ray M i s ⟨g, a⟩ f =
      (B).A.wl a (ray M i s ⟨g, tUnit _⟩ f) ≫ₐ (key M i s q ⟨g, a⟩).hom := by
  refine match_aux M i s p s q g g (fun a => ray M i s ⟨g, a⟩ f)
    (r := ⊥) (by simpa using (B).S.bank_top)
    ((Tools.facts M i s).ray_support _ f hf) ?_ a
  intro b c _
  exact (Tools.facts M i s).slide (t := ⊤) (add M i g c) f ((B).s.supports_top _)
    (by simpa using hf)

end PIT.Rollout
end OAI.NumberTheory.Langlands.LatticeModifications
