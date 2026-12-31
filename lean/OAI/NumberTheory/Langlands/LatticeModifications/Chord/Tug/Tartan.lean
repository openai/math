module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tug.Sail
import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Closing successive laps after a display
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Lab Kneeboard

variable {ι : Type} {L : Lab ι} {V : Venue L} {Q G : Graph}

namespace Tug
open Collapse Crank Armed Graph Rep

variable {W : DGCat.{0}} [Stable W] {P : V.C ⟶ W}

def Window (V : Venue L) (P : V.C ⟶ W) : Prop :=
  ∀ ⦃z⦄, z ∈ L.tube → ∃ q r, P.Shows (V.P.price z) q r

def Level (P : V.C ⟶ W) (F : Enh V.C V.C) : Prop :=
  ∀ Z, Nonempty (P.obj (F.ob Z) ≅ P.obj Z)

variable (g : Window V P)

include g in
lemma Level.inlet {F : Enh V.C V.C} (h : Level P F) :
    Inlet V (harbor L) F := by
  refine Or.inl ⟨1, ?_⟩
  intro z hz
  obtain ⟨q, _, c⟩ := g hz
  have s := c.display'
  let i (Z) := P.h.mapIso (DMap.objMk F Z) ≪≫ (h Z).some
  change (DMap.mk F).Shows (V.P.price z) (V.P.price z) 1
  constructor
  · norm_num
  · intro Z
    rw [Complex.ofReal_one, one_mul, ← s.charge, ← s.charge Z]
    exact Price.Z_iso _ (i Z)
  · exact fun _ _ h => c.high_iff.mp (q.high_iso (c.high h) (i _).symm)
  · exact fun _ _ h => c.low_iff.mp (q.low_iso (c.low h) (i _).symm)

include g in
lemma Berth.vanish {X : Q.Rep V.C.Obj} (b : Berth V X)
    {F H : Enh V.C V.C} (h : Level P F) (k : Level P H)
    {f : F ⟶ H} (z : ∀ Z, P.h.map (atV f Z) = 0) : f = 0 := by
  apply (b.write (h.inlet g) (k.inlet g)).1
  ext i
  change atV f _ = atV (0 : F ⟶ H) _
  rw [atV_zero]
  obtain ⟨w, hw, hi, lo⟩ := b.small i
  obtain ⟨_, _, c⟩ := g hw
  exact c.display'.short_zero
    (Lab.Access.high (h.inlet g) hw hi)
    (Lab.Access.low (k.inlet g) hw ((V.P.price w).low_mono lo (by norm_num)))
    (z _)

inductive Snug (P : V.C ⟶ W) (m n : Mark V.C) : Prop where
  | mk {a b : Mark W}
    (h : m.BacksMap a P) (k : n.BacksMap b P)
    (zero : ∀ Z, a.arrow Z ≫ b.arrow (a.obj Z) = 0)
    (flat : ∀ Z, Nonempty (b.obj (a.obj Z) ≅ Z))

section

variable {D : Device (V.C ⇉ V.C)} {m n : Mark V.C} {x y z : D.Cell}

omit [Stable W] in
lemma shown {a : Mark W} (h : m.BacksMap a P) {f} (t : Tack m x y f) (Z) :
    ∃ i : P.obj (y.X.ob Z) ≅ a.obj (P.obj (x.X.ob Z)),
      P.h.map (atV f Z) ≫ i.hom = a.arrow (P.obj (x.X.ob Z)) := by
  obtain ⟨i, e⟩ := t.2 Z
  obtain ⟨j, q⟩ := h (x.X.ob Z)
  refine ⟨P.h.mapIso i ≪≫ j, ?_⟩
  change _ ≫ P.h.map i.hom ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, e]
  exact q

open Limits

omit [Stable W] in
private lemma cross {a b : Mark W} {X Y Z : W.Obj} (i : Y ≅ a.obj X) (j : Z ≅ b.obj Y)
    {f : X ⟶ Y} {k : Y ⟶ Z} (e : f ≫ i.hom = a.arrow X) (q : k ≫ j.hom = b.arrow Y)
    (z : a.arrow X ≫ b.arrow (a.obj X) = 0) :
    f ≫ k = 0 := by
  apply (cancel_mono j.hom).mp
  apply (cancel_mono (b.h.map i.hom)).mp
  rw [Category.assoc f, q, Category.assoc, ← b.naturality,
    ← Category.assoc, e, z, zero_comp, zero_comp]

include g in
lemma Snug.close {X : Q.Rep V.C.Obj} (u : Berth V X)
    (s : Snug P m n) {f k} (e : Tack m x y f) (q : Tack n y z k)
    (p : Level P x.X) : Level P z.X ∧ Leg m n x z := by
  obtain @⟨a, b, α, β, h, flat⟩ := s
  have l : Level P z.X := fun Z =>
    ⟨(shown β q Z).choose ≪≫ b.h.mapIso (shown α e Z).choose ≪≫ (flat _).some ≪≫ (p Z).some⟩
  refine ⟨l, y, f, k, e, q, u.vanish g p l ?_⟩
  intro Z
  rw [atV_comp, Functor.map_comp]
  exact cross _ _ (shown α e Z).choose_spec (shown β q Z).choose_spec (h _)

lemma leg_iso (h : Leg m n x y)
    {i : y.X ≅ z.X} (p : Device.Joint y z i.hom) : Leg m n x z := by
  obtain ⟨c, f, k, e, q, v⟩ := h
  refine ⟨c, f, k ≫ i.hom, e, ⟨joint_comp q.1 p, ?_⟩,
    by rw [← Category.assoc, v, zero_comp]⟩
  intro Z
  obtain ⟨j, b⟩ := q.2 Z
  refine ⟨(isoV i Z).symm ≪≫ j, ?_⟩
  rw [atV_comp]
  change (_ ≫ (isoV i Z).hom) ≫ (isoV i Z).inv ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact b

end

open PIT
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {X : (Q.box (relief eff)).Rep V.C.Obj}
variable {A : G.Rep (Enh V.C V.C)} (b : Armed V X A) {r : Rudder Q G}
variable (d : Handle (r.rear eff) (shadow A) X)
variable {x y : (device A).Cell} {p : Heading L} {w : D}

include g b

variable {m n : Mark V.C} {u u' : Tilt eff} {v v' : ι → ℝ}

lemma loop_one (h : Push V X m u v) (k : Push V X n u' v')
    (s : Snug P m n) (p : Tags d w x) (q : Level P x.X) :
    ∃ y, Tags d (w + u.off 1 + u'.off 1) y ∧ Level P y.X ∧ Leg m n x y := by
  obtain ⟨z, t, c, _, e⟩ := sail b d h p (q.inlet g)
  obtain ⟨y, t', _, _, e'⟩ := sail b d k t c
  exact ⟨y, t', s.close g b.berth e e' q⟩

omit g b in
private lemma noext {C : DGCat.{0}} [Stable C] {x y} (h : C.NoNeg x y)
    (f : C.S.obj x ⟶ y) : f = 0 :=
  ((C.shift x 1).preEquiv y (show (0 : ℤ) = -1 + 1 from rfl)).symm.injective
    ((h _ (by decide)).allEq _ _)

lemma loop (h : Push V X m u v) (k : Push V X n u' v')
    (s : Snug P m n) (t : Snug P n m) (p : Tags d w x) (q : Level P x.X) :
    ∃ y, (∃ w', Tags d w' y) ∧ Level P y.X ∧ Lap m n x y := by
  obtain ⟨y, ty, ly, h₁⟩ := loop_one g b d h k s p q
  obtain ⟨z, tz, lz, h₂⟩ := loop_one g b d k h t p q
  rw [add_right_comm] at tz
  obtain ⟨i, hi⟩ := tags_align b d tz ty (lz.inlet g) (ly.inlet g)
  exact ⟨y, ⟨_, ty⟩, ly, h₁, leg_iso h₂ hi,
    noext (b.berth.neg (b.left (q.inlet g)) (b.right (ly.inlet g)))⟩

include d in
theorem session {B : Ac.{0}} [Tensor B] {S : ActionA V.C.triCat.ac B}
    (R : Readout S (device A))
    (h : Push V X m u v) (k : Push V X n u' v')
    (s : Snug P m n) (t : Snug P n m) : Session S m n := by
  refine ⟨device A, fun x => (∃ w, Tags d w x) ∧ Level P x.X, ⟨R⟩, ?_, ?_⟩
  · obtain ⟨x, h, e⟩ := launch b d
    refine ⟨x, ⟨⟨_, h⟩, ?_⟩, e⟩
    rw [e]
    exact fun _ => ⟨Iso.refl _⟩
  · rintro x ⟨⟨_, p⟩, q⟩
    obtain ⟨y, ty, ly, a⟩ := loop g b d h k s t p q
    exact ⟨y, ⟨ty, ly⟩, a⟩

end Tug
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
