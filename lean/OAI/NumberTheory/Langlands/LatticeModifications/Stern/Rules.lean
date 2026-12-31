module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Rotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.ScalarAPI
import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-! # Stern rules by high test reflection -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

private theorem studio_exact {ι : Type} (U : Studio ι) (Y : Mint U.heart)
    (L : Lab ι) (c : Seal.Mode) (p : U.test.Packet) :
    TriCat.Exact (C := ((U.stage L).sec c).C.triCat) (D := Y.metal.C.triCat)
      (U.seen L c Y p) :=
  (U.look Y L c).exact.comp (vert (K := U.test.T.bar) _ (U.test.gen.obj p)).exact

private theorem cancelHom {C : Type} [Category.{0} C] {X Y Z : C} (e : Y ≅ Z) {f g : X ⟶ Y} :
    f ≫ e.hom = g ≫ e.hom → f = g :=
  (cancel_mono e.hom).mp

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

/- Faster unification of composed readings. -/
set_option backward.isDefEq.lazyProjDelta false

namespace Eyed

variable (e : Eyed U F m c w)

abbrev markIso : e.seen.obj (seed U F m c w) ≅ e.Y.up.obj e.vault :=
  let i := (step x U).totalIso _ e.ok
  Studio.Sightline.iso e.S w e.p e.live ≪≫
    e.Y.up.mapIso ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

theorem exactSeen : TriCat.Exact (C := (x.venue U c F m).C.triCat)
    (D := e.Y.metal.C.triCat) e.seen :=
  studio_exact (bare x U F m).studio e.Y F.cone c e.p

end Eyed

variable {X Y : (x.venue U c F m).C.Obj}
  {f : X ⟶ seed U F m c w} {g : Y ⟶ seed U F m c w}
  {P Q : Paint x m}

theorem pos_iff :
    Pos U F m c w P f ↔
      ∀ᶠ e in high U F m c w, Profile e.markIso (e.claim P) (e.seen.map f) :=
  high_iff.symm

namespace Buoy

variable (b : Buoy U F m c w)
include b

theorem claim_le (l : Below (m.station U F) P Q) :
    ∀ᶠ e in high U F m c w, e.claim P ≤ e.claim Q :=
  high_iff.mpr (l.mono fun _ pq e k => (b.rates e).le (k.symm ▸ pq))

theorem claim_eq (l : Twin (m.station U F) P Q) :
    ∀ᶠ e in high U F m c w, e.claim P = e.claim Q :=
  ((b.claim_le l.1).and (b.claim_le l.2)).mono fun _ h => le_antisymm h.1 h.2

theorem rule_id : Pos U F m c w ⊤ (𝟙 _) := by
  refine pos_iff.mpr (.of_forall fun e => ?_)
  rw [(b.rates e).top, e.seen.map_id]
  exact Profile.id _

theorem rule_twin (p : Pos U F m c w P f) (l : Twin (m.station U F) P Q) :
    Pos U F m c w Q f := by
  rw [pos_iff]
  filter_upwards [pos_iff.mp p, b.claim_eq l] with _ h k
  rwa [←k]

theorem rule_leads (p : Pos U F m c w P f) (q : Pos U F m c w Q g)
    (l : Below (m.station U F) P Q) : Leads f g := by
  apply b.leads
  filter_upwards [pos_iff.mp p, pos_iff.mp q, b.claim_le l] with e h k r
  exact ⟨(h.green e.good).1,k.green e.good,h.leads k r⟩

theorem rule_same (p : Pos U F m c w P f) (q : Pos U F m c w Q g)
    (l : Twin (m.station U F) P Q) : Same f g := by
  apply b.same
  filter_upwards [pos_iff.mp (b.rule_twin p l), pos_iff.mp q] with e h k
  exact ⟨k.green e.good,h.same k⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem rule_meet (p : Pos U F m c w P f) (q : Pos U F m c w Q g)
    (l : Below (m.station U F) ⊤ (P ⊔ Q)) :
    ∃ Z, ∃ h : Z ⟶ _, Pos U F m c w (P ⊓ Q) h ∧
      Dock (C := (x.venue U c F m).C.triCat) h f g := by
  obtain ⟨_,_,d⟩ := exists_dock (x.venue U c F m).C.triCat f g
  refine ⟨_,_,pos_iff.mpr ?_,d⟩
  filter_upwards [pos_iff.mp p, pos_iff.mp q, b.claim_le l] with e h k r
  rw [(b.rates e).top, (b.rates e).sup] at r
  rw [(b.rates e).inf]
  exact h.meet k e.good (top_le_iff.mp r) (map_dock e.exactSeen d)

/-- At all high evaluations z preserves f, seen with
image P and kernel Q. -/
def Wind (f : X ⟶ seed U F m c w)
    (z : seed U F m c w ⟶ seed U F m c w) (P Q : Paint x m) :=
  ∀ᶠ e in high U F m c w,
    Wing e.markIso (e.claim P) (e.claim Q) (e.seen.map f) (e.seen.map z)

private theorem catch_wind {τ : Scalars (x.lamp m)}
    (pf : Pos U F m c w P f) (u : Compat (m.station U F) τ)
    {z} (t : Ticks U F m c w τ z)
    (l : Twin (m.station U F) Q (P ⊓ (⊥ : Paint x m).pull τ)) :
    Wind f z (P.push τ) Q := by
  have r : ∀ᶠ e in high U F m c w, e.seen.map z ≫ e.markIso.hom =
      e.markIso.hom ≫ e.Y.up.map (e.scalar τ) := high_iff.mpr t
  filter_upwards [pos_iff.mp pf, r, b.claim_eq l] with e h k a
  rw [(b.rates e).inf, (b.rates e).ker u] at a
  exact h.wing e.good k ((b.rates e).push _ u).symm a

variable {z v : seed U F m c w ⟶ seed U F m c w}
  (s : Wind f z P Q) (r : Wind f v Q P)

section
include s r

private theorem preserves : Leads (f ≫ z) f := by
  apply b.leads
  filter_upwards [s,r] with _ h k
  rw [Functor.map_comp]
  exact ⟨h.1.1, h.1, h.leads k⟩

omit b in
private theorem reads {i : Y ⟶ X} {Z} {p : X ⟶ Z} {j : Z ⟶ X} {q : X ⟶ Y}
    (t : (x.venue U c F m).C.triCat.tri i p) (u : (x.venue U c F m).C.triCat.tri j q)
    (k : f ≫ z = (q ≫ i) ≫ f) :
    Pos U F m c w P (i ≫ f) := by
  rw [pos_iff]
  filter_upwards [s,r] with e h l
  rw [Functor.map_comp]
  apply h.profile l (e.exactSeen t) (e.exactSeen u)
  simp only [←Functor.map_comp, k]

/-- Complementary winds give periodic triangles, images reading P and Q. -/
private theorem turn :
    ∃ Y Z, ∃ i : Y ⟶ X, ∃ j : Z ⟶ X,
      (Pos U F m c w P (i ≫ f) ∧ Pos U F m c w Q (j ≫ f)) ∧
      ∃ p : X ⟶ Z, ∃ q : X ⟶ Y,
        (x.venue U c F m).C.triCat.tri i p ∧ (x.venue U c F m).C.triCat.tri j q ∧
          f ≫ z = q ≫ i ≫ f ∧ f ≫ v = p ≫ j ≫ f := by
  obtain ⟨d,k⟩ := b.preserves s r
  obtain ⟨d',k'⟩ := b.preserves r s
  have : Split (x.venue U c F m).C.triCat d' d := by
    apply b.split
    filter_upwards [s,r] with _ h l
    refine ⟨h.1.1, h.split l ?_ ?_⟩ <;> simp only [←Functor.map_comp, k, k']
  obtain ⟨_,_,_,_,_,_,t,u,rfl,rfl⟩ := this
  refine ⟨_,_,_,_, ⟨reads s r t u k, reads r s u t k'⟩, _,_,t,u,?_,?_⟩
  · rw [k, Category.assoc]
  · rw [k', Category.assoc]
end

open Limits in
open scoped ZeroObject in
private theorem detect {f g : X ⟶ Y}
    (h : ∀ᶠ e in high U F m c w,
      e.Y.metal.ok (e.seen.obj X) ∧ e.Y.metal.ok (e.seen.obj Y) ∧
      e.seen.map f = e.seen.map g) :
    f = g := by
  have z : Leads (f - g) (0 : 0 ⟶ Y) := by
    apply b.leads
    filter_upwards [h] with e ⟨s,t,k⟩
    have v := e.exactSeen.isZero (isZero_zero _)
    refine ⟨s, ⟨⟨e.Y.metal.price.high_zero _ v, e.Y.metal.price.low_zero _ v⟩,
      t, _,_, e.exactSeen ((x.venue U c F m).C.triCat.id₂ _), t⟩, ?_⟩
    have := e.exactSeen.additive
    rw [Functor.map_sub, k, sub_self]
    exact ⟨0,by rw [Limits.zero_comp]⟩
  obtain ⟨_,k⟩ := z
  exact sub_eq_zero.mp (k.trans (by rw [Limits.comp_zero]))

theorem scalarActive : ScalarActive U F m c w where
  unique h k := by
    apply b.detect
    unfold Ticks at h k
    filter_upwards [high_iff.mpr h, high_iff.mpr k, pos_iff.mp b.rule_id] with e h k a
    have l := (a.green e.good).1
    exact ⟨l,l,cancelHom e.markIso (h.trans k.symm)⟩
  step pf u u' t t' l l' :=
    b.turn (b.catch_wind pf u t l') (b.catch_wind pf u' t' l)

theorem rule_step {τ υ : Scalars (x.lamp m)} :
    Pos U F m c w P f → Compat (m.station U F) τ → Compat (m.station U F) υ →
    Tick U F m c w τ → Tick U F m c w υ →
    Twin (m.station U F) (P.push τ) (P ⊓ (⊥ : Paint x m).pull υ) →
    Twin (m.station U F) (P.push υ) (P ⊓ (⊥ : Paint x m).pull τ) →
    ∃ Y Z, ∃ i : Y ⟶ X, ∃ j : Z ⟶ X,
      (Pos U F m c w (P.push τ) (i ≫ f) ∧ Pos U F m c w (P.push υ) (j ≫ f)) ∧
      ∃ p : X ⟶ Z, ∃ q : X ⟶ Y,
        (x.venue U c F m).C.triCat.tri i p ∧ (x.venue U c F m).C.triCat.tri j q := by
  intro pf u u' t t' l l'
  obtain ⟨z,t⟩ := t
  obtain ⟨v,t'⟩ := t'
  obtain ⟨_,_,_,_,h,_,_,a,b,-⟩ := b.scalarActive.step pf u u' t t' l l'
  exact ⟨_,_,_,_,h,_,_,a,b⟩

end Buoy
end OAI.NumberTheory.Langlands.LatticeModifications.Stern
