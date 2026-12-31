module

public import OAI.NumberTheory.Langlands.LeesRect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeFire
import OAI.NumberTheory.Langlands.LatticeModifications.GalleyBerth
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Passive freight and the inked page
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace LatticeModifications.Apron

open CategoryTheory.Langlands

theorem unit_gain {K : Ac} [Tensor K] (P : Apron K) (X : K) :
    (tLUnit X).inv ▷ₐ _ ≫ₐ (P.gain _).hom =
      (tBraid ..).hom ≫ₐ (P.step (tUnit K) X).hom := by
  let V := P.plug (tUnit K)
  have e :
      (tBraid (tUnit K) V).hom ▷ₐ X ≫ₐ (tAssoc ..).hom =
        (tLUnit V).hom ▷ₐ X ≫ₐ V ◁ₐ (tLUnit X).inv := by
    apply ((tLeft V).map_isIso (tLUnit X).hom_isIso).cancel_right.mp
    erw [Mor.seq_assoc, tTriangle, ← wr_seq, tBraid_tRUnit,
      Mor.seq_assoc, ← wl_seq, IsoA.inv_hom, tMap_aid, Mor.seq_aid]
  have f := P.gain_step (tUnit K) X
  erw [gain_unit, ← Mor.seq_assoc _ (tAssoc ..).hom, e, Mor.seq_assoc] at f
  erw [((tRight X).map_isIso (tLUnit V).hom_isIso).cancel_left.mp f,
    ← Mor.seq_assoc _ _ ((tBraid ..).inv ≫ₐ _), ← tBraid_nat, Mor.seq_assoc, IsoA.hom_inv_seq]

end LatticeModifications.Apron

namespace ArithmeticShtukas.Camera

open Filter _root_.CategoryTheory Galley Galley.Brine
open LatticeModifications PIT Supply Cuisine Probe Cache DG
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x}

namespace WireInk

variable {p q : Batch z.M.N} {X Y : x.Spool}

abbrev rain (θ : WireInk z p X) :
    wearing X ⟶ (Db.up x.E).obj (meal U z.v.lamp p) :=
  (Db.up x.E).map θ.iso.hom.cat

theorem seen (θ : WireInk z p X) :
    (Spot.pin X.1 X).Seen (report (z.M.value p)) θ.rain θ.ink := by
  have h : x.Short (z.M.value p) := (short_iff _).mpr θ.ok
  rw [report, dite_eq_left h]
  let Y : x.Spool := ⟨z.M.value p,h⟩
  refine ⟨x.cast X Y θ.ink,(shows_iff _ _).mpr rfl,?_⟩
  change (Db.up x.E).map _ ≫ (Db.up x.E).map _ = 𝟙 _ ≫ _
  erw [← Functor.map_comp, Category.id_comp]
  rfl

theorem spun_seen (h : X.1 = z.M.value p) :
    (Spot.pin (z.M.value p) X).Seen (report (z.M.value p)) (spun h).rain
      (fun _ => aid _) := by
  obtain ⟨_,_⟩ := X
  cases h
  exact (spun (X := ⟨_,_⟩) (z := z) (a := p) rfl).seen.congr
    (.of_forall fun i => (x.B i).F.map_aid _)

theorem spun_mul_seen (h : X.1 = z.M.value p) (k : Y.1 = z.M.value q) (m) :
    (Spot.pin (fun i => z.M.value p i ⊗ₒ z.M.value q i) (X ⊗ₒ Y)).Seen
      (report (z.M.value (p.mul q))) ((spun h).mul (spun k) m).rain
        (fun i => (x.B i).F.map (z.M.mult i _ _)) := by
  obtain ⟨X,hX⟩ := X
  obtain ⟨Y,hY⟩ := Y
  change X = _ at h
  change Y = _ at k
  subst X Y
  refine (seen ((spun (X := ⟨_,hX⟩) rfl).mul (spun (X := ⟨_,hY⟩) rfl) m)).congr (.of_forall fun i => ?_)
  change (x.B i).F.map ((aid _ ⊗ₐ aid _) ≫ₐ _) = _
  rw [tMap_aid, Mor.aid_seq]

end WireInk

private theorem pin_mark {A B : x.Bundle} {Z : x.C.Obj} {p : Spot A Z}
    {q : Spot B Z} {f : Thick A B}
    (e : p.Seen q (𝟙 _) f) :
    (Spot.pin A p.wire).Seen q p.mark f := by
  obtain ⟨g,m,h⟩ := e
  refine ⟨g,m,?_⟩
  erw [h, Category.comp_id, Category.id_comp]

variable {F : Face} {L : Layout S} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {b : Dock z F L}
variable (o : a.Opens b) (y : z.Y F L) (t : Line ℚ d) (e : a.Sees y t)

abbrev pageInk : WireInk z (a.box y (tUnit _) t) (a.page y t) :=
  .spun (Aperture.fits_live o e)

private theorem unit_pin {A : x.Bundle} {Y : x.Spool} (h : Y.1 = A) :
    (Spot.pin A Y).Seen
      (Spot.pin (fun i => tUnit _ ⊗ₒ A i) (tUnit _ ⊗ₒ Y))
        (dye (x.Ws.F.map (tLUnit Y).inv))
        (fun i => (x.B i).F.map (tLUnit _).inv) := by
  subst A
  exact Spot.pin_dye (shows_wire (tLUnit Y).inv)

private theorem shift_pin {A : x.Bundle} (X : x.Spool) {Y : x.Spool} (h : Y.1 = A) :
    (Spot.pin (fun i => X.1 i ⊗ₒ A i) (X ⊗ₒ Y)).Seen
      (Spot.pin (fun i => (tUnit _ ⊗ₒ X.1 i) ⊗ₒ A i) ((tUnit _ ⊗ₒ X) ⊗ₒ Y))
        (dye (x.Ws.F.map ((tLUnit X).inv ▷ₐ Y)))
        (fun i => (x.B i).F.map ((tLUnit _).inv ▷ₐ _)) := by
  subst A
  exact Spot.pin_dye (shows_wire ((tLUnit X).inv ▷ₐ Y))

variable [Db.Law]

theorem card_page :
    dye (x.Ws.F.map (tLUnit (a.page y t)).inv) ≫ (a.card ⟨y,tUnit _⟩ t).mark =
      (pageInk o y t e).rain := by
  have h := Aperture.fits_live o e
  have hu := unit_pin h
  have hp := pin_mark (o.under ⟨y,tUnit _⟩ _ e)
  have huv := hu.seq hp
  have hr := WireInk.spun_seen (p := a.box y (tUnit _) t) h
  refine huv.eq hr (.of_forall fun i => ?_) (Spot.clear_pin h)
  erw [Aperture.key, Rollout.key_unit, ← (x.B i).F.map_seq, IsoA.inv_hom, AF.map_aid]

abbrev pack {p : Batch z.M.N} (s : x.Short (z.M.value p)) : x.Spool := ⟨_,s⟩

abbrev packInk {p : Batch z.M.N} (s : x.Short (z.M.value p)) :
    WireInk z p (pack s) := .spun rfl

abbrev cube (a : Aperture z F d) (y : z.Y F L) (t : Line ℚ d) (p : Batch z.M.N) :=
  Freight.cube false p a.stamp (z.grain y (tUnit _)) (a.reel.packet t)

theorem card_cube {p : Batch z.M.N} (s : x.Short (z.M.value p)) (m) :
    dye (x.Ws.F.map ((tLUnit (pack s)).inv ▷ₐ a.page y t)) ≫
      (a.card ⟨y,tUnit _ ⊗ₒ pack s⟩ t).mark ≫
      (Db.up x.E).map (mealMap U z.v.lamp (cube a y t p)).cat =
        ((packInk s).mul (pageInk o y t e) m).rain := by
  have h := Aperture.fits_live o e
  have hu := shift_pin (pack s) h
  have hp := pin_mark (o.under ⟨y,tUnit _ ⊗ₒ pack s⟩ _ e)
  have sb : x.Short (z.M.value (p.mul (a.box y (tUnit _) t))) :=
    (short_iff _).mpr (((packInk s).mul (pageInk o y t e) m).ok)
  have he := seen_report (o.short (tUnit _ ⊗ₒ pack s) e) sb (cube a y t p).fire
  have hl := hu.seq (hp.seq he)
  have hr := WireInk.spun_mul_seen (X := pack s) (p := p)
    (q := a.box y (tUnit _) t) rfl h m
  refine hl.eq hr (.of_forall fun i => ?_) (Spot.clear_pin ?_)
  · erw [Aperture.key, ← Mor.seq_assoc, ← (x.B i).F.map_seq,
      Apron.unit_gain (Rollout.apron z.M i (a.stamp i)
        (z.atom F L ⟨y,tUnit _⟩ i).g (a.reel.packet t i)) (z.M.value p i),
      AF.map_seq, Mor.seq_assoc, Freight.cube_fire false p i a.stamp
        (z.grain y (tUnit _)) (a.reel.packet t), Freight.cross,
      ← AF.map_seq, ← Mor.seq_assoc, tSymmetry, Mor.aid_seq]
    rfl
  · exact congrArg (fun v : x.Bundle => fun i => z.M.value p i ⊗ₒ v i) h
