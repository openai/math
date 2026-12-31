module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Square
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensoring by a wire

A cylinder: cut on W, then tensor with spectator. We want taking
jets on cuts to commute with making cylinders. We also want to
evaluate, say on a lattice tensor a spectator, and get the
cylinder of the previous evaluation image.

Here we prove the crucial carrying property: any cut on the jet of
W can be carried along a certain bridge to the spectator version,
and what you get from entering is exactly the cylinder of what you
would get from entering the original cut. Uses PF (horizontal
projection formula).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve CategoryTheory.Langlands.Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S : Scope C} {R : Arith} {P : S.Paint R}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ} {X Y : C}

namespace Site
variable (V : Site P t)

abbrev horizontal := V.s.wire.seq V.s.i

def tensor (A X) : IsoA (V.F.c A ⊗ₒ V.horizontal X) (V.F.c (A ⊗ₒ wb P X)) :=
  ((tLeft _).iso (V.seatIso.app X)).trans (V.F.cT.mul ..)

theorem tensor_nat {A B} (f : Mor A B) (g : Mor X Y) :
    V.F.c.map f ⊗ₐ V.horizontal.map g ≫ₐ (V.tensor B Y).hom =
    (V.tensor A X).hom ≫ₐ V.F.c.map (f ⊗ₐ (wb P).map g) := by
  dsimp only [tensor, IsoA.trans_hom, AF.iso_hom, tLeft]
  rw [Mor.seq_assoc]
  erw [raₐ% tMap_seq_tMap, Mor.seq_aid, V.seatIso.natural g, AF.seq_map,
    ← V.F.cT.mul_nat, raₐ% tMap_seq_tMap, Mor.aid_seq]
  rfl

def move (A X) : IsoA (V.mid A ⊗ₒ V.up X) (V.mid (A ⊗ₒ wb P X)) :=
  ((V.c.pf0 0).move _ _).trans ((V.c.H0 0).iso (V.tensor A X))

theorem move_nat {A B} (f : Mor A B) (g : Mor X Y) :
    V.mid.map f ⊗ₐ V.up.map g ≫ₐ (V.move B Y).hom =
    (V.move A X).hom ≫ₐ V.mid.map (f ⊗ₐ (wb P).map g) := by
  dsimp only [move, IsoA.trans_hom, AF.iso_hom, mid, AF.seq_map]
  erw [raₐ% (V.c.pf0 0).natural (V.F.c.map f) (V.s.wire.map g), Mor.seq_assoc,
    ← (V.c.H0 _).map_seq, ← (V.c.H0 _).map_seq, V.tensor_nat f g]

end Site

namespace Card

open CategoryTheory.Langlands

variable (K : Card P t p m)

private def χ (Y : C) : AI (K.F.c.seq (tRight (K.horizontal Y)))
    ((tRight (wb P Y)).seq K.F.c) where
  app A := K.tensor A Y
  natural f := by simpa only [AF.map_aid] using! K.tensor_nat f (aid Y)

private def η (Y : C) (w) : AI ((K.c.H0 w).seq (tRight (K.up Y)))
    ((tRight (K.horizontal Y)).seq (K.c.H0 w)) where
  app A := (K.c.pf0 w).move A (K.s.wire Y)
  natural f := by simpa only [AF.map_aid] using! (K.c.pf0 w).natural f (aid (K.s.wire Y))

omit [Serre.Available] in
private theorem assoc (u : R.UnitForm) (B) :
    ∃ ρ : AI ((reduce u).seq (tRight B)) ((tRight B).seq (reduce u)),
      ∀ A, (red u).app A ▷ₐ B ≫ₐ (ρ.app A).hom = (red u).app (A ⊗ₒ B) := by
  refine ⟨⟨fun _ => tAssoc .., fun f => tAssoc_nat₂ ..⟩, ?_⟩
  intro A
  dsimp only [red]
  rw [wr_seq, Mor.seq_assoc, tAssoc_nat₁, ← Mor.seq_assoc]
  congr 1
  apply (tLUnit (A ⊗ₒ B)).hom_monic.cancel.mp
  rw [Mor.seq_assoc, tAssoc_tLUnit, IsoA.inv_hom, ← wr_seq, IsoA.inv_hom]
  simp

private def step (X Y) :=
  (K.up.mul (K.H ⊗ₒ X) Y).hom ≫ₐ K.up.map (tAssoc K.H X Y).hom

private theorem carry (X Y) :
    K.label X ▷ₐ K.up Y ≫ₐ ((K.η Y m).app _).hom ≫ₐ
      (K.c.H0 m).map (K.horizontal.mul X Y).hom =
    K.step X Y ≫ₐ K.label (X ⊗ₒ Y) := by
  let i := K.s.wire
  have a : (i.mul K.H X).inv ▷ₐ i Y ≫ₐ (tAssoc ..).hom ≫ₐ _ ◁ₐ (i.mul X Y).hom =
      (i.mul _ Y).hom ≫ₐ i.map (tAssoc K.H X Y).hom ≫ₐ (i.mul K.H _).inv := by
    apply (i.mul K.H (X ⊗ₒ Y)).hom_monic.cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, ← i.assoc, ← raₐ% wr_seq]
    simp
  erw [label, label, wr_seq, Mor.seq_assoc]
  change _ ≫ₐ _ ≫ₐ _ ≫ₐ (K.c.H0 m).map ((K.s.i.mul _ _).hom ≫ₐ _) = _
  rw [AF.map_seq]
  erw [← raₐ% K.good.read_pf K.pos (i X) (i Y),
    ← K.good.read_natural K.pos (i.mul X Y).hom]
  erw [raₐ% (incT _).mul_nat_right (i.mul K.H X).inv (i Y),
    ← raₐ% (incT _).map_seq (tAssoc ..).hom, ← raₐ% (incT _).map_seq,
    a, raₐ% AF.map_seq, raₐ% AF.map_seq]
  rw [step, Mor.seq_assoc]
  change _ = (_ ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc]
  rfl

private theorem seat_mul (X Y) :
    (K.seatIso.app X).hom ▷ₐ K.horizontal Y ≫ₐ ((K.χ Y).app _).hom ≫ₐ
      K.F.c.map ((wb P).mul X Y).hom =
    (K.horizontal.mul X Y).hom ≫ₐ (K.seatIso.app _).hom := by
  erw [K.seatIso.mul X Y]
  dsimp only [χ, Site.tensor, IsoA.trans_hom, AF.iso_hom, tLeft]
  erw [Mor.seq_assoc, raₐ% wr_seq_wl]
  rfl

theorem carry_cyl (Y) :
    ∃ h : K.store.Hinge K.store (tRight (wb P Y)),
      ∀ {X} (a : Sb (K.store.high X)),
        h.carry ((wb P).mul X Y) a = S.sys.ten.cyl12 Y (K.store.enter a) := by
  obtain ⟨b,r⟩ := square (K.χ Y) (assoc K.u _) (K.η Y)
    (fun _ => K.good.rad0_pf (by trivial) K.pos.le _ _)
  let g := tRight (K.up Y)
  have ex : g.Exact := tRight_exact _
  let h : K.store.Hinge K.store (tRight (wb P Y)) := ⟨g,ex,b⟩
  refine ⟨h, ?_⟩
  intro X a
  let v := (wb P).mul X Y
  have e :
      (g.iso (K.meet X)).hom ≫ₐ (h.follow v).hom =
      K.step X Y ≫ₐ (K.meet (X ⊗ₒ Y)).hom :=
    r v _ _ (K.seat_mul X Y) (K.carry X Y)
  change K.enter ((h.follow v).hom.push (g.sub a)) = S.sys.map _ (S.sys.ten.cyl _ (K.enter a))
  rw [enter, ← Mor.seq_push]
  rw [IsoA.inv_natural e.symm, AF.iso_inv, Mor.seq_push, ← ex.sub_push,
    step, Mor.seq_push, K.stamp_map, K.stamp_cyl]
  rfl

theorem stocked : K.store.Law m where
  toLaw := K.law
  ker := K.ker
  mass := K.mass
  weight {X} a := by
    change (length K.s.H).sb a = ENNReal.ofReal (rk (K.enter a))
    rw [enter, ← K.stamp_weight, Length.sb_push_monic _ (K.meet X).inv_monic]
  inf a b := by
    change K.enter _ = K.enter _ ⊓ K.enter _
    unfold enter
    rw [(K.meet _).inv_monic.push_inf, K.stamp_inf]
  map f a := by
    change K.enter (((K.j m).map _).push a) = S.sys.map _ (K.enter a)
    unfold enter
    rw [← K.stamp_map, ← Mor.seq_push, meet_inv_nat, Mor.seq_push]
  pre f a := by
    change K.enter (((K.j m).map _).pull a) = S.sys.pre _ (K.enter a)
    unfold enter
    rw [← K.stamp_pre, ← (K.meet _).pull_eq_push, ← Mor.seq_pull, ← meet_nat, Mor.seq_pull,
      (K.meet _).pull_eq_push]
  clear := K.entry_clear
  cyl := K.carry_cyl

end Card

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
