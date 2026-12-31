module

public import OAI.NumberTheory.Langlands.Zip
public import OAI.NumberTheory.Langlands.Cloud.Cylinder

/-! Projection deficit scales under spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

open LatticeModifications Place Cloud Display Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} {t : Timbral m} {v : t.Valid}
variable {a : Band (chart p)} {c : Cabin} {L : Lens}
variable (s : t.Probe v a c L)

attribute [local irreducible] Display.Rig.actor

variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)
variable {X Y : (t.root a c).armor.B.N}

variable (Z : (t.root a c).armor.B.N)

abbrev pmCylCut (p : Sb (((t.root a c).armor.eye g).eval X)) :
    Sb (((t.root a c).armor.eye g).eval (X ⊗ₒ Z)) :=
  (t.actor a c).op.pmCyl (X := X) Z p

lemma pmLeak_cyl (r : s.readout.PMStretch Z) (p q) :
    s.pmLeak w (X ⊗ₒ Z) (pmCylCut Z p) (pmCylCut Z q) =
      (t.root a c).armor.B.rank Z * s.pmLeak w X p q := by
  let A := (t.actor a c).op
  let T := s.readout
  change gap (T.tintWash l _ (A.pmCyl (X := X) Z p))
      (L.A.pmDown w (T.tintWash g _ (A.pmCyl (X := X) Z q))) = _
  erw [r.tint (X := X), r.tint (X := X), r.lower (X := X)]
  exact r.gap_image (X := X) _ _

lemma pmCylPassive (f : Mor X Y) :
    pmCylCut Z (((t.root a c).armor.eye g).eval.map f).range =
      (((t.root a c).armor.eye g).eval.map (f ▷ₐ Z)).range := by
  let B := (t.root a c).armor.B
  erw [← Bench.Eye.map_passive, ← Bench.Eye.map_passive, ← B.A.wr_passive]
  let := (t.root a c).minusQ
  exact (t.actor a c).op.pmCyl_range (B.F.map f) Z

lemma pmBreak_right (r : s.readout.PMStretch Z) (f : Mor X X) :
    s.pmBreak w (f ▷ₐ Z) =
      (t.root a c).armor.B.rank Z * s.pmBreak w f := by
  have h := s.pmLeak_cyl w Z r
    (((t.root a c).armor.eye l).eval.map f).range
    (((t.root a c).armor.eye g).eval.map f).range
  rw [pmCylPassive, pmCylPassive] at h
  exact h

abbrev pmHolds (d : ℝ) (i : IsoA X Y) :=
  (t.medium v a c d).admits ((t.root a c).armor.B.F.iso i)

private lemma plate_iso (f : Mor X X) (h : Mor Y Y)
    (i : IsoA X Y) (eq : f ≫ₐ i.hom = i.hom ≫ₐ h) (ok : pmHolds (v := v) l i) :
    ((s.film l).sp ((t.root a c).armor.B.F.map i.hom)).push (s.pmPlate l f) =
      s.pmPlate l h := by
  refine ((s.film l).iso_push ok _).trans (congrArg _ ?_)
  let E := ((t.root a c).armor.eye l).eval
  have ep : (E.map i.hom).Epic := (E.iso i).hom_epic
  change (E.map i.hom).push (E.map f).range = (E.map h).range
  rw [← Mor.range_seq, ← E.map_seq, eq, E.map_seq, Mor.range_seq, ep.range, Mor.push_top]

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma pmGap_iso {C : Ac} [Abel C] [Measured C] {X Y : C}
    (i : IsoA X Y) (p q : Sb X) :
    gap (i.hom.push p) (i.hom.push q) = gap p q := by
  apply le_antisymm (Mor.gap_push ..)
  simpa only [← Mor.seq_push, i.hom_inv, Mor.aid_push] using
    i.inv.gap_push (i.hom.push p) (i.hom.push q)

lemma pmBreak_iso (f : Mor X X) (h : Mor Y Y)
    (i : IsoA X Y) (eq : f ≫ₐ i.hom = i.hom ≫ₐ h)
    (ok : pmHolds (v := v) l i) (ok' : pmHolds (v := v) g i) :
    s.pmBreak w f = s.pmBreak w h := by
  rw [pmBreak, pmBreak, ← s.plate_iso _ _ _ eq ok, ← s.plate_iso _ _ _ eq ok',
    s.pmLower_push w ((t.root a c).armor.B.F.map i.hom) ok.1 ok'.1]
  exact (pmGap_iso ((s.film l).iso ok) ..).symm

lemma pmBreak_left (r : s.readout.PMStretch Z) (f : Mor X X) :
    s.pmBreak w (Z ◁ₐ f) = (t.root a c).armor.B.rank Z * s.pmBreak w f := by
  have ok (d : ℝ) : pmHolds (v := v) d (tBraid Z X) :=
    ⟨(t.medium v a c d).braid Z X, (t.medium v a c d).braid_inv Z X⟩
  exact (s.pmBreak_iso w _ _ _ (tBraid_nat _ f) (ok _) (ok _)).trans (s.pmBreak_right w Z r f)


lemma pmMiss_cyl (r : s.readout.PMStretch Z) (f : Mor X Y)
    (ok : pmFits (v := v) g f) (p q) :
    (s.film g).pmMiss (f ▷ₐ Z) (pmCylCut Z p) (pmCylCut Z q) =
      (t.root a c).armor.B.rank Z * (s.film g).pmMiss f p q := by
  let B := (t.root a c).armor.B
  let A := (t.actor a c).op
  let u := B.F.map f
  let T := s.readout
  let α := (s.film g).sp u
  let β := (s.film g).sp (B.A.wr u Z)
  have vp := s.rel ((t.medium v a c g).wr ok Z)
  have map (P) :
      β.push (T.tintWash g _ (A.pmCyl (X := X) Z P)) =
        r.image (X := Y) (α.push (T.tintWash g X P)) := by
    refine (congrArg β.push (r.tint P)).trans ?_
    apply r.push (s.rel ok)
    exact A.R.coeff_wr (X := X) (Y := Y) u Z g ▸ vp
  unfold Coat.Film.pmMiss
  rw [← B.A.wr_passive]
  let G := fun (p q : Sb ((s.film g).v (Y ⊗ₒ Z))) => gap p q
  exact (congrArg₂ G (r.tint (X := Y) q) (map p)).trans (r.gap_image _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

open ArithmeticShtukas
open scoped Ac

variable {b : Bench} {C D : Heart} {e : b.Eye C} {d : Medium b.A}
variable (z : Film e d D) {X Y X' Y' : b.N}

lemma pmMiss_congr
    (i : IsoA X X') (j : IsoA Y Y') (oi : d.admits (b.F.iso i)) (oj : d.admits (b.F.iso j))
    (f : Mor X Y) (g : Mor X' Y')
    (ok : d.ok (b.F.map f)) (ok' : d.ok (b.F.map g))
    (sq : i.hom ≫ₐ g = f ≫ₐ j.hom)
    {p q p' q'} (ep : (e.eval.map i.hom).push p = p')
    (eq : (e.eval.map j.hom).push q = q') :
    z.pmMiss g p' q' = z.pmMiss f p q := by
  have h : z.sp (b.F.iso i).hom ≫ₐ z.sp (b.F.map g) =
      z.sp (b.F.map f) ≫ₐ z.sp (b.F.iso j).hom := by
    rw [← z.seq oi.1 ok', ← z.seq ok oj.1]
    exact congrArg z.sp ((b.F.map_seq ..).symm.trans ((congrArg b.F.map sq).trans (b.F.map_seq ..)))
  replace ep : (e.map (b.F.iso i).hom).push p = p' := ep
  replace eq : (e.map (b.F.iso j).hom).push q = q' := eq
  rw [pmMiss, pmMiss, ← ep, ← eq, ← z.iso_push oi, ← z.iso_push oj, ← Mor.seq_push,
    h, Mor.seq_push]
  exact Timbral.Probe.pmGap_iso (z.iso oj) ..

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
