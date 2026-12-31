module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Regatta
public import OAI.NumberTheory.Langlands.PMAltitude
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Launch
import OAI.NumberTheory.Langlands.Zip

/-!
# Two widths: price a projection of a wide cut

Work after specialization. A projection splits off one component
(the head), respecting reduction and the joint high regions. We want
to price the gap in the head, between its high region and what we
reach there from a joint cut at the wide level.

* `pmRaw_split`: rank-nullity in raw lengths for width reduction.
* `pmRaw_proj`: charge the wide projected gap to the narrow one
  plus the reduction deficit of the joint high region, if the two
  joint codimensions agree.
* The latter condition is automatic here by lifting the cut
  exactly **before** specialization.

Application: annual estimate `wide_miss_le` for a trigger used
at the wider season.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud)
variable {l g : {x : ℝ // 0 < x}} (w : l ≤ g)
variable {X Y : A.N}

variable (l) in
def pmRaw (P Q : Sb (A.W.aperture l X)) := l.val * gap P Q

lemma pmRaw_spread (P Q : Sb (A.W.aperture l X)) :
    A.pmRaw l P Q = gap (A.spread l X P) (A.spread l X Q) := by
  rw [pmRaw, pmGap, mul_div_cancel₀ _ l.property.ne']

lemma pmRaw_gc (P : Sb (A.W.aperture g X)) (Q) :
    A.pmRaw l (A.pmDown w P) Q = A.pmRaw g P (A.pmBack w Q) := by
  rw [pmRaw_spread, pmRaw_spread, spread_pmDown, spread_pmBack, Mor.gap_gc]

omit [Wires.ExtensionKit] in
lemma pmRaw_sub {P Q : Sb (A.W.aperture l X)} (h : Q ≤ P) :
    A.pmRaw l P Q = A.pmRaw l P ⊥ - A.pmRaw l Q ⊥ := by
  simp only [pmRaw, gap, inf_of_le_right h, inf_bot_eq, Sb.rk_bot, sub_zero, mul_sub]

lemma pmRaw_split {J C : Sb (A.W.aperture g X)} (h : C ≤ J) :
    A.pmRaw g J C =
      A.pmRaw l (A.pmDown w J) (A.pmDown w C) + A.pmRaw g (J ⊓ A.pmBack w ⊥) C := by
  rw [A.pmRaw_sub (A.pmDown_mono w h), pmRaw_gc, pmRaw_gc]
  let k := A.pmBack (X := X) w ⊥
  have e : J ⊓ k ⊓ C = C ⊓ k := by rw [inf_comm, ← inf_assoc, inf_of_le_left h]
  simp only [pmRaw, gap]
  rw [e, inf_of_le_right h, ← mul_sub, ← mul_add]
  congr 1
  abel

/-- Nested cuts in regions, respecting reduction and having equal cost. -/
structure PMBudget (J C : Sb (A.W.aperture l X)) (J' C' : Sb (A.W.aperture g X)) : Prop where
  h : C ≤ J
  h' : C' ≤ J'
  rJ : A.pmDown w J' ≤ J
  rC : A.pmDown w C' ≤ C
  cost : A.pmRaw g J' C' = A.pmRaw l J C

/-- Cost identity for the kernel part of the wide gap.
Pay additionally for any failure to reach the narrow cut;
the total fits in the joint-high deficit. -/
lemma pmRaw_budget {J C : Sb (A.W.aperture l X)} {J' C' : Sb (A.W.aperture g X)}
    (b : A.PMBudget w J C J' C') :
    A.pmRaw l C (A.pmDown w C') + A.pmRaw g (J' ⊓ A.pmBack w ⊥) C' =
      A.pmRaw l J (A.pmDown w J') := by
  obtain ⟨h,h',rJ,rC,cost⟩ := b
  rw [A.pmRaw_split w h', A.pmRaw_sub (A.pmDown_mono w h'), A.pmRaw_sub h] at cost
  rw [A.pmRaw_sub rJ, A.pmRaw_sub rC]
  linarith only [cost]

lemma pmRaw_proj
    {J C : Sb (A.W.aperture l X)} {J' C' : Sb (A.W.aperture g X)}
    (b : A.PMBudget w J C J' C')
    {p : Mor (A.W.aperture l X) (A.W.aperture l Y)}
    {p' : Mor (A.W.aperture g X) (A.W.aperture g Y)}
    {s : Mor (A.W.aperture l Y) (A.W.aperture l X)}
    {s' : Mor (A.W.aperture g Y) (A.W.aperture g X)}
    (sec : s' ≫ₐ p' = aid _)
    (rp : ∀ T, A.pmDown w (p'.push T) = p.push (A.pmDown w T))
    (rs : ∀ T, A.pmDown w (s'.push T) = s.push (A.pmDown w T))
    {H H'} (pJ : p.push J ≤ H) (pJ' : p'.push J' ≤ H') (sH' : s'.push H' ≤ J') :
    A.pmRaw g H' (p'.push C') ≤
      A.pmRaw l H (p.push C) + A.pmRaw l J (A.pmDown w J') := by
  have lift {T U} (h : s'.push T ≤ U) : T ≤ p'.push U := by
    simpa only [← Mor.seq_push, sec, Mor.aid_push] using p'.push_mono h
  have rH : A.pmDown w H' ≤ H := by
    refine (A.pmDown_mono w (lift sH')).trans ?_
    rw [rp]
    exact (p.push_mono b.rJ).trans pJ
  have kernel : H' ⊓ A.pmBack w ⊥ ≤ p'.push (J' ⊓ A.pmBack w ⊥) := by
    refine lift (le_inf ((s'.push_mono inf_le_left).trans sH') ((A.pmDown_le w).mp ?_))
    rw [rs, le_bot_iff.mp ((A.pmDown_le w).mpr inf_le_right), Mor.push_bot]
  rw [A.pmRaw_split w ((p'.push_mono b.h').trans pJ'), rp,
      ← A.pmRaw_budget w b, ← add_assoc]
  apply add_le_add
  · unfold pmRaw
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ l.property.le
    exact (gap_mono_left rH _).trans
      ((gap_triangle _ _ _).trans (add_le_add le_rfl (p.gap_push ..)))
  · exact mul_le_mul_of_nonneg_left
      ((gap_mono_left kernel _).trans (p'.gap_push ..)) g.property.le

lemma pmBudget_lift
    {J C : Sb (A.W.aperture l X)} {J' : Sb (A.W.aperture g X)}
    (h : C ≤ J) (r : A.pmDown w J' = J) :
    A.PMBudget w J C J' (J' ⊓ A.pmBack w C) := by
  refine ⟨h, inf_le_left, r.le, (A.pmDown_le w).mpr inf_le_right, ?_⟩
  rw [← r, pmRaw_gc]
  simp only [pmRaw, gap, ← inf_assoc, inf_idem]

namespace Spree

variable {A} {B : Cloud} {F : AF A.N B.N}
variable (s : A.Spree B F)

lemma pmRaw_tint {J C : Sb (A.W.aperture l X)} (h : C ≤ J) :
    B.pmRaw l (s.tintWash l X J) (s.tintWash l X C) = s.scale * A.pmRaw l J C := by
  simp only [pmRaw, gap]
  rw [inf_of_le_right ((s.tintWash l X).monotone h), inf_of_le_right h,
      RankMono.rk_apply, RankMono.rk_apply, ← mul_sub, mul_left_comm]
  rfl

lemma pmBudget_tint {J C : Sb (A.W.aperture l X)} {J' C' : Sb (A.W.aperture g X)}
    (b : A.PMBudget w J C J' C') :
    B.PMBudget w (s.tintWash l X J) (s.tintWash l X C) (s.tintWash g X J') (s.tintWash g X C') := by
  refine ⟨(s.tintWash l X).monotone b.h, (s.tintWash g X).monotone b.h',
          s.pmDown_tint w b.rJ, s.pmDown_tint w b.rC, ?_⟩
  rw [s.pmRaw_tint b.h', s.pmRaw_tint b.h, b.cost]

end Spree
end OAI.NumberTheory.Langlands.Cloud

/-! Wide projected price at a specialization pose -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

open scoped Ac

variable {b : Bench} {C D : Heart} {e : b.Eye C} {d : Medium b.A}
variable (z : Film e d D) {X Y : b.N}

lemma pmSection {π : Mor X Y} {i : Mor Y X}
    (hp : d.ok (b.F.map π)) (hi : d.ok (b.F.map i))
    (sec : i ≫ₐ π = aid _) :
    z.sp (b.F.map i) ≫ₐ z.sp (b.F.map π) = aid _ := by
  rw [← z.seq hi hp, ← b.F.map_seq, sec, b.F.map_aid, z.id]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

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

abbrev pmRegion (d : {x : ℝ // 0 < x}) (u : Mor X X) :=
  (((t.root a c).armor.eye d).eval.map u).range

/-- Specialize the two-width estimate to the case of high regions
given by endomorphisms. We allow the regions on Y to be presented
differently (equal regions). -/
lemma pmWide
    (u : Mor X X) (v' : Mor Y Y) (π : Mor X Y) (i : Mor Y X)
    (sec : i ≫ₐ π = aid _) (pJ : u ≫ₐ π = π ≫ₐ v') (iH : v' ≫ₐ i = i ≫ₐ u)
    (pl : pmFits (v := v) l π) (pg : pmFits (v := v) g π)
    (il : pmFits (v := v) l i) (ig : pmFits (v := v) g i)
    (C C') (h : C ≤ pmRegion l u)
    (r : (t.actor a c).op.pmDown (X := X) w (pmRegion g u) = pmRegion l u)
    (lift : C' = pmRegion g u ⊓ (t.actor a c).op.pmBack (X := X) w C)
    (H H') (e : pmRegion l v' = H) (e' : pmRegion g v' = H') :
    g.val * (s.film g).pmMiss π C' H' ≤
      l.val * ((s.film l).pmMiss π C H + s.pmBreak w u) := by
  subst H H' C'
  rw [mul_add]
  exact L.A.pmRaw_proj (X := s.F X) (Y := s.F Y) w
    (s.readout.pmBudget_tint (X := X) w ((t.actor a c).op.pmBudget_lift w h r))
    ((s.film g).pmSection pg ig sec)
    (s.pmLower_push w _ pl pg)
    (s.pmLower_push w _ il ig)
    ((s.film l).pmPlate_map _ pl pJ)
    ((s.film g).pmPlate_map _ pg pJ)
    ((s.film g).pmPlate_map _ ig iH)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Regatta
open Filter LatticeModifications Place Supply PIT
open scoped Ac

attribute [local irreducible] Display.Rig.actor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable {a : Arena x t s U f D ι}

variable (z : a.Regatta) {G : I → ℝ} (w : a.Wider G)
variable (e : Bool) (spin : x.Orbit) (i : I)

/-- Charge the projected miss from stow at the wide width
to the ordinary miss plus joint high-region deficit.
Costs here are raw, i.e., multiplied by respective level. -/
lemma wide_miss_le :
    (Cloud.normalize (G i)).val *
      (a.pmView e spin i (Cloud.normalize (G i))).pmMiss (X := z.room i)
        (Y := (z.head i).wire) (z.short.pr i) (z.stow w i) (z.rawHead G i) ≤
    (a.j.level i).val * (z.miss e spin i + z.deficit w e spin i) := by
  let v := a.pmStore a.j.L i
  let v' := a.pmStore G i
  let b := v.deck (z.load i)
  let j := z.c.captain
  let h := fun k => v.wheel (z.load i k)
  exact (a.pmProbe e spin i).pmWide (w i) (X := z.room i) (Y := (z.head i).wire)
    (b.pmZip b h) (h j) (b.proj j) (b.incl j)
    (b.diag j) (b.pmZip_proj b h j) (b.pmZip_incl b h j).symm
    (z.pr_ink a.j.L i) (z.pr_ink G i)
    (v.incl z.c.crewIndex _ j) (v'.incl z.c.crewIndex _ j)
    (z.hold i) (z.stow w i) (z.short.hold_le i) (z.down_high w i) rfl
    (z.rawHead a.j.L i) (z.rawHead G i)
    (v.wheel_range (a.chamber a.j.L i) (z.load i j))
    (v'.wheel_range (a.chamber G i) (z.load i j))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Regatta
