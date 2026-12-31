module

public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step.StepPack
public import OAI.NumberTheory.Langlands.TFunAcross

/-!
# Amplifier with step batteries

Use `openChart` to identify active wires with those decorated by a
battery. Using this identification we can take the step, even with
**varying** batteries (contrast `Stock.Step.amplifier`).
We then assemble the amplifier on the step pack.

As with the step itself (`Stock.StepLaw`), we work in the sound case.
We use this in the construction, not just in showing soundness:
the matching of active wires of equal length gives (via `openChart`)
the above identification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step

open CategoryTheory.Langlands

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}}
  [∀ i, Abel (H i)] [∀ i, Tensor (H i)] [∀ i, Measured (H i)]
  [∀ i, TensorMeasured (H i)] [Serre.Available.{0}]

local notation "P" => U.ranked H
local notation "sys" => WireSys.ofCategory (ULPlan.cat P)

/-! ## Cylinder calculus (adapted from `Stock.Step.StepPack`; here we have varying hearts) -/

omit [∀ i, Tensor (H i)] [∀ i, TensorMeasured (H i)] in
private theorem by_range (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    ∃ (Y : (P).cat) (f : ∀ i, Mor (Y.rep i) (X.rep i)), p = fun i => (f i).range := by
  let r := (P).rawSub X p
  exact ⟨(P).q r.obj, fun i => ((P).eval i).map r.incl, funext fun i =>
    ((P).eval_rawSub X p i).symm⟩

theorem cyl_sub_ranked (X Y : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    (sys).ten.cyl Y ((P).sub X p) =
      (P).sub (X ⊗ₒ Y) (fun i => (WireSys.ofCategory (H i)).ten.cyl (Y.rep i) (p i)) := by
  obtain ⟨Z,f,rfl⟩ := by_range X p
  change (tRight Y).sub ((P).sub X (fun i => (f i).range)) = _
  rw [ULPlan.sub_range, (tRight_exact Y).sub_range]
  change ((P).map Z X f ▷ₐ Y).range = _
  rw [← ULPlan.map_whiskerRight, ← ULPlan.sub_range]
  exact (P).sub_congr _ (fun i => ((tRight_exact (Y.rep i)).sub_range _).symm)

theorem lcyl_sub_ranked (Y X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    (sys).ten.lcyl Y ((P).sub X p) =
      (P).sub (Y ⊗ₒ X) (fun i => (WireSys.ofCategory (H i)).ten.lcyl (Y.rep i) (p i)) := by
  rw [TensorPP.lcyl, cyl_sub_ranked]
  exact ((P).sub_push (X ⊗ₒ Y) (Y ⊗ₒ X) (fun i => (tBraid (X.rep i) (Y.rep i)).hom)
    (fun i => (WireSys.ofCategory (H i)).ten.cyl (Y.rep i) (p i))).symm

theorem cyl12_sub_ranked (Z Y X : (P).cat) (p : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    (sys).ten.cyl12 Z ((P).sub (X ⊗ₒ Y) p) =
      (P).sub (X ⊗ₒ Y ⊗ₒ Z) (fun i => (WireSys.ofCategory (H i)).ten.cyl12 (Z.rep i) (p i)) := by
  rw [TensorPP.cyl12, cyl_sub_ranked]
  exact ((P).sub_push ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z)
    (fun i => (tAssoc (X.rep i) (Y.rep i) (Z.rep i)).hom)
    (fun i => (WireSys.ofCategory (H i)).ten.cyl (Z.rep i) (p i))).symm


/-! ## Identification with battery decoration -/

variable {S : I → Store.{0}} {B : ∀ i, ChartBook (S i)}
  {K : ∀ i, PackOn (B i) (H i)}
  (V : ∀ i, Amplified (K i)) [∀ i, (V i).w.Sound]
  (R : Stock.Step U (fun i => (V i).w) (fun i => (V i).scales))

local notation "Q" => U.ranked fun i => Stock.C (Packed.w (Amplified.toPacked (V i)))
local notation "G" => R.stock.F
local notation "L" => pack (U := U) fun i => Packed.small (Amplified.toPacked (V i))

variable (a : (book U B).Chart)

def exposure (i : I) :=
  ((V i).openChart (V i).matchesWires_of_sound (a i)).choose

def openBattery : AI ((tLeft ((L).bat a)).seq G) G where
  app X := (Q).iso _ _ fun i => (exposure V a i).app (X.rep i)
  natural f := by
    refine (P).natural ((tLeft ((L).bat a)).seq G) G
      (fun X => (Q).map (G ((L).bat a ⊗ₒ X)) (G X)
        (fun i => ((exposure V a i).app (X.rep i)).hom)) ?_ f
    intro X Y g
    change (G).map ((L).bat a ◁ₐ (P).map X Y g) ≫ₐ _ = _
    rw [← ULPlan.map_whiskerLeft, R.map, R.map]
    erw [← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (Q).map_congr _ _ fun i => (exposure V a i).natural _

def close {X} (p : Sb ((L).bat a ⊗ₒ X)) : Sb (G X) :=
  (openBattery V R a).across R.scales.exact p

/-- Componentwise rule. -/
theorem close_sub (X : (P).cat) (p : ∀ i, Sb ((K i).bat (a i) ⊗ₒ X.rep i)) :
    close V R a ((P).sub ((L).bat a ⊗ₒ X) p) =
      (Q).sub (G X) (fun i => (V i).amp.close (a i) (p i)) := by
  have h : (G).sub ((P).sub ((L).bat a ⊗ₒ X) p) =
      (Q).sub (G ((L).bat a ⊗ₒ X)) (fun i => (V i).w.F.sub (p i)) :=
    (P).sendFamily_sub (Q) _ _ (U.pass_ranked _ (fun i => (V i).scales)) ((L).bat a ⊗ₒ X) p
  rw [close, AI.across_apply, h]
  change ((Q).map (G ((L).bat a ⊗ₒ X)) (G X)
    (fun i => ((exposure V a i).app (X.rep i)).hom)).push _ = _
  erw [← ULPlan.sub_push]
  exact (Q).sub_congr _ fun i =>
    ((V i).openChart (V i).matchesWires_of_sound (a i)).choose_spec _

/-! ## Assembly -/

omit [∀ i, (V i).w.Sound] in
theorem small_mass : (L).Small (sys).mass :=
  fun a => (WireSys.mass_ofCategory ..).trans (small _ a)

def hide : ((sys).spectate _ (small_mass V a)).Emb R.stock.sys where
  toHom := (openBattery V R a).across R.scales.exact
  rk_app {X} p := by
    change (len _).sb (close V R a p) / R.stock.port.W = _
    rw [Stock.Sound.unit, div_one]
    exact ((openBattery V R a).len_across R.scales.exact p).trans (R.scales.len_eq _)
  app_cyl Y {X} p := by
    obtain ⟨p, rfl⟩ := (P).sub_surjective ((L).bat a ⊗ₒ X) p
    change close V R a ((sys).ten.cyl12 Y _) =
      R.stock.port.cyl Y (close V R a _)
    erw [cyl12_sub_ranked, close_sub, close_sub]
    exact ((Q).sub_congr _ (fun i => (V i).amp.close_cyl12 (a i) (Y.rep i) (p i))).trans
      (R.cyl_sub X Y _).symm

theorem close_lcyl (X : (P).cat) (p : ∀ i, Sb (X.rep i)) :
    close V R a ((sys).ten.lcyl ((L).bat a) ((P).sub X p)) =
      (Q).sub (G X) (fun i => (V i).amp.base (p i)) := by
  erw [lcyl_sub_ranked, close_sub]
  exact (Q).sub_congr _ fun i => (V i).amp.close_lcyl (a i) (p i)

variable {a}

private theorem push {X Y : (P).cat} (f : Mor X Y) (p) :
    (sys).map f p = f.push p := rfl

theorem close_install {b c} (h : (book U B).Split a b c)
    {X} (p : Sb ((L).bat b ⊗ₒ X)) :
    close V R c ((L).install sys h p) = close V R b p := by
  obtain ⟨p, rfl⟩ := (P).sub_surjective _ p
  erw [PackOn.install, push, lcyl_sub_ranked, PackOn.prepend_hom,
    pack_join, ← ULPlan.map_whiskerRight, ← ULPlan.map_tAssoc_inv,
    ← ULPlan.map_seq, ← ULPlan.sub_push, close_sub, close_sub]
  apply (Q).sub_congr_ae
  filter_upwards [split_iff.mp h] with i hi
  rw [joinRep_eq _ hi]
  exact (V i).amp.close_install hi (p i)

def amp : (sys).Amplifier L R.stock.sys where
  small := small_mass V
  base := (hide V R (book U B).empty).comp ((sys).spectateEmb _ _)
  hide := hide V R
  hide_install h _ p := close_install V R h p
  hide_lcyl a X p := by
    obtain ⟨p, rfl⟩ := (P).sub_surjective X p
    exact (close_lcyl V R a X p).trans (close_lcyl V R _ X p).symm

omit [∀ i, (V i).w.Sound] in
theorem move_sub (m) (X) (p) :
    (R.stock.ctrl.storage X).move (U.cls m) ((Q).sub (G X) p) =
      (Q).sub (G X) (fun i => ((V i).w.ctrl.storage _).move (m i) (p i)) :=
  R.move_sub ..

theorem dances : (amp V R).Dances (.id _) R.stock.ctrl.storage where
  support {X} a p := by
    obtain ⟨p, rfl⟩ := (P).sub_surjective ((L).bat a ⊗ₒ X) p
    change (R.stock.ctrl.storage X).Supports _ (close V R a _)
    erw [close_sub]
    intro m n e
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨n, rfl⟩ := U.cls_surjective n
    rw [move_sub, move_sub]
    exact (Q).sub_congr_ae _ (((U.store_agree ..).mp e).mono fun i hi =>
      (V i).dances.support (a i) (p i) hi)
  equiv {m a b} h {X} p := by
    obtain ⟨m, rfl⟩ := U.cls_surjective m
    obtain ⟨p, rfl⟩ := (P).sub_surjective ((L).bat a ⊗ₒ X) p
    change (R.stock.ctrl.storage X).move (U.cls m) (close V R a _) = close V R b _
    erw [close_sub, move_sub, PackOn.relocate, push,
      pack_ren, ← ULPlan.map_whiskerRight, ← ULPlan.sub_push, close_sub]
    apply (Q).sub_congr_ae
    filter_upwards [sends_iff.mp h] with i hi
    rw [renRep_eq _ hi]
    exact (V i).dances.equiv hi (p i)

/-- Amplification of the step with internal positions. -/
@[implicit_reducible]
def amplified : Amplified L where
  w := R.stock
  amp := amp V R
  dances := dances V R
  unit := Stock.Sound.unit
  full := by
    intro X q
    obtain ⟨q, rfl⟩ := (Q).sub_surjective (G X) q
    choose a p e using fun i => (V i).full (q i)
    exact ⟨a, _, (close_sub V R a X p).trans ((Q).sub_congr _ e)⟩

theorem sound : (amplified V R).w.Sound := R.sound

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Step
