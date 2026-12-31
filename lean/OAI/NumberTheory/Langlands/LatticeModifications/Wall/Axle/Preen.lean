module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink
public import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Open deformation by preserving ink
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {m : ℕ} [NeZero m] {A B : R.Alg}

namespace Preen

lemma pos (m : ℕ) [NeZero m] : (0 : ℕ∞) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

def scan (w : R.Jet m A) : A := core.proj R.p A (JetRing.residue (pos m) w)

lemma scan_unit (w : R.Jet m A) : IsUnit (scan w) ↔ IsUnit w := by
  rw [JetRing.isUnit_iff (pos m) w]
  exact ⟨core.isUnit_of_proj _,fun h => h.map _⟩

lemma scan_map (w : R.Jet m A) (r : A ⟶ B) : r (scan w) = scan (R.jetMap m r w) := by
  unfold scan Ground.jetMap
  rw [JetRing.residue_eq,JetRing.residue_eq, JetRing.coeff_map]
  exact (ConcreteCategory.congr_hom (core.map_proj _ r) _).symm

def gleam (q : S.inputs A) (c : S.Actor m A) : A :=
  scan (Ink.tint (Ink.near (S.tags m q) (Ink.draw c)))

lemma gleam_map (q : S.inputs A) (c : S.Actor m A) (r : A ⟶ B) :
    r (gleam q c) = gleam (S.inputs.map r q) (Actor.map r c) := by
  unfold gleam Actor.map
  rw [scan_map, Ink.map_tint,
    Ink.map_near _ (t := S.tags m q) (t' := S.tags m (S.inputs.map r q)) (fun _ => R.map_tag ..),
    Ink.draw_map]

lemma fills (q : S.inputs A) (c : S.Actor m A) :
    (∃ a : S.Actor m A, a.Fits q ∧ Ink.draw a = Ink.draw c) ↔ IsUnit (gleam q c) := by
  rw [gleam,scan_unit]
  exact Ink.draw_range ..

def polish (q : S.inputs A) (c : S.Actor m A) (h : IsUnit (gleam q c)) : S.Actor m A :=
  ((fills q c).mpr h).choose

variable {q : S.inputs A} {c : S.Actor m A}

lemma polish_fits (h) : (polish q c h).Fits q := ((fills q c).mpr h).choose_spec.1

lemma polish_ink (h) : Ink.draw (polish q c h) = Ink.draw c :=
  ((fills q c).mpr h).choose_spec.2

lemma unchanged (hc : c.Fits q) (h) : polish q c h = c :=
  Ink.draw_inj (polish_fits h) hc (polish_ink h)

lemma polish_map (h) (r : A ⟶ B) {b p} (actor : Actor.map r c = b)
    (query : S.inputs.map r q = p) (i) :
    Actor.map r (polish q c h) = polish p b i := by
  subst b p
  apply Ink.draw_inj ((polish_fits h).map r) (polish_fits i)
  rw [polish_ink,Actor.map,Ink.draw_map,polish_ink,Ink.draw_map]

end Preen

variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}

open Preen Heat

variable [NeZero Z.level]

def rotor (c : S.Actor Z.level R.home) (x : heat b Z A) : S.Actor Z.level A :=
  Actor.map (fromBase A) c * (wingActor _ (Heat.wing.app x))⁻¹

variable (T : Trait S) (c : S.Actor Z.level R.home)

lemma rotor_map (x : heat b Z A) (r : A ⟶ B) :
    Actor.map r (rotor c x) = rotor c ((heat b Z).map r x) := by
  rw [rotor,map_mul,← Actor.map_comp,map_inv,map_wingActor,rotor,
    Heat.wing.naturality,fromBase_comp]

lemma rotor_home (x : heat b Z R.home) :
    rotor c x = c * (wingActor _ (Heat.wing.app x))⁻¹ := by
  rw [rotor,fromBase_baseAlg,Actor.map_id]

abbrev dust : heat b Z ⟶ S.inputs := time ≫ T.input

def brightness : (QC.unit (heat b Z)).Sec where
  eval x := gleam ((dust T).app x) (rotor c x)
  naturality r h := by
    subst h
    change r _ = _
    rw [gleam_map,rotor_map,(dust T).naturality]

def spunUp (x : heat b Z A) (h : IsUnit ((brightness T c).eval x : A)) : Z.space A :=
  Z.lift ((dust T).app x) (polish _ (rotor c x) h) (left.app x) (polish_fits h) (T.allowed _)

lemma spunUp_map (x : heat b Z A) (r : A ⟶ B) (h k) :
    Z.space.map r (spunUp T c x h) = spunUp T c ((heat b Z).map r x) k := by
  erw [spunUp,Z.map_lift]
  have q := ((dust T).naturality r x).symm
  exact Z.lift_congr q (polish_map _ r (rotor_map c x r) q _) (left.naturality ..).symm

lemma spunUp_special (hc : c.Fits 0) {x : heat b Z R.home}
    (t : time.app x = (0 : R.Coord _)) :
    spot x ∈ (brightness T c).nonvanishing ∧
    ∀ h, spunUp T c x h = spun hc x := by
  have q : (dust T).app x = 0 := by rw [dust,comp_app,t,T.input_zero]
  have fit : (rotor c x).Fits ((dust T).app x) := by
    rw [rotor_home,q]
    exact hc.mul (wing_fits _ _).inv
  constructor
  · rw [spot_point]
    exact ((brightness T c).away_mem_function _).mpr ((fills _ _).mp ⟨_,fit,rfl⟩) _
  · intro h
    exact Z.lift_congr q ((unchanged fit h).trans (rotor_home c x)) rfl

lemma whisk : Whisk b Z T := by
  intro d hd x t s op mem
  let l := brightness (b := b) (Z := Z) T d
  let V := (heat b Z).onSet (s ∩ l.nonvanishing)
  have o : OpenImm V.ι := openImm_onSet
    (op.inter (l.isOpen_nonvanishing (QC.unit_isLine _).isBundle))
  let f : V.space ⟶ Z.space := {
    app v := spunUp T d v.1 ((l.away_mem_function _).mp (fun p => (v.2 p).2))
    naturality r v := (spunUp_map ..).symm }
  have st {D} (v : V.space D) : Stir T (left.app (V.ι.app v)) (f.app v) :=
    ⟨_,_,rfl⟩
  have m : V.mem x := by
    intro p
    rw [show p = ⊥ from Subsingleton.elim .., ← spot_point]
    exact ⟨mem,(spunUp_special T d hd t).1⟩
  refine ⟨⟨_,_,o,f,st⟩,⟨x,m⟩,rfl,fun v => ?_,fun v h => (spunUp_special T d hd h).2 _⟩
  rw [spot_point]
  exact (v.2 ⊥).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
