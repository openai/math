module

public import OAI.NumberTheory.Langlands.LatticeModifications.MoveDuet
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSnapshot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Pluck
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI

/-!
# Snapshots and satellite readings
-/

@[expose] public section

noncomputable section

open OAI.AlgebraicGeometry.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast

open ArithmeticGeometry.Langlands

open CFF Wall Tags.String Berk MGL
open scoped Berk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Mast} {z : S.Timbre p}
    {D : CFF.FunctionField l.ground.k}

open _root_.OAI.NumberTheory.Langlands.Witt AG

abbrev solo (a : l.Mast) := a.shape.one a.side a.neutral
abbrev Photo (a : l.Mast) (R : Type) [CommRing R] :=
  SnapEcho p.val a.profile R
abbrev muted (a : l.Mast) := Scene.residual a.solo l.field

def still (a : l.Mast) {R : Type} [CommRing R] [ZeroCast R p.val]
    (x : a.solo.Score R) : a.Photo R :=
  SnapEcho.image (x.strings ())

lemma still_map {R R' : Type} [CommRing R] [ZeroCast R p.val]
    [CommRing R'] [ZeroCast R' p.val] (x : a.solo.Score R) (f : R →+* R') :
    a.still (x.map f) = (a.still x).map f := by
  unfold still
  rw [Shape.Score.strings_map]
  rfl

private lemma red_residualHom (x : (a.solo.rationalTags l.field.osc.ball ()).String) :
    (x.map (Scene.residualHom a.solo l.field.osc ())).snap =
      (SnapEcho.image x).map (unitBall.residue _) := by
  have h {n} {E : Type} (c : RLat n E p.val l.field.osc.ball) :
      ((Scene.residualHom a.solo l.field.osc ()).coset c).red =
      Coset.rat (unitBall.residue _) c := by
    cases c using Coset.inductionOn with | mk g =>
    rw [Tags.Hom.coset, Coset.map_mk,Coset.red_mk,Coset.rat_mk]
    congr 1
    ext e i j
    exact Frame.red_of _
  exact SnapEcho.ext (funext fun _ => h _) (funext fun _ => h _)

private lemma snap_tune (x : a.solo.Score l.field.osc.ball) :
    (x.tune.toFramed.strings ()).snap = (a.still x).map (unitBall.residue _) := by
  change (((x ()).map _).string.snap) = _
  erw [Tags.Framed.map_string]
  exact red_residualHom _

abbrev algTilt (p : Nat.Primes) : Algebra (resField (Gale.K p)) (Gale.K p) :=
  ((unitBall _).subtype.comp (CpUnram.resLift p)).toAlgebra

attribute [local instance] algTilt

lemma eval_res (v : Branch l.field.K l.ground.k D.F) :
    (unitBall.residue l.field.K).comp
      ((D.evalLocal v).toRingHom.codRestrict (unitBall _) (D.norm_evalLocal_le_one v))
    = (D.residue v.w).toRingHom := by
  apply RingHom.ext
  intro x
  calc
    _ = unitBall.residue l.field.K (CpUnram.resLift p (D.residue v.w x)) := by
      rw [RingHom.comp_apply,← sub_eq_zero,← map_sub,unitBall.residue_eq_zero]
      exact D.evalLocal_residue v x
    _ = _ := CpUnram.residue_resLift ..

variable {T : Finset D.Places} (b : Backdrop a.solo D T)

lemma snap_branch (v : Branch l.field.K l.ground.k D.F) :
    ((b.localTune v).toFramed.strings ()).snap =
    (a.still (b.sat v.w)).map (D.residue v.w).toRingHom := by
  rw [Backdrop.localTune, snap_tune, still_map, ← SnapEcho.map_comp, eval_res]

lemma still_sat_generic (w) :
    (a.still (b.sat w)).map (D.localRing w).val.toRingHom = a.still b.generic := by
  rw [← still_map]
  exact congrArg (fun y : a.solo.RatStrings D.Generic => SnapEcho.image (y ())) (b.compat w)

lemma bounded_iff_still (m) :
    b.Bounded m ↔ (a.still b.generic).Thin m := by
  unfold SnapEcho.Thin
  change _ ↔ ((b.generic ()).string.lat (Fin.last _)).Between m
  rw [Tags.Framed.string_lat, ← Tags.Framed.mk_close]
  exact ⟨fun h => h (),fun h _ => h⟩

lemma bounded_branch {m} (hb : b.Bounded m) (v : Branch l.field.K l.ground.k D.F) :
    ((b.localTune v).toFramed.strings ()).Bounded m := by
  change ((b.localTune v).toFramed.strings ()).snap.Thin _
  rw [snap_branch]
  apply SnapEcho.Thin.map
  rw [← SnapEcho.map_thin (f := (D.localRing v.w).val.toRingHom)
    Subtype.val_injective,still_sat_generic]
  exact (bounded_iff_still b m).mp hb

/-- Compatibility with projection to a duet. -/
lemma snap_note {r : Bool → D.Places} {y : a.Photo (Duet.ring r)}
    (hy : a.still b.generic = y.map (Duet.ring r).val.toRingHom)
    (v : Branch l.field.K l.ground.k D.F) {i} (hw : v.w = r i) :
    ((b.localTune v).toFramed.strings ()).snap = y.map (Duet.note r i).toRingHom := by
  have e : a.still (b.sat (r i)) = y.map (Duet.germ r i).toRingHom := by
    apply SnapEcho.map_injective (f := (D.localRing _).val.toRingHom) Subtype.val_injective
    rw [still_sat_generic,hy,← SnapEcho.map_comp]
    rfl
  rw [snap_branch,hw,e,← SnapEcho.map_comp]
  rfl

lemma spread_photo [SpreadAPI] {y : a.Photo D.Generic} (h : y.Genuine l.perm)
    (w : D.Places) :
    ∃ T, w ∉ T ∧ ∃ b : Backdrop a.solo D T, a.still b.generic = y := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨T,hw,b,hb⟩ := SpreadAPI.spread (S := a.solo) D (fun _ => x) w
  exact ⟨T,hw,b,by unfold still; rw [hb]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.Reading

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  {b : Backdrop S D T} {Γ : CFF.Frame F.K U A} {h : T ⊆ U}

lemma eval_off {x : (Scene.residual S F).Path A} (hx : b.Reading Γ h x.tune)
    {z} (hw : (Γ.branch z).w ∉ T) :
    x.evalTune z = (b.localTune (Γ.branch z)).mer := by
  refine (hx.reads_eval z).unique ?_
  rw [← b.evalSat_off _ _ hw]
  exact b.localTune_reads _
