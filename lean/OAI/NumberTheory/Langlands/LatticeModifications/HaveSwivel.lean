module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Swatch
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Pad
import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Scale

/-! # Re-cutting the ordered scan -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Coil Digit Plate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {i : S.Leg}


variable {x : q.Site s} {y : q'.Site t} {d e : S.Dial}

lemma at_label (he : x.label = y.label) : x.plate.h = y.plate.h := by
  exact congrArg (fun z => (MGL.toAuto_surjective z).choose) he

lemma at_aux {b} (he : x.string.aux b = y.string.aux b) :
    x.plate.aux b = y.plate.aux b := by
  exact congrArg (fun z => (Coset.mk_surjective z).choose ()) he

lemma same_path (hs : q.Same s q' t) (hi : Ident x.string y.string)
    (he : x.label = y.label) (d b j) :
    x.path d b j = y.path d b j := by
  have ha : q.arr s = q'.arr t := by
    unfold arr QuakeShape.arr
    congr 1
    · exact hs.order
    · exact hs.step
  have hv r r' (h : r.val = r'.val) :
      x.plate.vertex r = y.plate.vertex r' := by
    exact congrArg (fun z => (Coset.mk_surjective z).choose) (hi.lat _ _ h)
  have hz : x.plate.z = y.plate.z := by
    dsimp only [Site.plate,plate]
    rw [hs.tag]
  suffices h : x.plate.traj d b = y.plate.traj d b from congrArg (Traj.shift · j) h
  cases b with
  | some i =>
    have hm : x.plate.auxM d i = y.plate.auxM d i := by
      funext u
      rw [auxM,auxM,hz,auxAt,auxAt,at_aux (hi.aux i)]
    rw [Plate.traj,Plate.traj,hm]
  | none =>
    have hc : x.plate.degree = y.plate.degree := by
      refine congrArg vertexDeg (hv _ _ ?_)
      exact congrArg (fun a => a.profile.word.length) ha
    have hΛ : x.plate.mainΛ d = y.plate.mainΛ d := by
      rw [mainΛ,mainΛ,adjust,adjust,hc,at_label he,hs.step]
    have hm : x.plate.mainM d = y.plate.mainM d := by
      funext u
      have h₁ := congrArg (fun a => (Cursor.main a p d u).2.1.val) ha
      have h₂ := congrArg (fun a => (Cursor.main a p d u).2.2.val) ha
      rw [mainM,mainM,mainRat,mainRat,hz, at_label he, mainAt,mainAt,hv _ _ h₁,hv _ _ h₂]
      rfl
    rw [Plate.traj,Plate.traj,Plate.main,Plate.main,hΛ,hm]


open Matrix Period

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sc_real (p : Nat.Primes) (k : ℤ) :
    castQ ℝ (scale p ι ^ k) = swell _ (.ofAdd (k * logP p)) := by
  rw [map_zpow, ← zsmul_eq_mul, ofAdd_zsmul, map_zpow]
  suffices castQ ℝ (scale p ι) = swell _ (.ofAdd (logP p)) by rw [this]
  apply Units.ext
  change (algebraMap ℚ ℝ).mapMatrix _ = Matrix.scalar ι (Real.exp (logP p))
  rw [scale_val,exp_logP,map_natCast,map_natCast]

lemma sc_rat (p : Nat.Primes) (k : ℤ) :
    Fr.rat (castQ ℚ_[p.val] (scale p ι ^ k)) =
      GeneralLinearGroup.scalar _ ((pTag p).z ^ k) := by
  have h : castQ ℚ_[p.val] (scale p ι) = uniform p ι := by
    apply Units.ext
    rw [uniform_val]
    change (algebraMap ℚ _).mapMatrix _ = _
    rw [scale_val,map_natCast]
  rw [map_zpow,map_zpow,h,rat_uniform,map_zpow]

end


variable (hs : Rotate i q s q' t) (hi : Rolls i x.string y.string)
  (he : x.label = y.label) (h : Swatch p i d e)
include hs hi he h

local notation "g" => (scale p S.Main ^ (-(d.total i : ℤ)))

lemma adjust_roll : y.plate.adjusted e = x.plate.adjusted d := by
  have ha : y.plate.adjust e = x.plate.adjust d := by
    rw [adjust,adjust,at_label he,degree_rolls hs hi,h.bias hs]
    push_cast; ring
  rw [adjusted,adjusted,ha,at_label he]

lemma gauge_roll [HaveRep] :
    (x.plate.mainΛ d).Gauge (y.plate.mainΛ e) p g := by
  constructor
  · intro r _ hr
    let r' : Nat.Primes := ⟨r,Fact.out⟩
    refine ((away_scale _).zpow _ r hr).trans ?_
    rw [main_fin _ _ r',main_fin _ _ r',at_label he]
  · have h' : e.mainScale = (((-↑(d.total i)) : ℤ) : ℝ) * logP p + d.mainScale := by
      unfold Dial.mainScale
      rw [h.mainR]; push_cast; ring
    rw [Period.trans,main_real,main_real,adjust_roll hs hi he h,sc_real,inv_inv,
      h',ofAdd_add,map_mul,mul_assoc (_⁻¹),mul_assoc (swell _ _),inv_mul_cancel]

set_option backward.isDefEq.respectTransparency.types false in
omit he in
lemma aux_roll (b) :
    x.plate.traj d (some b) = y.plate.traj e (some b) := by
  have hm : x.plate.auxM d b = y.plate.auxM e b := by
    funext u
    rw [auxM,auxM,h.aux hs x y]
    simp only [Cursor.aux,h.a₁,h.a₂, auxAt,at_aux (hi.aux b)]
  rw [Plate.traj,Plate.traj,auxΛ,auxΛ,h.auxR,hm]


variable (hr : Cursor.Ready (q.arr s) p d) (hr' : Cursor.Ready (q'.arr t) p e)
  [HaveBridge]
include hr hr'

omit he in
lemma main_roll (u r) :
    Fr.Mate r (x.plate.mainAt (Cursor.main (q.arr s) p d u))
      (y.plate.mainAt (Cursor.main (q'.arr t) p e u)) := by
  have h₁ := rotate_at hs hi (hr.read u).std (hr'.read u).std (h.std hs)
  have h₂ := rotate_at hs hi (hr.read u).dual (hr'.read u).dual (h.dual hs)
  have hx : q.Presents x.plate x.string := q.presents_plate ..
  have hy : q'.Presents y.plate y.string := q'.presents_plate ..
  rw [← hx.vertex, ← hy.vertex,crook_mk,crook_mk] at h₁ h₂
  rw [mainAt,mainAt,l.bridge.twist_combine,l.bridge.twist_combine,mate_combine]
  exact ⟨Coset.Close.mate (congrArg (Coset.reduce _) h₁),
    Coset.Close.mate (congrArg (Coset.reduce _) h₂)⟩

lemma mate_roll (u r) :
    Fr.Mate r (Fr.rat (castQ ℚ_[p.val] g) * x.plate.mainM d u) (y.plate.mainM e u) := by
  rw [sc_rat,mainM,mainM,mainRat,mainRat,at_label he,← mul_assoc,← mul_assoc,
    GeneralLinearGroup.scalar_commute,mul_assoc _ _ (GeneralLinearGroup.scalar _ _),
    ← map_mul,zpow_neg,zpow_natCast,← inv_pow,h.coil hs x y]
  exact (main_roll hs hi h hr hr' u r).left _


lemma rotate_path [HaveRep] (b j) :
    (x.path d b j).Fully (y.path e b j) 1 := by
  cases b with
  | some b =>
    change Traj.Fully ((x.plate.traj d _).shift j) ((y.plate.traj e _).shift j) 1
    rw [aux_roll hs hi h b]
    exact .refl _
  | none =>
    have hh := gauge_roll hs hi he h
    have hm := mate_roll hs hi he h hr hr'
    exact fun _ => ⟨g, ⟨hh.1, fun u _ => (hm (u+j) _).1, fun u _ => (hm (u+j) _).2⟩,hh.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup.Scope.Quake

public theorem haveSwivel [HaveBridge] [HaveRep] : HaveSwivel where
  laws _ := {
    same := fun hs _ _ hi he _ _ _ => by rw [same_path hs hi he]; exact .refl _
    rotate := fun hs _ _ hi he _ _ hw _ hr hr' => rotate_path hs hi he (swatch hw _) hr hr'
  }

end OAI.NumberTheory.Langlands.LatticeModifications
