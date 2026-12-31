module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Shim
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Opposite
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-! # Changing the marking -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Period Digit Matrix

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

namespace Plate

variable (X : l.Plate a s) (d : S.Dial) (w : l.Window)

def remount : l.Plate a s where
  h := X.h * l.shim w
  z := X.z
  vertex i := l.field.gauge w.2.1⁻¹ * X.vertex i
  aux := X.aux

lemma degree_remount : (X.remount w).degree = X.degree - l.jump w.2.1 := by
  rw [sub_eq_add_neg,← l.jump_inv,add_comm]
  exact vertexDeg_mul _ _

variable [HaveBridge]

lemma adjust_remount [HaveRep] : (X.remount w).adjust d = X.adjust d := by
  rw [adjust,adjust, degree_remount]
  dsimp only [remount]
  simp [log_shim]
  ring

variable [HaveRep]

lemma real_remount :
    ((X.remount w).mainΛ d).real = (S.offsetW w.1)⁻¹ * (X.mainΛ d).real := by
  rw [main_real,main_real,adjusted,adjusted,adjust_remount]
  dsimp only [remount]
  rw [← mul_assoc (MGL.split _ _ _),map_mul,infinity_shim,← mul_assoc,_root_.mul_inv_rev]


omit [HaveBridge] in
lemma away_remount :
    (X.mainΛ d).Away ((X.remount w).mainΛ d) p 1 := by
  intro q _ h
  let qi : Nat.Primes := ⟨q, Fact.out⟩
  rw [map_one, one_mul, X.main_fin d qi, (X.remount w).main_fin d qi]
  dsimp only [remount]
  rw [map_mul,mul_assoc,lat_mul_eq_mul]
  exact l.lat_shim w qi h

lemma mainAt_remount (c) :
    (X.remount w).mainAt c = (Fr.rat (S.Wp p (l.shim w)))⁻¹ * X.mainAt c := by
  have e i j :
      ((X.remount w).vertex i,(X.remount w).vertex j) =
        (l.field.gauge w.2.1⁻¹,l.field.gauge w.2.1⁻¹) * (X.vertex i,X.vertex j) := rfl
  rw [mainAt,e,map_mul,map_mul,l.bridge.combine_gauge,Coil.twist_rat,
    map_inv,map_inv,map_inv,map_inv,l.Wp_shim]
  rfl

lemma mainM_remount (u) : (X.remount w).mainM d u = X.mainM d u := by
  have h : (X.remount w).mainRat = X.mainRat * S.Wp p (l.shim w) :=
    map_mul (S.Wp p) X.h (l.shim w)
  rw [mainM, mainM,mainAt_remount, h,map_mul,mul_assoc _ _ (GeneralLinearGroup.scalar _ _),
    ← GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc, mul_inv_cancel_left]
  rfl

lemma full (b j) :
    (X.path d b j).Fully ((X.remount w).path d b j) (S.move b w.1)⁻¹ := by
  cases b with
  | some i =>
    have h : (S.move (some i) w.1)⁻¹ = 1 := inv_one
    rw [h]
    exact Traj.Fully.refl (X.path d _ _)
  | none =>
    intro D
    have hm : (fun u => Fr.rat (castQ ℚ_[p.val] 1) * (X.path d none j).M u) =
        ((X.remount w).path d none j).M := by
      funext u
      rw [map_one,map_one,one_mul]
      exact (X.mainM_remount d w _).symm
    refine ⟨1, ⟨X.away_remount d w, ?_,?_⟩, ?_⟩
    · rw [hm]; exact .refl _
    · rw [hm]; exact .refl _
    · rw [Period.trans,map_one,mul_one]
      change ((X.remount w).mainΛ d).real * (X.mainΛ d).real⁻¹ = _
      rw [real_remount,mul_inv_cancel_right]
      rfl

end Plate

namespace Quake.Site

variable {q : l.Quake} (x : q.Site s) (w : l.Window)

lemma remount_presents : q.Presents (x.plate.remount w) (x.window w).string := by
  have h : q.Presents x.plate x.string := q.presents_plate ..
  refine ⟨fun _ => rfl, fun i => ?_, h.aux⟩
  change _ = _ • x.string.lat i
  rw [← h.vertex]
  rfl

lemma remount_label :
    toAuto (x.plate.remount w).h = (x.window w).label := by
  change toAuto (x.base * l.shim w) = l.view _ _
  rw [← view_toAuto, x.toAuto_base]

lemma window_offset (g) :
    x.window (g,1,1) = x.offset g := by
  apply Site.ext
  · simp [window,offset]
  · change l.view _ _ = _ • _
    rw [view_shim]
    have : l.shim (g,1,1) = Offset.adel g := by
      simp [shim]; exact rfl
    rw [this]

variable [HaveRep] [HaveBridge]

public lemma window_fully (d b j) :
    (x.path d b j).Fully ((x.window w).path d b j) (S.move b w.1)⁻¹ := by
  simpa only [one_mul] using! (x.plate.full d w b j).trans
    (path_repr (x.remount_presents w) (x.remount_label w) d b j)

public lemma offset_fully (g d b j) :
    (x.path d b j).Fully ((x.offset g).path d b j) (S.move b g)⁻¹ := by
  rw [← window_offset]
  exact x.window_fully (g,1,1) d b j

end Quake.Site
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
