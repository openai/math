module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.CalibrationLevel

/-!
# Window as an adelic change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Period Plaque.Cal Digit Matrix

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (l : S.Scope p) (w : l.Window)

def noise : awayK S.n F p S.b := w.2.2

def shim :=
  Offset.adel w.1 * insertPrime (l.localize w.2.1) * (l.noise w).val

lemma view_shim (d) : l.view d w = (l.shim w)⁻¹ • d := by
  simp only [shim, _root_.mul_inv_rev,mul_smul]; rfl

lemma arch_shim [HaveRep] : arch (l.shim w) = arch (Offset.adel w.1) := by
  rw [shim,map_mul,map_mul,arch_insertPrime,
    level_arch S.rep.guild.toLevelOK (l.noise w).property.1,mul_one,mul_one]

lemma part_shim : primePart p (l.shim w) = l.localize w.2.1 := by
  have h : primePart p (l.noise w).val = 1 := (l.noise w).property.2
  have h' : primePart p (Offset.adel w.1) = 1 := rfl
  rw [shim,map_mul,map_mul,h,h',primePart_insertPrime,mul_one,one_mul]

lemma log_shim [HaveRep] [HaveBridge] :
    (logDet (l.shim w)).toAdd = -(logP p) * l.jump w.2.1 := by
  rw [shim,map_mul,map_mul logDet,degree_offset,
    degree_level S.rep.guild.toLevelOK (l.noise w).property.1,mul_one,one_mul]
  exact l.bridge.logDet_gauge _

lemma insert_away {n : ℕ} {q : Nat.Primes} (hne : q.val ≠ p.val) (g : AtPrime n F p) :
    primePart q (insertPrime g) = 1 := by
  funext v
  change eval v.1.toPlace (insertPrime g) = 1
  rw [eval_insertPrime,factorsPrime,dite_eq_right
    (show v.1.p ≠ p from fun e => hne (congrArg Subtype.val (v.prop.symm.trans e)))]

lemma away_shim [HaveRep] (q : Nat.Primes) (hne : q.val ≠ p.val) :
    primePart q (l.shim w) ∈ S.Kp q := by
  have h : primePart q (Offset.adel w.1) = 1 := rfl
  rw [shim,map_mul,map_mul,h,insert_away hne,mul_one,one_mul]
  exact ((S.rep.guild.mem _).mp (l.noise w).property.1).2 q

lemma Wp_shim [HaveRep] :
    S.Wp p (l.shim w) = S.Wp p (insertPrime (l.localize w.2.1)) := by
  apply S.Wp_congr _ S.rep.split
  intro v
  exact congrFun ((part_shim l w).trans (primePart_insertPrime _).symm) v

lemma infinity_shim [HaveRep] :
    S.infinityW (l.shim w) = S.offsetW w.1 := S.rep.real_congr (l.arch_shim w)

lemma lat_shear_iff [HaveRep] (p : Nat.Primes) (g) :
    Period.lat (S.shearP p) = Period.lat (S.Wp p g * S.shearP p) ↔
      primePart p g ∈ S.Kp p := by
  rw [← same_iff_lat_eq,Same,← mul_assoc,_root_.mul_inv_rev,
    ← map_inv,S.rep.level,S.rep.level]
  simp

lemma lat_shim [HaveRep] (q : Nat.Primes) (hne : q.val ≠ p.val) :
    Period.lat (S.shearP q) = Period.lat (S.Wp q (l.shim w) * S.shearP q) :=
  (lat_shear_iff ..).mpr (l.away_shim w q hne)

lemma view_toAuto (x) : l.view (toAuto x) w = toAuto (x * l.shim w) := by
  rw [toAuto_mul,l.view_shim]

lemma view_toAuto_iff (x y) :
    l.view (toAuto x) w = toAuto y ↔
    ∃ γ t, MGL.rat γ * MGL.split _ _ t * (x * l.shim w) = y := by
  rw [view_toAuto,eq_comm,toAuto_eq]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
