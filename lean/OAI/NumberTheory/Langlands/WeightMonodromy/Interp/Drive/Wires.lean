module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Drives

/-! Sweep wires. Orbit gives phase difference exactly. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real
open Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Drive

open Block

variable {X : Input p} (d : Drive X)

-- Coordinates (z, y), (x, v)
abbrev z (q : d.Core) : D p d.m := q.1.1
abbrev y (q : d.Core) : d.V := q.1.2
abbrev x (q : d.Core) : D p d.m := q.2.1
abbrev v (q : d.Core) : d.a.Word := q.2.2

abbrev Rest := (X.tail d.m).prod (d.B.prod d.B)

def roll (u : d.V) : d.Core ≃ (Word d.a).prod d.Rest where
  toFun q := (d.v q, d.y q - d.z q • u, d.z q - d.shift (d.v q), d.x q)
  invFun r :=
    let z := r.2.2.1 + d.shift r.1
    ((z, r.2.1 + z • u), r.2.2.2, r.1)
  left_inv q := by dsimp; rw [sub_add_cancel,sub_add_cancel]; rfl
  right_inv r := by dsimp [v,y,z,x]; rw [add_sub_cancel_right,add_sub_cancel_right]; rfl

def port (u : d.V) : Port (Word d.a) d.Core :=
  (Port.left ..).trans (relabel (d.roll u))

lemma port_get (u : d.V) (q : d.Core) : (d.port u).get q = d.v q := rfl

def swap : Equiv.Perm d.Core where
  toFun q := ((d.x q,d.y q),d.z q,d.v q)
  invFun q := ((d.x q,d.y q),d.z q,d.v q)
  left_inv _ := rfl
  right_inv _ := rfl

def route : Port (X.Dial d.m) d.Core :=
  (Port.left ..).trans (relabel d.swap)

def cable (u : d.V) : Port d.B d.Core := (X.cab u).trans d.route

lemma cable_get (u : d.V) (q : d.Core) :
    (d.cable u).get q = d.x q + u ⬝ᵥ d.y q := rfl

def phase (t : d.Test) (u : d.V) : Phase d.a d.Core :=
  fun q => d.window t ((d.cable u).get q)

lemma diff (u w : d.V) {q r} (e : (d.port u).Orbit q r) :
    ((d.cable w).get q : D p d.m) - (d.cable w).get r =
      w ⬝ᵥ u * (d.shift (d.v q) - d.shift (d.v r)) := by
  change (d.roll u).symm (d.v r, (d.roll u q).2) = r at e
  rw [Equiv.symm_apply_eq] at e
  obtain ⟨ey, ezx⟩ := Prod.mk.inj (Prod.ext_iff.mp e).2
  obtain ⟨ez,ex⟩ := Prod.mk.inj ezx
  have hy : d.y q - d.y r = (d.shift (d.v q) - d.shift (d.v r)) • u := by
    rw [← sub_eq_sub_iff_sub_eq_sub.mp ez,sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp ey
  rw [cable_get,cable_get,ex,add_sub_add_left_eq_sub,← dotProduct_sub,hy,
    dotProduct_smul,smul_eq_mul,mul_comm]

lemma forwards (u w : d.V) (s : ℤ_[p]) (l : w ⬝ᵥ u = d.red s)
    {t : d.Test} (h : d.a.permits t) :
    Forwards (d.port u) (d.phase t w) (pfrac p) s t := by
  refine ⟨∅, ?_, ?_⟩
  · simp only [FinLaw.prob_empty]; exact (exp_pos _).le
  · intro q _ r _ e j
    have dif := d.diff u w e
    rw [l,shift,shift,← map_sub,← map_mul,sub_eq_iff_eq_add] at dif
    rw [phase, phase, dif, d.window_add h, add_sub_cancel_right, d.window_red h,
      PadicInt.coe_mul, PadicInt.coe_sub, port_get, port_get]
    rw [offset,offset]
    simp only [dist_self]
    exact (exp_pos _).le

end Drive
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
