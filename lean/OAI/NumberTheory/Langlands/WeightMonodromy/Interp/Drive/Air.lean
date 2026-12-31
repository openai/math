module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Drive.Wires
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Coarse

/-! Veil tag cost identities. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real
open Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Drive

open Block

variable {X : Input p} (d : Drive X)

variable {S : Static} {C : Climate S}

omit [PeriodRings] in
lemma tag_split {A F D : Alphabet} (h : C.Valid) (f : Port (A.prod F) D) (t : ℝ) :
    C.tag f t = C.tag ((Port.left ..).trans f) t + C.tag ((Port.right ..).trans f) t := by
  rw [Climate.tag_trans,Climate.tag_trans,← Rack.run_add,← h.thermal_prod]
  rfl

omit [PeriodRings] in
lemma tag_cool {A F D : Alphabet} (h : C.Valid) (e : D ≃ A.prod F) (t : ℝ) :
    C.tag ((Port.left ..).trans (relabel e)) (-t) =
      C.thermal D (-t) + C.tag ((Port.right ..).trans (relabel e)) t := by
  rw [Climate.tag_trans,Climate.tag_trans,h.tag_cancel_joint (Port.apart A F),neg_neg,Rack.run_add,
    show (Port.apart A F).pair = Port.refl _ from rfl,Climate.tag_refl,
    relabel,h.run_thermal_gate]

def rest (u : d.V) : Port d.Rest d.Core :=
  (Port.right ..).trans (relabel (d.roll u))

def parked : Port (d.B.prod d.B) d.Core :=
  (Port.right ..).trans (d.rest 0)

lemma cool (h : C.Valid) (u : d.V) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (d.port u) (-t) =
      C.tag (.refl _) (-t) +
      (C.tag ((X.van u).trans (.left ..)) t + C.tag d.parked t) := by
  rw [port,tag_cool h,← rest,tag_split h,Climate.tag_refl]
  apply congrArg
  apply congrArg₂ (· + ·) <;> exact h.tag_eq_hot ht (fun _ _ => Iff.rfl)

abbrev Hub := Label d.a d.B
abbrev Post := (X.tail d.m).prod (d.B.prod (Word d.a))

def hub (u : d.V) : Port d.Hub d.Board := (d.cable u).prod (.refl _)

lemma route_hub (h : C.Valid) (u : d.V) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (d.hub u) t =
      C.tag ((X.cab u).trans (d.route.trans (.left ..))) t + C.tag (.right ..) t := by
  rw [tag_split h]
  apply congrArg₂ (· + ·) <;> exact h.tag_eq_hot ht (fun _ _ => Iff.rfl)

def splice (u : d.V) : d.Board ≃ d.Hub.prod d.Post where
  toFun q := (((d.cable u).get q.1,q.2), d.y q.1,d.z q.1,d.v q.1)
  invFun r := (((r.2.2.1,r.2.1),r.1.1 - u ⬝ᵥ r.2.1,r.2.2.2),r.1.2)
  left_inv q := by dsimp; rw [cable_get,add_sub_cancel_right]; rfl
  right_inv r := by dsimp; rw [cable_get]; dsimp [x,y]; rw [sub_add_cancel]; rfl

def duo (t : d.Test) (u : d.V) : Port ((Row d.a).prod d.Post) d.Board :=
  ((send (d.window t)).prod (.refl _)).trans (relabel (d.splice u))

lemma duo_get (t : d.Test) (u : d.V) (q : d.Board) :
    (d.duo t u).get q = ((send (d.phase t u)).get q, d.y q.1,d.z q.1,d.v q.1) := rfl

lemma warm (h : C.Valid) (t : d.Test) (u : d.V) :
    high C (d.phase t u) =
      C.tag (d.duo t u) (temp d.a) +
      C.tag (d.hub u) (temp d.a) +
      C.tag (.refl _) (-temp d.a) := by
  have pk : Packed (d.duo t u) (d.hub u) (send (d.window t)) := {
    reads := fun e => (Prod.mk.inj e).1
    full := fun e g => (d.splice u).injective (Prod.ext g (Prod.mk.inj e).2)
    size := by
      rw [Nat.card_congr (d.splice u)]
      change Nat.card (Row d.a × _) * _ = _ * Nat.card (d.Hub × _)
      rw [Nat.card_prod,Nat.card_prod]
      ring
  }
  rw [pk.merge h (temp_nonneg _),Climate.tag_refl,
    Placed.cancel h (placed_tag h _ _)]
  exact h.tag_eq_hot (temp_nonneg _) (fun _ _ => Iff.rfl)

end Drive
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
