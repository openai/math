/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.PickupTone
public import OAI.NumberTheory.RankCircuits.Collision.Tuning

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

variable (P : Phrase) {x : ℝ}

def fee : z.main.G.R := z.main.G.res (std P.D * A.lag)

/-- Solo tuning in the side's own head frame. -/
abbrev plays (a) :=
  Solo (A.fee P) (R.y s) (R.vote P s a) A.head (A.output P a) (A.template P a)

lemma plays_const (p : Pitch s.a x) (i : lane) :
    A.plays P (iconst _ i) := by
  have l := R.coldRead A.sector P p i
  have b := R.y_seen A.sector
  have k := A.reading P p i
  exact ⟨l.ntr b, k.ntr A.center, A.owe P p i,
    ((l.power b).eq (k.power A.center)).mp rfl⟩

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)
variable (Q : Phrase) {y : ℝ}

/-- Joint tuning over the low head and slope. -/
abbrev sync (B : Pickup S m t c) (P Q : Phrase) (err) (a) :=
  Resonant (chord P Q) err A.head (A.template P a) (B.template Q a) (hum P Q A.slope.flag)

end Pickup

/-- Tone cancellation hypothesis: squared error for common scalar lane. -/
def Counter (S : Session R r) (n m : ℤ) (P Q : Phrase) (x y err : ℝ) :=
  ∀ i : lane, (∫ v,
      ((1-chord P Q)* P.tone i x (axis (r.θ z) n v) +
       chord P Q * Q.tone i y (axis (r.θ z) m v))^2 ∂S.vane.μ) ≤ err ^ 2

lemma Pickup.sync_const
    {n m : ℤ} {s t : Slot} {V : z.main.H.Obj} {c : Car V}
    (A : Pickup S n s c) (B : Pickup S m t c) {P Q : Phrase} {x y err : ℝ}
    (p : Pitch s.a x) (q : Pitch t.a y)
    (k : Counter S n m P Q x y err)
    (eq : A.slope = B.slope)
    (i : lane) :
    A.sync B P Q err (iconst _ i) := by
  have l := (A.reading P p i).glint
  have h := (B.reading Q q i).glint
  rw [← eq] at h
  have ct := chord_ok P Q
  have u := A.slope.base c A.center
  refine ⟨((l.gap h A.silent ct u).eq .zero).mp rfl, ?_⟩
  have j := (l.seg h A.silent ct).nd_sq
    (A.slope.glint c A.center (amount_nn P Q)) A.silent
  apply (j.le ((HasSt.ofReal _ _).pow 2)).mp
  simpa [amount,A.law] using k i


lemma counter (S : Session R r) {P Q : Phrase} (e : Assembly.Return)
    (prime : e.p = r.prime) (pair : e.Pair Q.q P.q) (d : P.d = Q.d)
    {x y : ℝ} (xy : x = y - e.gap) (hy : Q.q.x ≤ y)
    {n m : ℤ} (nm : n = m - 2*e.k) :
    Counter S n m P Q x y (8*e.error Q.d z.E.θ * min P.D Q.D) := by
  intro i
  have t := (chord_ok P Q).compl
  have eq := chord_balance P Q
  have h := e.echo_paint pair Q.d (fun _ => r.θ z) S.vane y hy m
    (show |sign Q.d i| ≤ 1 by cash only [sign_val Q.d i]) (jit_abs i) t.1 t.2
    (by rw [sub_sub_cancel, show P.q.D Q.d = P.D by rw [← d]; rfl]; exact eq.symm)
  rw [sub_sub_cancel, min_comm,
      show P.q.D Q.d = P.D by rw [← d]; rfl,
      show e.error Q.d (fun _ => r.θ z) = e.error Q.d z.E.θ by unfold Assembly.Return.error; rw [prime]] at h
  rw [xy,nm]
  convert h using 1
  · simp [Phrase.tone,note,d,add_comm]
  · unfold Phrase.D; ring

end OAI.NumberTheory.RankCircuits.Collision
