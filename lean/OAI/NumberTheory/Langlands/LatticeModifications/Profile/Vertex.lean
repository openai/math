module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
public import Mathlib.Data.Fintype.Sigma

/-!
# Vertex matrices

Paper 4. The variables of the matrix presentation:
one invertible matrix tuple before each step, one at the end
(inputs to and output of all the diagonal modifications).
Works over a single coefficient ring; in particular we can
truncate *all* variables at a common level.

The variables need no tags; tags enter in the change-of-frame
action and in traversing the path (which will be done over
a ring where the tags are units).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

variable {n : ℕ} {E R S : Type} (P : Profile n E)

abbrev SliceIdx := (i : P.Panel) × (P.step i).UpperIdx

lemma card_sliceIdx : Fintype.card P.SliceIdx = P.totalDim := by
  unfold SliceIdx
  rw [Fintype.card_sigma]
  simp only [Step.card_upperIdx, totalDim, panelDim]

abbrev VertexData (R : Type) [CommRing R] :=
  ((i : P.Panel) → Gauge (P.size i) (P.Factors i) R) × Gauge n E R

variable {P} [CommRing R] [CommRing S]

namespace VertexData

abbrev before (x : P.VertexData R) := x.1
abbrev last (x : P.VertexData R) := x.2

lemma ext {x y : P.VertexData R} (h : ∀ i, x.before i = y.before i)
    (h' : x.last = y.last) : x = y :=
  Prod.ext (funext h) h'

def map (f : R →+* S) : P.VertexData R →* P.VertexData S where
  toFun x := (fun i => Gauge.map f (x.before i), Gauge.map f x.last)
  map_one' := ext (fun _ => map_one (Gauge.map f)) (map_one (Gauge.map f))
  map_mul' x y := ext (fun i => map_mul (Gauge.map f) (x.before i) (y.before i))
    (map_mul (Gauge.map f) x.last y.last)

@[simp] lemma before_map (f : R →+* S) (x : P.VertexData R) (i) :
    (map f x).before i = Gauge.map f (x.before i) := rfl

@[simp] lemma last_map (f : R →+* S) (x : P.VertexData R) :
    (map f x).last = Gauge.map f x.last := rfl

/-- Translate independently in the affine slice of each panel. -/
def shift (x : P.VertexData R) (z : P.SliceIdx → R) : P.VertexData R :=
  (fun i => x.before i * (P.step i).upper (fun j => z ⟨i,j⟩), x.last)

lemma before_shift (x : P.VertexData R) (z) (i) :
    (x.shift z).before i = x.before i * (P.step i).upper (fun j => z ⟨i,j⟩) := rfl

@[simp] lemma last_shift (x : P.VertexData R) (z) : (x.shift z).last = x.last := rfl

@[simp] lemma shift_zero (x : P.VertexData R) : x.shift 0 = x :=
  ext (fun i => by
    change x.before i * (P.step i).upper 0 = _
    rw [Step.upper_zero, mul_one])
    rfl

lemma shift_shift (x : P.VertexData R) (z w) :
    (x.shift z).shift w = x.shift (z + w) :=
  ext (fun i => by
    rw [before_shift, before_shift, before_shift, mul_assoc, ← Step.upper_add]
    rfl)
    rfl

lemma map_shift (f : R →+* S) (x : P.VertexData R) (z) :
    map f (x.shift z) = (map f x).shift (fun j => f (z j)) :=
  ext (fun i => by
    rw [before_map, before_shift, before_shift, before_map, map_mul, Step.map_upper])
    rfl

variable (x : P.VertexData R) (z : P.Panel → Rˣ)

/-- Matrix of a step. -/
def move (i : P.Panel) : Gauge (P.size i) (P.Factors i) R :=
  x.before i * (P.step i).diag (z i)

/-- Frame at a vertex relative to the input frame, before applying the variable there. -/
def travel : P.Vertex → Gauge n E R :=
  Fin.induction 1 (fun i a => a * x.move z (.inl i))

@[simp] lemma travel_zero : x.travel z 0 = 1 := rfl

lemma travel_succ (i : P.Leg) :
    x.travel z i.succ = x.travel z i.castSucc * x.move z (.inl i) := rfl

/-- Matrix of the whole chain. -/
def trip : Gauge n E R :=
  x.travel z (Fin.last _) * x.last

variable (f : R →+* S)
local notation "z'" => fun i => Units.map f.toMonoidHom (z i)

lemma map_move (i) :
    Gauge.map f (x.move z i) = (map f x).move (z') i := by
  rw [move, move, map_mul, Step.map_diag, before_map]

lemma map_travel (i) :
    Gauge.map f (x.travel z i) = (map f x).travel (z') i := by
  induction i using Fin.induction with
  | zero => rw [travel_zero, travel_zero, map_one]
  | succ i ih => rw [travel_succ, travel_succ, map_mul, ih, map_move x z f (.inl i)]

lemma map_trip :
    Gauge.map f (x.trip z) = (map f x).trip (z') := by
  rw [trip, trip, map_mul, map_travel, last_map]

end VertexData

abbrev Actors (P : Profile n E) (t : P.Panel → R) :=
  ((i : P.Panel) → (P.step i).Edge (t i)) × Gauge n E R

namespace Actors

open Step.Edge (src dst)

variable {t : P.Panel → R}

abbrev edge (a : P.Actors t) := a.1
abbrev close (a : P.Actors t) := a.2

def outgoing : P.Actors t →* P.VertexData R where
  toFun a := (fun i => src (a.edge i), a.close)
  map_one' := rfl
  map_mul' _ _ := rfl

variable (F : Gauge n E R →* Gauge n E R)

/-- Incoming change at each vertex, including Frobenius of the final change. -/
def left : P.Vertex → P.Actors t →* Gauge n E R :=
  Fin.cases (F.comp (MonoidHom.snd ..))
    (fun i =>
      { toFun := fun a => dst (a.edge (.inl i))
        map_one' := rfl
        map_mul' := fun _ _ => rfl })

@[simp] lemma left_zero (a : P.Actors t) :
    left F 0 a = F a.close := rfl

lemma left_succ (a : P.Actors t) (i : P.Leg) :
    left F i.succ a = dst (a.edge (.inl i)) := rfl

def prev : (i : P.Panel) → P.Actors t →* Gauge (P.size i) (P.Factors i) R
  | .inl i => left F i.castSucc
  | .inr _ => 1

def incoming : P.Actors t →* P.VertexData R where
  toFun a := (fun i => prev F i a, left F (Fin.last _) a)
  map_one' := VertexData.ext (fun i => map_one (prev F i)) (map_one (left F _))
  map_mul' a b := VertexData.ext (fun i => map_mul (prev F i) a b) (map_mul (left F _) a b)

/-- Left action by change of frames. -/
def act (a : P.Actors t) (x : P.VertexData R) : P.VertexData R :=
  incoming F a * x * (outgoing a)⁻¹

lemma act_one (x : P.VertexData R) : act F (1 : P.Actors t) x = x := by
  simp [act]

lemma act_mul (a b : P.Actors t) (x : P.VertexData R) :
    act F (a * b) x = act F a (act F b x) := by
  simp [act, mul_assoc]

lemma before_act (a : P.Actors t) (x : P.VertexData R) (i) :
    (act F a x).before i = prev F i a * x.before i * (src (a.edge i))⁻¹ := rfl

lemma last_act (a : P.Actors t) (x : P.VertexData R) :
    (act F a x).last = left F (Fin.last _) a * x.last * a.close⁻¹ := rfl

variable (z : P.Panel → Rˣ) (h : ∀ i, t i = (z i).val)

include h in
lemma move_act (a : P.Actors t) (x : P.VertexData R) (i) :
    (act F a x).move z i * dst (a.edge i) = prev F i a * x.move z i := by
  have ha := (a.edge i).across
  -- rewrite tag leaving edge type alone
  have hb : src (a.edge i) * (P.step i).diag (z i) =
      (P.step i).diag (z i) * dst (a.edge i) := by
    rw [← Step.across_iff_diag, ← h]
    exact ha
  rw [VertexData.move, before_act, VertexData.move, mul_assoc, ← hb, mul_assoc,
    inv_mul_cancel_left, mul_assoc]

include h in
lemma travel_act (a : P.Actors t) (x : P.VertexData R) (i) :
    (act F a x).travel z i * left F i a = F a.close * x.travel z i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [VertexData.travel_succ, VertexData.travel_succ, left_succ, mul_assoc,
      move_act F z h a x (.inl i), prev, ← mul_assoc, ih, mul_assoc]

include h in
lemma trip_act (a : P.Actors t) (x : P.VertexData R) :
    (act F a x).trip z * a.close = F a.close * x.trip z := by
  rw [VertexData.trip, VertexData.trip, last_act, mul_assoc, inv_mul_cancel_right,
    ← mul_assoc, travel_act F z h, mul_assoc]

lemma ext {a b : P.Actors t} (he : ∀ i, a.edge i = b.edge i)
    (hc : a.close = b.close) : a = b :=
  Prod.ext (funext he) hc

def map (f : R →+* S) {u : P.Panel → S} (hu : ∀ i, f (t i) = u i) :
    P.Actors t →* P.Actors u where
  toFun a := (fun i => Step.Edge.map f (hu i) (a.edge i), Gauge.map f a.close)
  map_one' := ext (fun i => map_one (Step.Edge.map f (hu i))) (map_one (Gauge.map f))
  map_mul' a b := ext (fun i => map_mul (Step.Edge.map f (hu i)) (a.edge i) (b.edge i))
    (map_mul (Gauge.map f) a.close b.close)

variable (f : R →+* S) {u : P.Panel → S} (hu : ∀ i, f (t i) = u i)

@[simp] lemma edge_map (a : P.Actors t) (i) :
    (map f hu a).edge i = Step.Edge.map f (hu i) (a.edge i) := rfl

@[simp] lemma close_map (a : P.Actors t) :
    (map f hu a).close = Gauge.map f a.close := rfl

variable (F' : Gauge n E S →* Gauge n E S)
  (hF : ∀ g, Gauge.map f (F g) = F' (Gauge.map f g))

include hF

lemma map_left (a : P.Actors t) (i) :
    Gauge.map f (left F i a) = left F' i (map f hu a) := by
  cases i using Fin.cases with
  | zero => exact hF _
  | succ i => rfl

lemma map_prev (a : P.Actors t) (i) :
    Gauge.map f (prev F i a) = prev F' i (map f hu a) := by
  cases i
  · exact map_left F f hu F' hF a _
  · exact map_one _

lemma map_act (a : P.Actors t) (x) :
    VertexData.map f (act F a x) = act F' (map f hu a) (VertexData.map f x) := by
  apply VertexData.ext
  · intro i
    rw [VertexData.before_map, before_act, before_act, map_mul, map_mul, map_inv,
      map_prev F f hu F' hF]
    rfl
  · rw [VertexData.last_map, last_act, last_act, map_mul, map_mul, map_inv,
      map_left F f hu F' hF]
    rfl

end Actors

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
