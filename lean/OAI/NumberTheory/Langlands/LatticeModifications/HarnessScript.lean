module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bank
public import OAI.NumberTheory.Langlands.Witt.Laurent
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# The desk's zip matrix

Formula: in a marked realization the origin frame `x` satisfies
`x * U = Fback x`, with `U` given by the trip around the slot.
In desk frame `x * y`, with `y` the travel to the desk possibly
followed by a further modification, we would have
`x * y * Z = (Fback^[D]) (x * y)`
with `Z = y⁻¹ * (leftMul U ∘ Fback)^[D] y`.
The defining data for `Z` do not require existence of `x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
  [ZeroCast A p] [PerfectRing A p] [ZeroCast B p] [PerfectRing B p]

namespace BankSpec

variable (s : BankSpec)

/-- Negative-D-twist along the wire permutation. -/
def spool (σ : Equiv.Perm s.Wire) (D : ℕ) :
    s.Bank (Laurent p A) →* s.Bank (Laurent p A) :=
  s.shift (σ ^ D)⁻¹ (Laurent.map (pfrobPow A p (-D)))

variable (σ : Equiv.Perm s.Wire)

lemma spool_zero (x : s.Bank (Laurent p A)) : s.spool σ 0 x = x := by
  simp only [spool, pow_zero, inv_one, Nat.cast_zero, neg_zero, pfrobPow_zero, Laurent.map_id]
  rfl

lemma spool_succ (D : ℕ) (x : s.Bank (Laurent p A)) :
    s.spool σ (D+1) x = s.spool σ 1 (s.spool σ D x) := by
  rw [spool, spool, spool, ← shift_comp, pow_add, mul_inv_rev, ← Laurent.map_comp,
    ← pfrobPow_add, Nat.cast_add, neg_add_rev]

lemma map_spool (f : A →+* B) (D : ℕ) (x : s.Bank (Laurent p A)) :
    s.map (Laurent.map f) (s.spool σ D x) = s.spool σ D (s.map (Laurent.map f) x) := by
  rw [spool, spool, ← shift_one, ← shift_comp, ← shift_comp,
    one_mul, mul_one, ← Laurent.map_comp, ← Laurent.map_comp]
  exact congrArg (fun t => s.shift _ (Laurent.map t) x)
    (RingHom.ext (map_pfrobPow _ _ f))

/-- `D` steps in `y` frame. -/
def turn (D : ℕ) (U y : s.Bank (Laurent p A)) : s.Bank (Laurent p A) :=
  y⁻¹ * (fun z => U * s.spool σ 1 z)^[D] y

@[simp] lemma turn_zero (U y : s.Bank (Laurent p A)) : s.turn σ 0 U y = 1 :=
  inv_mul_cancel y

lemma turn_one (U y : s.Bank (Laurent p A)) :
    s.turn σ 1 U y = y⁻¹ * (U * s.spool σ 1 y) := rfl

lemma turn_succ (D : ℕ) (U y : s.Bank (Laurent p A)) :
    s.turn σ (D+1) U y = s.turn σ 1 U y * s.spool σ 1 (s.turn σ D U y) := by
  rw [turn, Function.iterate_succ_apply', turn_one, turn]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

lemma turn_shift (D : ℕ) (U y m : s.Bank (Laurent p A)) :
    s.turn σ D U (y * m) = m⁻¹ * (s.turn σ D U y * s.spool σ D m) := by
  induction D with
  | zero => simp [spool_zero]
  | succ n ih =>
    rw [turn_succ, turn_succ _ _ n, ih, spool_succ _ _ n]
    simp only [turn_one, mul_inv_rev, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

lemma map_turn (f : A →+* B) (D : ℕ) (U y : s.Bank (Laurent p A)) :
    s.map (Laurent.map f) (s.turn σ D U y) =
      s.turn σ D (s.map (Laurent.map f) U) (s.map (Laurent.map f) y) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [turn_succ, turn_succ _ _ n, map_mul, map_spool, ih]
    rw [turn_one, turn_one, map_mul, map_inv, map_mul, map_spool]

end BankSpec

namespace Profile

variable {n : ℕ} {E : Type} (P : Profile n E) (σ : Equiv.Perm E) (D : ℕ)

/-- Desk with a further frame change `m` (can be a genuine modification). -/
def transcript (v : P.VertexData (Laurent p A)) {b} (d : P.Desk b)
    (m : (P.spec b).Bank (Laurent p A)) : (P.spec b).Bank (Laurent p A) :=
  (P.spec b).turn (P.wind σ b) D (P.tripBank v (fun _ => Laurent.pu ..) b)
    (P.travelBank v (fun _ => Laurent.pu ..) d * m)

/-- Ordinary desk. -/
def script (v : P.VertexData (Laurent p A)) {b} (d : P.Desk b) :
    (P.spec b).Bank (Laurent p A) :=
  (P.spec b).turn (P.wind σ b) D (P.tripBank v (fun _ => Laurent.pu ..) b)
    (P.travelBank v (fun _ => Laurent.pu ..) d)

variable (v : P.VertexData (Laurent p A)) {b : Option P.Aux} (d : P.Desk b)
    (m : (P.spec b).Bank (Laurent p A))

lemma transcript_one : P.transcript σ D v d 1 = P.script σ D v d := by
  rw [transcript, mul_one]; rfl

lemma transcript_eq :
    P.transcript σ D v d m =
      m⁻¹ * (P.script σ D v d * (P.spec b).spool (P.wind σ b) D m) :=
  BankSpec.turn_shift ..

lemma map_script (f : A →+* B) :
    (P.spec b).map (Laurent.map f) (P.script σ D v d) =
      P.script σ D (VertexData.map (Laurent.map f) v) d := by
  have h : Units.map (Laurent.map (p := p) f).toMonoidHom (Laurent.pu ..) = Laurent.pu .. :=
    Units.ext (map_natCast (Laurent.map f) p)
  rw [script, BankSpec.map_turn, map_tripBank, map_travelBank, h]; rfl

lemma map_transcript (f : A →+* B) :
    (P.spec b).map (Laurent.map f) (P.transcript σ D v d m) =
      P.transcript σ D (VertexData.map (Laurent.map f) v) d
        ((P.spec b).map (Laurent.map f) m) := by
  rw [transcript_eq, transcript_eq, map_mul, map_inv, map_mul, BankSpec.map_spool, map_script]

end Profile
end OAI.NumberTheory.Langlands.LatticeModifications
