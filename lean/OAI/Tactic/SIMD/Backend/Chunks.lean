module
public import OAI.Tactic.SIMD.Backend.Cert
public import OAI.Tactic.SIMD.Vertical.Rows

/-! Chunk validity through row-range operations. -/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

namespace Block

def packed (w n x : Nat) : Block w (lane n w x) ⟨0,n⟩ :=
  ⟨x, fun i _ => by change _ = lane _ _ _ (0+i); rw [Nat.zero_add]⟩

def slice (w : Nat) (f : Col w) (a m off n : Nat)
    (u : Block w f ⟨a,m⟩) (h : Nat.ble (off+n) m = true) :
    Block w f ⟨a + off, n⟩ :=
  ⟨Vertical.Rows.slice w m off n u.val, by
    have := Nat.le_of_ble_eq_true h
    intro i hi
    change i < n at hi
    change lane n w _ _ = f (a + off + i)
    rw [Vertical.Rows.lane_slice this hi, Nat.add_assoc]
    exact u.proof _ (show off+i < m from by omega)⟩

def join (w : Nat) (f : Col w) (a m n : Nat)
    (u : Block w f ⟨a,m⟩) (v : Block w f ⟨a+m,n⟩) :
    Block w f ⟨a,m+n⟩ :=
  ⟨Vertical.Rows.join w m n u.val v.val, by
    intro i hi
    change i < m+n at hi
    change lane (m+n) w _ _ = f (a+i)
    rw [Vertical.Rows.lane_join hi]
    split
    next h => exact u.proof i h
    next h =>
      rw [show a+i = a+m+(i-m) by omega]
      exact v.proof _ (show i-m < n from by omega)⟩

def catLeft (w m : Nat) (f g : Col w) (s : Span)
    (u : Block w f s) (h : Nat.ble (s.start+s.len) m = true) :
    Block w (Col.cat m f g) s :=
  ⟨u.val, by
    have := Nat.le_of_ble_eq_true h
    intro i hi
    rw [u.proof i hi]
    unfold Col.cat
    rw [ite_eq_left (by omega)]⟩

def catRight (w m : Nat) (f g : Col w) (s : Span)
    (u : Block w g s) : Block w (Col.cat m f g) ⟨m+s.start, s.len⟩ :=
  ⟨u.val, by
    intro i hi
    change lane s.len w _ _ = Col.cat _ _ _ (m+s.start+i)
    unfold Col.cat
    rw [u.proof i hi, ite_eq_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]⟩

def offset (w k : Nat) (f : Col w) (s : Span)
    (u : Block w f ⟨k+s.start,s.len⟩) : Block w (Col.drop k f) s :=
  ⟨u.val, by
    intro i hi
    unfold Col.drop
    rw [← Nat.add_assoc]
    exact u.proof i hi⟩

def transfer (w n : Nat) (f g : Col w) (e : Col.Agree n f g) (s : Span)
    (u : Block w f s) (h : Nat.ble (s.start+s.len) n = true) :
    Block w g s :=
  ⟨u.val, by
    have := Nat.le_of_ble_eq_true h
    intro i hi
    exact (u.proof i hi).trans (e _ (by omega))⟩

end Block

/-- A chunk of an assertion. -/
def Span.All (s : Span) (f : Col 1) : Prop :=
  ∀ i, i < s.len → f (s.start+i) = 1

def allEmpty (f : Col 1) (a : Nat) : Ticket (Span.All ⟨a,0⟩ f) :=
  ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

def allOne (f : Col 1) (s : Span) (u : Block 1 f s)
    (check : Nat.beq (Vertical.cut s.len u.val) (Vertical.mask s.len) = true) : Ticket (s.All f) :=
  ⟨0, by
    intro i hi
    rw [← u.proof i hi, ← Vertical.lane_cut hi, Nat.one_mul, Nat.eq_of_beq_eq_true check,
      Vertical.lane_one_bit, Vertical.testBit_mask, decide_eq_true hi]
    rfl⟩

def allJoin (f : Col 1) (a m n : Nat)
    (u : Ticket (Span.All ⟨a,m⟩ f)) (v : Ticket (Span.All ⟨a+m,n⟩ f)) :
    Ticket (Span.All ⟨a,m+n⟩ f) :=
  ⟨0, by
    intro i hi
    change i < m+n at hi
    by_cases h : i < m
    · exact u.proof i h
    · change f (a+i) = _
      rw [show a+i = a+m+(i-m) by omega]
      exact v.proof _ (show i-m < n from by omega)⟩

def allFinish (n : Nat) (f : Col 1) (u : Ticket (Span.All ⟨0,n⟩ f)) :
    Ticket (Col.All n f) :=
  ⟨0, by
    intro i hi
    have h : f (0+i) = 1 := u.proof i hi
    rwa [Nat.zero_add] at h⟩

end OAI.Tactic.SIMD.Backend
