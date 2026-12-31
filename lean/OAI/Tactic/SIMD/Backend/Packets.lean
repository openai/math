module
public import OAI.Tactic.SIMD.Backend.Pointwise
public import OAI.Tactic.SIMD.Vertical.Rows
public import OAI.Tactic.SIMD.Vertical.Route

/-!
# Routed packets

Gather implementation: send source rows through an arbitrary network,
carrying the index with each value. Routing may also produce empty packets.
No need to specify the permutation/map; we check delivery at the destination.
Validity is local and can be checkpointed, allowing e.g. tiled two-hop gathers.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

open Vertical

/-- Space for the (inverted) index, including an empty code. -/
def tagBits (m : Nat) := depth m.succ

theorem tagBits_ok (m : Nat) : m < 2^tagBits m := le_pow_depth _

def PacketOk (w m : Nat) (f : Col w) (x : BitVec (w + tagBits m)) : Prop :=
  x = 0#(w+tagBits m) ∨ ∃ j < m, x = f j ++ ~~~(BitVec.ofNat _ j)

def Packets (w m : Nat) (f : Col w) (n x : Nat) : Prop :=
  ∀ i, i < n → PacketOk w m f (lane n _ x i)

abbrev Bundle (w m) (f : Col w) (n) := Cert (Packets w m f n)

def attachTags (w m a n x : Nat) :=
  let d := tagBits m
  Vertical.append n w d x (Vertical.not n d (indices d a n))

namespace Bundle

def send (w m : Nat) (f : Col w) (n a : Nat) (u : Block w f ⟨a,n⟩)
    (h : Nat.ble (a+n) m = true) : Bundle w m f n :=
  ⟨attachTags w m a n u.val, by
    intro i hi
    have := Nat.le_of_ble_eq_true h
    exact .inr ⟨a+i, by omega, by
      simp only [attachTags, lane_append hi, u.proof i hi, lane_not hi, lane_indices hi]⟩⟩

def zero (w m : Nat) (f : Col w) (n : Nat) : Bundle w m f n :=
  ⟨0, fun _ _ => .inl lane_zero⟩

def route (w m : Nat) (f : Col w) (k n : Nat) (r : Route k n) (u : Bundle w m f k) :
    Bundle w m f n :=
  let l := w+tagBits m
  ⟨cut (l*n) (r.run l u.val), by
    intro i hi
    change PacketOk _ _ _ (lane n l _ _)
    rw [lane_cut hi]
    rcases r.spec i hi with h|⟨j,hj,h⟩
    · exact .inl (h _ _)
    · rw [h]
      exact u.proof j hj⟩

def slice (w m : Nat) (f : Col w) (k off n : Nat) (u : Bundle w m f k)
    (h : Nat.ble (off+n) k = true) : Bundle w m f n :=
  ⟨Rows.slice (w+tagBits m) k off n u.val, by
    have := Nat.le_of_ble_eq_true h
    intro i hi
    rw [Rows.lane_slice this hi]
    exact u.proof _ (by omega)⟩

def join (w m : Nat) (f : Col w) (k n : Nat)
    (u : Bundle w m f k) (v : Bundle w m f n) : Bundle w m f (k+n) :=
  ⟨Rows.join (w+tagBits m) k n u.val v.val, by
    intro i hi
    rw [Rows.lane_join hi]
    split
    next h => exact u.proof i h
    next h => exact v.proof _ (by omega)⟩

end Bundle

def keys (w m n x : Nat) :=
  let d := tagBits m
  Vertical.not n d (Vertical.extract n (w+d) 0 d x)

def payload (w m n x : Nat) :=
  let d := tagBits m
  Vertical.extract n (w+d) d w x

theorem delivered {w m n i : Nat} {f : Col w} (u : Bundle w m f n) (hi : i < n) :
    let key := lane n (tagBits m) (keys w m n u.val) i
    lane n w (payload w m n u.val) i = Col.get m f key.toNat := by
  simp only [keys, payload, lane_not hi, lane_extract hi]
  have := tagBits_ok m
  rcases u.proof i hi with h|⟨j,hj,h⟩
  · rw [h]
    rw [BitVec.extractLsb'_zero, BitVec.extractLsb'_zero, BitVec.not_zero, BitVec.toNat_allOnes]
    rw [Col.get, ite_eq_right (by omega)]
    rfl
  · rw [h, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right,
      BitVec.not_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj this)]
    rw [Col.get, ite_eq_left hj]

end OAI.Tactic.SIMD.Backend
