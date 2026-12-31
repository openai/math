module

public import OAI.Tactic.FiniteModel.Ground.GroundingModel
public import OAI.Tactic.FiniteModel.Ground.GroundingTests

/-!
# Registry pages

Present the registry by dyadic pages. High bits identify the page (hence
the symbol), low bits index a concrete table (the argument). Combine
arbitrarily many different page widths by a decision tree, proving per-page
projection facts.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low SIMD Tests

def splitReg (k : Nat) (a b : Registry) : Registry :=
  fun i => if i < k then a i else b i

def pageReg (id w k n : Nat) (args : Col w) : Registry :=
  fun i => ⟨id, (Col.get n args (BitVec.ofNat k i).toNat).toNat⟩

def Reads (r : Registry) (id w k tag n : Nat) (a : Col w) : Prop :=
  fits tag = true ∧ ∀ i, i >>> k = tag → r i = pageReg id w k n a i

theorem reads (id w k tag n) (a) (h : fits tag = true) :
    Reads (pageReg id w k n a) id w k tag n a := ⟨h, fun _ _ => rfl⟩

variable (x : Nat) (l r : Registry) (id w k tag n : Nat) (a : Col w)

theorem readsLeft (h : Reads l id w k tag n a) (e : Nat.ble ((tag+1)*2^k) x = true) :
    Reads (splitReg x l r) id w k tag n a := by
  refine ⟨h.1, fun i hi => ?_⟩
  have : i < x := by
    rw [Nat.shiftRight_eq_div_pow] at hi
    apply Nat.lt_of_lt_of_le _ (Nat.le_of_ble_eq_true e)
    rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), hi]
    exact Nat.lt_succ_self _
  rw [splitReg,ite_eq_left this,h.2 i hi]

theorem readsRight (h : Reads r id w k tag n a) (e : Nat.ble x (tag*2^k) = true) :
    Reads (splitReg x l r) id w k tag n a := by
  refine ⟨h.1, fun i hi => ?_⟩
  have : x ≤ i := by
    apply Nat.le_trans (Nat.le_of_ble_eq_true e)
    rw [← hi,Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self ..
  rw [splitReg,ite_eq_right (Nat.not_lt_of_ge this),h.2 i hi]

def pageTest (litCol : Col 32) (arg : Col w) : Col 1 :=
  both
    (eq (Col.extract 32 (2+k) 32 litCol) (lit tag))
    (eq (Col.lookup w k n a (Col.extract 32 2 k litCol)) arg)

theorem page_match {r id w k tag n a litCol arg i}
    (h : Reads r id w k tag n a)
    (test : pageTest w k tag n a litCol arg i = 1) :
    r (variableOf (litCol i)) = ⟨id, (arg i).toNat⟩ := by
  rw [pageTest, both_ok, eq_ok, eq_ok] at test
  obtain ⟨test, value⟩ := test
  have bound : (litCol i).toNat >>> (2+k) < 2^32 := by
    exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (litCol i).isLt
  have key := congrArg BitVec.toNat test
  rw [Col.extract, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, lit, Col.lit,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits_lt h.1), Nat.shiftRight_add] at key
  rw [variableOf,h.2 _ key, ← value]
  rfl

end OAI.Tactic.FiniteModel.Ground
