module

public import OAI.Tactic.BitVec
public import OAI.Tactic.FiniteModel.Ground.GroundingTests

/-!
# Certifying coverage of an expansion

We have a table of parents, each active or inactive, with an inclusive
word interval. A table of children has a parent index and position per
child. Check that every active (parent, position in interval) has a
representative in the child table.

Parents point to the first child. Children store the last position in
their group (passed down from parent) and, unless at the last position, a
pointer to the child for the next position. Only existence matters. This
allows the order of child rows to be chosen freely.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open SIMD Tests

def Covers (n w : Nat) (active : Col 1) (lo hi : Col w)
    (m : Nat) (parent : Col 32) (pos : Col w) : Prop :=
  ∀ i, i < n → active i = 1 →
    ∀ j, lo i ≤ j → j ≤ hi i → ∃ k < m, (parent k).toNat = i ∧ pos k = j

namespace Expansion

/-- Pack three fields to check in one lookup. -/
def pack {w} (p : Col 32) (i hi : Col w) :=
  Col.app 32 (w+w) p (Col.app w w i hi)

def check {w} (m : Nat)
    (data : Col (32+(w+w))) (idx parent : Col 32) (pos last : Col w) :=
  both (lt idx (lit m))
    (eq (Col.lookup _ _ m data idx) (pack parent pos last))

private theorem unpack {w m k} (hm : fits m = true)
    {parent idx p : Col 32} {pos last j l : Col w}
    (h : check m (pack parent pos last) idx p j l k = 1) :
    ∃ k' < m, parent k' = p k ∧ pos k' = j k ∧ last k' = l k := by
  rw [check, both_ok, lt_ok, lt_lit hm, eq_ok] at h
  obtain ⟨hk,e⟩ := h
  rw [Col.lookup, Col.get, ite_eq_left hk] at e
  unfold pack Col.app at e
  rw [BitVec.append_inj, BitVec.append_inj] at e
  exact ⟨_, hk, e⟩

theorem covers (n w : Nat) (active : Col 1) (lo hi : Col w)
    (m : Nat) (parent : Col 32) (pos : Col w)
    (first : Col 32) (last : Col w) (next : Col 32)
    (hn : fits n = true) (hm : fits m = true)
    (hf : Col.All n (imp active
      (check m (pack parent pos last) first (Col.index 32) lo hi)))
    (hs : Col.All m (imp (Col.not 1 (eq pos last))
      (check m (pack parent pos last) next parent
        (Col.add w pos (Col.lit w 1)) last))) :
    Covers n w active lo hi m parent pos := by
  intro i hi' ha j h₁ h₂
  let P (a : Nat) := ∃ k < m, (parent k).toNat = i ∧ (pos k).toNat = a ∧ last k = hi i

  have chain : ∀ a, (lo i).toNat ≤ a → a ≤ (hi i).toNat → P a := by
    intro a h
    induction h with
    | refl =>
      intro _
      have h := hf i hi'
      rw [imp_ok] at h
      obtain ⟨k,hk,hp,e,l⟩ := unpack hm (h ha)
      refine ⟨k,hk,?_,congrArg BitVec.toNat e,l⟩
      rw [hp, Col.index, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hi' (fits_lt hn))]
    | @step a _ ih =>
      intro h
      obtain ⟨k,hk,p,e,l⟩ := ih (Nat.le_of_lt h)
      have hs' := hs k hk
      rw [imp_ok, not_ok, eq_ok] at hs'
      have ne : pos k ≠ last k := by
        intro he; rw [he,l] at e; omega
      obtain ⟨k',hk',p',e',l'⟩ := unpack hm (hs' ne)
      refine ⟨k',hk',by rw [p',p],?_,l'.trans l⟩
      have bound : a + 1 < 2^w := Nat.lt_of_le_of_lt h (hi i).isLt
      rw [e', Col.add, Col.lit, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.add_mod_mod, e, Nat.mod_eq_of_lt bound]

  obtain ⟨k,hk,p,e,_⟩ := chain j.toNat h₁ h₂
  exact ⟨k,hk,p,BitVec.toNat_inj.mp e⟩

/-- Using coverage on a half-open interval. -/
theorem halfOpen {n w} {active : Col 1} {lo hi : Col w}
    {m} {parent : Col 32} {pos : Col w}
    (h : Covers n w (both active (lt lo hi)) lo (Col.sub w hi (Col.lit w 1)) m parent pos)
    {i} (hi' : i < n) (ha : active i = 1)
    {j} (hl : lo i ≤ j) (hr : j < hi i) :
    ∃ k < m, (parent k).toNat = i ∧ pos k = j := by
  rw [BitVec.le_def] at hl
  rw [BitVec.lt_def] at hr
  have hz : 1 % 2^w ≤ 1 := Nat.mod_le ..
  refine h i hi' ((both_ok ..).mpr ⟨ha, (lt_ok ..).mpr (Nat.lt_of_le_of_lt hl hr)⟩) j hl ?_
  unfold Col.sub Col.lit
  rw [BitVec.le_def, BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat]; omega

end Expansion
end OAI.Tactic.FiniteModel.Ground
