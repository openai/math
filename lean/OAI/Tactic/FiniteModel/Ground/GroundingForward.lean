module

public import OAI.Tactic.FiniteModel.Ground.GroundingLift
public import OAI.Tactic.FiniteModel.Ground.GroundingExpansion

/-!
# Matching forwards

To certify an input clause, match the whole low disjunction from the
instantiated rule to a superset (the SAT clause). Process all active
branches and, at loops, expand the column domain.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low SIMD Tests

/-- The conclusion: some literal in this SAT slice is true here. -/
def Hit {g} (z : World g) (slot : z.s.Slot) (lits : Col 32)
    (start len : SAT.W) : Prop :=
  ∃ j, j < len ∧ z.val slot (lits (start+j).toNat)

/-- Every active row selects a literal in bounds. -/
def Picks (n : Nat) (lits : Col 32) (active : Col 1) (s l code : Col 32) : Prop :=
  ∀ i, i < n → active i = 1 → ∃ j, j < l i ∧ lits (s i + j).toNat = code i

def pickedCol (m : Nat) (lits : Col 32) (active : Col 1) (s offset : Col 32) :=
  Col.lookup 32 32 m lits (Col.mux 32 active (Col.add 32 s offset) (lit 0))

theorem picks (n m : Nat) (lits : Col 32) (active : Col 1) (s l offset : Col 32)
    (check : Col.All n (imp active (lt offset l))) :
    Picks n (Col.get m lits) active s l (pickedCol m lits active s offset) := by
  intro i hi ha
  have := check i hi
  rw [imp_ok,lt_ok] at this
  refine ⟨_,this ha,?_⟩
  rw [pickedCol,Col.lookup,Col.mux,ha]
  rfl

theorem Picks.hit {n lits active s l code} (h : Picks n lits active s l code)
    {i} (hi : i < n) (ha : active i = 1)
    {g} {z : World g} {slot} (p : z.val slot (code i)) :
    Hit z slot lits (s i) (l i) := by
  obtain ⟨j,hj,e⟩ := h i hi ha
  exact ⟨j,hj,e.symm ▸ p⟩

def Expands (n : Nat) (e : Frame) (active : Col 1) (w : Nat) (r : Range w)
    (m : Nat) (p : Col 32) (pos : Col w) : Prop :=
  ∀ i, i < n → active i = 1 → ∀ j, r.holds (e.env i) j →
    ∃ k < m, (p k).toNat = i ∧ pos k = j

theorem expandsFull (n e active w m p pos)
    (c : Covers n w active (Col.lit w 0) (Col.lit w (2^w-1)) m p pos) :
    Expands n e active w .full m p pos := by
  intro i hi ha j _
  refine c i hi ha j ?_ ?_
  · rw [Col.lit, BitVec.le_def, BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.zero_le _
  · rw [Col.lit, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · exact Nat.le_sub_one_of_lt j.isLt
    · exact Nat.sub_one_lt_of_lt (Nat.two_pow_pos w)

theorem expandsPair (n e active w m p pos a b lo hi)
    (l : Runs n e a lo) (u : Runs n e b hi)
    (c : Covers n w (both active (lt lo hi)) lo (Col.sub w hi (Col.lit w 1)) m p pos) :
    Expands n e active w (.pair a b) m p pos := by
  intro i hi' ha j hj
  rw [Range.holds,l i hi',u i hi'] at hj
  exact Expansion.halfOpen c hi' ha hj.1 hj.2

def Forward (g : Setup) (lits : Col 32) (n : Nat) (e : Frame) (active : Col 1)
    (s l : Col 32) (d : D) : Prop :=
  ∀ i, i < n → active i = 1 → ∀ z : World g, z.s.lot = (e.env i).lot →
    ∀ slot, d.denote z.x (e.env i) slot → Hit z slot lits (s i) (l i)

namespace Forward
variable (g : Setup) (lits : Col 32) (n : Nat) (e : Frame)
  (active : Col 1) (s l : Col 32)

theorem off (d) (check : Col.All n (Col.not 1 active)) :
    Forward g lits n e active s l d := by
  intro i hi ha
  exact False.elim ((not_ok ..).mp (check i hi) ha)

theorem lit (a code)
    (hp : Picks n lits active s l code)
    (h : Matches g n false e active code a) :
    Forward g lits n e active s l (.lit a) := by
  intro i hi ha z hz slot p
  rw [D.denote] at p
  exact hp.hit hi ha ((h i hi ha z hz slot).mpr p)

theorem or (a b)
    (ha : Forward g lits n e active s l a)
    (hb : Forward g lits n e active s l b) :
    Forward g lits n e active s l (.or a b) := by
  intro i hi h z hz slot p
  rw [D.denote] at p
  exact Or.elim p (ha i hi h z hz slot) (hb i hi h z hz slot)

theorem guard (t d v) (r : Runs n e t v)
    (h : Forward g lits n e (both active v) s l d) :
    Forward g lits n e active s l (.guard t d) := by
  intro i hi ha z hz slot p
  rw [D.denote,r i hi] at p
  exact h i hi ((both_ok ..).mpr ⟨ha,p.1⟩) z hz slot p.2

theorem loop (w r d m p pos b s' l')
    (c : Expands n e active w r m p pos)
    (hb : LiftBase n p e.base b)
    (hs : Lift n p s s') (hl : Lift n p l l')
    (h : Forward g lits m ⟨b,w,pos⟩ yes s' l' d) :
    Forward g lits n e active s l (.loop w r d) := by
  intro i hi ha z hz slot hd
  rw [D.denote] at hd
  obtain ⟨j,hj,hbody⟩ := hd
  obtain ⟨k,hk,e1,rfl⟩ := c i hi ha j hj
  obtain ⟨lo,arg⟩ := hb i k e1 hi
  rw [hs i k e1 hi,hl i k e1 hi]
  apply h k hk rfl z (hz.trans lo) slot
  unfold Frame.env Env.withIdx at hbody
  rw [lo,arg] at hbody
  exact hbody

end Forward
end OAI.Tactic.FiniteModel.Ground
