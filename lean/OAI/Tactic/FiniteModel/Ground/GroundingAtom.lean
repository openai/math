module

public import OAI.Tactic.BitVec
public import OAI.Tactic.FiniteModel.Ground.GroundingPages
public import OAI.Tactic.FiniteModel.Ground.GroundingScalar

/-! Matching one SAT literal against a low-level literal in each row. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low SIMD Tests

variable (g : Setup) (n : Nat)

def MayPin (id w : Nat) (lot : Col 32) (arg : Col w) (yes : Col 1) : Prop :=
  ∀ i, i < n → yes i = 1 → ∀ z : World g, z.s.lot = lot i →
    z.s.Rigid (z.x id (arg i).toNat)

theorem neverPin (id w lot arg) : MayPin g n id w lot arg no :=
  fun _ _ h => False.elim (no_ok _ h)

theorem viaPin (id w lot arg yes) (guard : Word 1)
    (h : Low.Sub g.theory (rigidity id guard))
    (r : Runs n (Frame.top ⟨lot,w,arg⟩) guard yes) :
    MayPin g n id w lot arg yes := by
  intro i hi hy z hlot
  apply h _ _ z.ok
  rw [← r i hi] at hy
  unfold mainEnv
  rw [hlot]
  exact hy

def Matches (inv : Bool) (e : Frame) (active : Col 1) (code : Col 32) (a : Lit) : Prop :=
  ∀ i, i < n → active i = 1 → ∀ z : World g, z.s.lot = (e.env i).lot →
    ∀ slot, signed inv (z.val slot (code i)) ↔ a.denote z.x (e.env i) slot

def flagTest (sign : Bool) (lot code : Col 32) (rigid : Col 1) : Col 1 :=
  both (eq (Col.extract 32 0 1 code) (bool sign))
    (imp (both (Col.not 1 (Col.extract 32 1 1 code)) (Col.extract 32 31 1 lot)) rigid)

private theorem slice (s) (c : Col 32) (i) :
    Col.extract 32 s 1 c i = BitVec.ofBool ((c i).getLsbD s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := Nat.lt_one_iff.mp hj
  subst j
  simp [Col.extract]

private theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

theorem atom (inv : Bool) (e : Frame) (active : Col 1) (code : Col 32)
    (id : Nat) (neg : Bool) (w : Nat) (t : Word w)
    (arg : Col w) (rigid : Col 1) (k tag m : Nat) (a : Col w)
    (r : Runs n e t arg)
    (p : MayPin g n id w e.base.lot arg rigid)
    (read : Reads g.registry id w k tag m a)
    (check : Col.All n (imp active (both (flagTest (inv ^^ neg) e.base.lot code rigid)
      (pageTest w k tag m a code arg)))) :
    Matches g n inv e active code ⟨id,neg,w,t⟩ := by
  intro i hi ha z hlot slot
  have test := check i hi
  rw [imp_ok,both_ok, flagTest,both_ok,eq_ok,imp_ok,both_ok,not_ok,
      slice,slice,slice,bool_bit,BitVec.ofBool_eq_one,BitVec.ofBool_eq_one] at test
  obtain ⟨⟨sg,hg⟩,page⟩ := test ha
  have hn : negative (code i) = (inv ^^ neg) := by
    simpa [negative] using congrArg (fun x : BitVec 1 => x.getLsbD 0) sg
  rw [Lit.denote, World.val, page_match read page, hn]
  dsimp only
  rw [r i hi, ← signed_xor, cancel]
  apply signed_iff
  by_cases hl : SAT.isLocal (code i) = true
  · rw [hl]; rfl
  cases hs : z.s.lot.msb
  · have := z.s.simple hs
    rw [Subsingleton.elim (cond (SAT.isLocal (code i)) slot z.pin) slot]
  · have msb : (e.base.lot i).getLsbD 31 = true := by
      rw [hlot] at hs
      exact hs
    exact p i hi (hg ⟨hl,msb⟩) z hlot _ _

end OAI.Tactic.FiniteModel.Ground
