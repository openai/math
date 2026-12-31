module

public import OAI.Tactic.FiniteModel.Ground.GroundingForward
public import OAI.Tactic.FiniteModel.Ground.GroundingRow

/-! Deriving queries via certified SAT outputs. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground.Output
open Low SIMD Tests

/-- For active rows match backwards: a SAT disjunction yields the body. -/
def Ok (g : Setup) (lits : Col 32) (n : Nat) (b : Base) (active : Col 1)
    (s l : Col 32) (d : D) : Prop :=
  ∀ i, i < n → active i = 1 → ∀ z : World g, z.s.lot = b.lot i → ∀ slot,
    Hit z slot lits (s i) (l i) → d.denote z.x ((Frame.top b).env i) slot

theorem viaExpansion (g : Setup) (nl : Nat) (lits : Col 32)
    (n : Nat) (b : Base) (active : Col 1)
    (s l : Col 32) (d : D)
    (m : Nat) (p pos : Col 32)
    (b' : Base) (s' : Col 32)
    (c : Covers n 32 (both active (lt (lit 0) l)) (lit 0) (Col.sub 32 l (lit 1)) m p pos)
    (hb : LiftBase n p b b')
    (hs : Lift n p s s')
    (h : Back g m false (Frame.top b')
      (Col.lookup 32 32 nl lits (Col.add 32 s' pos)) d) :
    Ok g (Col.get nl lits) n b active s l d := by
  intro i hi ha z hz slot hit
  obtain ⟨j,hj,v⟩ := hit
  have lower : lit 0 i ≤ j := Nat.zero_le _
  obtain ⟨k,hk,e,rfl⟩ := Expansion.halfOpen c hi ha lower hj
  obtain ⟨lo,arg⟩ := hb i k e hi
  rw [hs i k e hi] at v
  have env : (Frame.top b).env i = (Frame.top b').env k := by
    simp only [Frame.env,Frame.top,lo,arg,Col.lit]
  rw [env]
  exact h k hk z (hz.trans lo) slot v

def index (start : Nat) : Col 32 := Col.add 32 (lit start) (Col.index 32)

def frame (start : Nat) : Frame :=
  Frame.top ⟨lit 0,32,index start⟩

def base (start : Nat) (lot : Col 32) : Base :=
  ⟨lot,32,index start⟩

def checkRow (nr : Nat) (rows : Col 129) (m : Nat) (lots : Col 32)
    (lot : Col 32) (ix : Col 24) (active : Col 1) (u : Col 8) (row : Col 32) :=
  let result := Col.lookup 129 32 nr rows row
  let key := Col.app 8 24 u ix
  imp active <| both
    (both (eq (Col.lookup 32 8 m lots u) lot) (lt row (lit nr))) <|
    both
      (both (le (Row.lo result) key) (le key (Row.hi result)))
      (eq (Row.goal result) (bool false))

private theorem asHit {g} (z : World g) (r : SAT.Row) (lits : Col 32)
    (hv : r.Valid lits z.sat) (ngoal : r.goal = false) (slot) :
    Hit z slot lits r.start r.len := by
  unfold SAT.Row.Valid at hv
  rw [ngoal] at hv
  exact hv slot

theorem outputs (g : Setup) (m : Nat) (lots : Col 32)
    (nr nl : Nat) (rows : Col 129) (lits : Col 32)
    (qn : Nat) (ltm : Word 32) (ixTm : Word 24) (keep : Word 1) (d : D)
    (start n : Nat) (lot : Col 32) (ix : Col 24) (active : Col 1) (u : Col 8) (row : Col 32)
    (bound : fits (start+n) = true) (count : fits nr = true)
    (a : Runs n (frame start) ltm lot)
    (b : Runs n (frame start) ixTm ix)
    (c : Runs n (frame start) keep active)
    (ok : Ok g (Col.get nl lits) n (base start lot) active
      (Row.start (Col.lookup 129 32 nr rows row)) (Row.len (Col.lookup 129 32 nr rows row)) d)
    (check : Col.All n (checkRow nr rows m lots lot ix active u row)) :
    Run start n (Outputs g (Col.get m lots) (SAT.ofColumns nr nl rows lits)
      ⟨qn,ltm,ixTm,keep,d⟩) := by
  intro i hi holds z
  have ind : (index start i).toNat = start + i := by
    rw [index,Col.add,lit,Col.lit,Col.index, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hi start) (fits_lt bound))]
  have env : rowEnv (start + i) = (frame start).env i := by
    unfold rowEnv
    rw [← ind]; rfl
  simp only [Query.Valid, env, a i hi, b i hi, c i hi]
  intro ha hlot hix slot
  have ck := check i hi
  simp only [checkRow,imp_ok,both_ok,eq_ok,lt_ok,lt_lit count,le_ok,bool_bit] at ck
  obtain ⟨⟨ulo,lt⟩,⟨left,right⟩,nog⟩ := ck ha

  have qenv : mainEnv z.s (start + i) = (Frame.top (base start lot)).env i := by
    unfold mainEnv; rw [hlot, ← ind]; rfl
  rw [qenv]
  apply ok i hi ha z hlot slot

  have valid := holds z (u i) (hlot.trans ulo.symm) (row i).toNat lt
  have roweq : (SAT.ofColumns nr nl rows lits).row (row i).toNat =
      Row.atRow (Col.lookup 129 32 nr rows row) i := by
    rw [Row.atRow_eq]; rfl
  rw [hix,roweq] at valid
  exact asHit z (Row.atRow (Col.lookup 129 32 nr rows row) i) _ (valid ⟨left,right⟩) (Row.goal_eq nog) slot

end OAI.Tactic.FiniteModel.Ground.Output
