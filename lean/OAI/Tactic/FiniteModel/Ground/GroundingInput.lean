module

public import OAI.Tactic.FiniteModel.Ground.GroundingForward
public import OAI.Tactic.FiniteModel.Ground.GroundingRow

/-! Certifying a group of SAT input clauses via a low rule. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground.Input
open Low SIMD Tests

def goal : Face → Bool
  | .plain b => b
  | .head _ => false

variable (g : Setup) (lits : Col 32) (n : Nat) (e : Frame) (s l : Col 32)

/-- The body-matching obligation: if we get the instantiated constraint
of this rule at a row, then derive the correct SAT-clause semantics. -/
def Ok (f : Face) (d : D) : Prop :=
  ∀ i, i < n → ∀ z : World g, z.s.lot = (e.env i).lot →
    f.ok z.x (e.env i) (d.denote z.x (e.env i)) →
    Quant (goal f) (fun slot => Hit z slot lits (s i) (l i))

theorem plain (w d) (h : Forward g lits n e yes s l d) :
    Ok g lits n e s l (.plain w) d := by
  intro i hi z hz c
  have p := h i hi rfl z hz
  cases w
  · exact fun slot => p slot (c slot)
  · obtain ⟨slot,c⟩ := c
    exact ⟨slot,p slot c⟩

theorem forward (a d head)
    (ph : Picks n lits yes s l head)
    (m : Matches g n true e yes head a)
    (h : Forward g lits n e yes s l d) :
    Ok g lits n e s l (.head a) d := by
  intro i hi z hz c slot
  by_cases hv : z.val slot (head i)
  · exact ph.hit hi rfl hv
  · exact h i hi rfl z hz slot ((c slot).mp ((m i hi rfl z hz slot).mp hv))

theorem backward (a d head code)
    (ph : Picks n lits yes s l head)
    (m : Matches g n false e yes head a)
    (p : Picks n lits yes s l code)
    (h : Back g n true e code d) :
    Ok g lits n e s l (.head a) d := by
  intro i hi z hz c slot
  by_cases hv : z.val slot (code i)
  · exact p.hit hi rfl hv
  · exact ph.hit hi rfl ((m i hi rfl z hz slot).mpr ((c slot).mpr (h i hi z hz slot hv)))

def frame (m : Nat) (lots : Col 32) (u : Col 8) (w : Nat) (args : Col w) :=
  Frame.top ⟨Col.lookup 32 8 m lots u,w,args⟩

private theorem append_val (u : Tag) (x : Ix) :
    (u ++ x).toNat = u.toNat * 2^24 + x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]

private theorem sandwich {u v : Tag} {a b j : Ix}
    (l : v ++ a ≤ u ++ j) (r : u ++ j ≤ v ++ b) :
    u = v ∧ a ≤ j ∧ j ≤ b := by
  rw [BitVec.le_def,append_val,append_val] at l r
  rw [BitVec.le_def,BitVec.le_def,← BitVec.toNat_inj]
  omega

def Good (g : Setup) (lots : Lots) (lits : Col 32) (n : Nat) (rows : Col 129) : Prop :=
  ∀ i, i < n → ∀ (z : World g) (u : Tag), z.s.lot = lots u.toNat →
    (Row.atRow rows i).Active (u ++ z.s.ix) → (Row.atRow rows i).Valid lits z.sat

private theorem quant (z : World g) (r : SAT.Row) (b : Bool) (hg : r.goal = b)
    (h : Quant b (fun slot => Hit z slot lits r.start r.len)) : r.Valid lits z.sat := by
  unfold SAT.Row.Valid
  rw [hg]
  cases b <;> exact h

theorem good (rows : Col 129) (m : Nat) (lots : Col 32)
    (v : Col 8) (w : Nat) (args : Col w)
    (guard : Word 1) (lo hi : Word 24) (f : Face) (d : D)
    (test : Col 1) (lower upper : Col 24)
    (rule : Low.Sub g.theory (Low.rule ⟨guard,lo,hi,f,d⟩))
    (t : Runs n (frame m lots v w args) guard test)
    (l : Runs n (frame m lots v w args) lo lower)
    (r : Runs n (frame m lots v w args) hi upper)
    (h : Ok g lits n (frame m lots v w args) (Row.start rows) (Row.len rows) f d)
    (check : Col.All n (both
      (both test (eq (Row.goal rows) (bool (goal f))))
      (both
        (le (Col.app 8 24 v lower) (Row.lo rows))
        (le (Row.hi rows) (Col.app 8 24 v upper))))) :
    Good g (Col.get m lots) lits n rows := by
  intro i ih z u hz hactive
  have ck := check i ih
  rw [both_ok,both_ok,both_ok,eq_ok, le_ok, le_ok, bool_bit] at ck
  obtain ⟨⟨hg,hgoal⟩,hlo,hhi⟩ := ck
  unfold Col.app at hlo hhi
  have left : v i ++ lower i ≤ u ++ z.s.ix := Nat.le_trans hlo hactive.1
  have right : u ++ z.s.ix ≤ v i ++ upper i := Nat.le_trans hactive.2 hhi
  obtain ⟨rfl,left,right⟩ := sandwich left right
  have env : mainEnv z.s (args i).toNat = (frame m lots v w args).env i := by
    unfold mainEnv; rw [hz]; rfl

  apply quant g lits z _ _ (Row.goal_eq hgoal)
  apply h i ih z hz
  have haveRule := rule _ _ z.ok (args i).toNat
  unfold Rule.Valid at haveRule
  rw [env] at haveRule
  apply haveRule
  · exact (t i ih).trans hg
  · exact ⟨by rw [l i ih]; exact left, by rw [r i ih]; exact right⟩

theorem inputs (lots : Lots) (nr nl start : Nat) (rows : Col 129)
    (span : (start+n).ble nr = true)
    (h : Good g lots (Col.get nl lits) n (Col.drop start rows)) :
    Run start n (Inputs g lots (SAT.ofColumns nr nl rows lits)) := by
  intro i ih z u hz
  have lt : start+i < nr := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ih _) (Nat.le_of_ble_eq_true span)
  have hrow : (SAT.ofColumns nr nl rows lits).row (start+i) =
      Row.atRow (Col.drop start rows) i := by
    unfold SAT.ofColumns Col.get
    dsimp only
    erw [ite_eq_left lt]
    rfl
  rw [hrow]
  exact h i ih z u hz

end OAI.Tactic.FiniteModel.Ground.Input
