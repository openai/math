module
public import OAI.Tactic.RelationalAlgebra.Step

/-!
# Stable-permutation coverage

Rather than supply a full inverse permutation and then do an irregular gather
to test that it really maps back, use that a stable sort of keys can witness
its own injectivity. The tags are the sorted keys paired with origin indices.

Steps in explicit scalar IR syntax, including the universal unary checks as
hypotheses.
-/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra.Step
open SIMD Op

local notation "yes" => lit 1 1

-- Avoid a noncanonical literal for k=0.
local notation "prior(" n "," k "," j ")" => sub k j (lit k (min 1 n))

-- Checked via the neighboring rows.
local notation "Rising(" n "," k "," w "," t "," j ")" =>
  ult k j (lit k n) = yes →
    Op.or 1 (Op.eq k j (lit k 0))
      (ult w (row w k n t (prior(n,k,j))) (row w k n t j)) = yes

private theorem rd {n k w} {t : Col w} {j : BitVec k} (h : j.toNat < n) :
    row w k n t j = t j.toNat := by
  simp [row, Col.get, h]

theorem rankInverse (n k w) (t : Col w) (i : BitVec k)
    (small : decide (n < 2^k) = true)
    (rise : ∀ j : BitVec k, Rising(n,k,w,t,j))
    (hi : ult k i (lit k n) = yes) :
    rank w k n t (row w k n t i) = i := by
  have hn := of_decide_eq_true small
  rw [below_iff _ hn] at hi
  have prior_lt (a : Nat) (ha : a < n) (hp : a > 0) : t (a-1) < t a := by
    let j := lit k a
    have hj : j.toNat = a := lit_toNat (by omega)
    have pred : (prior(n,k,j)).toNat = a-1 := by
      rw [Nat.min_eq_left (by omega)]
      have unit : (lit k 1).toNat = 1 := lit_toNat (by omega)
      rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, unit, hj]; omega), hj, unit]
    have h := rise j ((below_iff _ hn).mpr (by omega))
    rw [orIff, eq_iff, ult_iff, rd (by omega), rd (by omega), pred, hj] at h
    apply BitVec.lt_def.mpr
    apply h.resolve_left
    intro e
    rw [e, lit_toNat (by omega)] at hj
    omega
  have sorted : Col.Sorted n t := by
    intro a ha
    have := prior_lt (a+1) ha (by omega)
    exact BitVec.le_def.mpr (Nat.le_of_lt (BitVec.lt_def.mp this))
  rw [rd hi, rank, Col.rank_eq sorted i.toNat (Nat.le_of_lt hi)
    (prior_lt _ hi) (fun _ => BitVec.le_refl _), BitVec.ofNat_toNat]
  simp

-- Pigeonhole on indices. In the successor case, remove the last index
-- and also its output value, renumbering n smaller values in order.
private theorem cover (n : Nat) (f : Nat → Nat) (image : ∀ i, i < n → f i < n)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) (y) (hy : y < n) :
    ∃ i, i < n ∧ f i = y := by
  induction n generalizing f y with
  | zero => omega
  | succ n ih =>
    by_cases e : f n = y
    · exact ⟨n, by omega, e⟩
    let shrink (a : Nat) := if a < f n then a else a-1
    have off (i) (hi : i < n) : f n ≠ f i := by
      intro h
      have := inj n i (by omega) (by omega) h
      omega
    have small (a) (ha : f n ≠ a) (bd : a < n+1) : shrink a < n := by
      have := image n (by omega)
      unfold shrink; split <;> omega
    have cancel (a b) (ha : f n ≠ a) (hb : f n ≠ b) :
        shrink a = shrink b → a = b := by unfold shrink; split <;> split <;> omega
    obtain ⟨i, hi, h⟩ := ih (fun i => shrink (f i))
      (fun i hi => small _ (off i hi) (image i (by omega)))
      (fun i j hi hj h => inj i j (by omega) (by omega) (cancel _ _ (off i hi) (off j hj) h))
      (shrink y) (small y e hy)
    exact ⟨i, by omega, cancel _ _ (off i hi) e h⟩

local notation "position(" n "," k "," w "," key "," tags "," x ")" =>
  rank (w+k) k n tags (app w k (row w k n key x) x)

/-- The indices in `p` really cover; recover a preimage by rank.

`tags` packs the keys and indices in the new order. -/
theorem permInverse (n k w) (key : Col w) (p : Col k) (tags : Col (w+k)) (x : BitVec k)
    (small : decide (n < 2^k) = true)
    (rise : ∀ j : BitVec k, Rising(n,k,w+k,tags,j))
    (check : ∀ i : BitVec k, ult k i (lit k n) = yes →
      Op.and 1 (ult k (row k k n p i) (lit k n))
        (Op.eq (w+k) (row (w+k) k n tags i)
          (app w k (row w k n key (row k k n p i)) (row k k n p i))) = yes)
    (hx : ult k x (lit k n) = yes) :
    Op.and 1 (ult k (position(n,k,w,key,tags,x)) (lit k n))
      (Op.eq k (row k k n p (position(n,k,w,key,tags,x))) x) = yes := by
  have hn := of_decide_eq_true small
  let pos (i : BitVec k) := position(n,k,w,key,tags,i)
  simp only [below_iff _ hn, andIff, eq_iff] at hx ⊢
  have spec (i) (hi : i < n) : (p i).toNat < n ∧ (pos (p i)).toNat = i := by
    let j := lit k i
    have hj : j.toNat = i := lit_toNat (by omega)
    have hj' : j.toNat < n := by omega
    have hjv := (below_iff _ hn).mpr hj'
    obtain ⟨h₁,h₂⟩ := ((andIff ..).mp (check j hjv))
    rw [below_iff _ hn, rd hj', hj] at h₁
    rw [eq_iff, @rd _ _ _ p j hj', hj] at h₂
    refine ⟨h₁, ?_⟩
    unfold pos
    rw [← h₂, rankInverse _ _ _ _ _ small rise hjv, hj]
  have inj (i j) (hi : i < n) (hj : j < n) (h : (p i).toNat = (p j).toNat) : i = j :=
    (spec i hi).2.symm.trans ((congrArg (fun v => (pos v).toNat)
      (BitVec.eq_of_toNat_eq h)).trans (spec j hj).2)
  obtain ⟨i, hi, eq⟩ := cover n _ (fun i h => (spec i h).1) inj _ hx
  obtain rfl : x = p i := BitVec.eq_of_toNat_eq eq.symm
  have e := (spec i hi).2
  have h : (pos (p i)).toNat < n := by omega
  exact ⟨h, (rd h).trans (congrArg p e)⟩

end OAI.Tactic.RelationalAlgebra.Step
