module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Binary

/-!
# Signed binary integers and extended GCD
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

variable {s : Shape}

@[pt_rule] theorem short_int :
    CanPT (ALLP x : ℤ, Little x.natAbs.size ⟶ₚ ShortP x) := by
  pt_intro x _
  pt_change ShortTask (Get (x < 0) ⋏ₚ Bits x.natAbs)
  pt

@[pt_rule] theorem int_neg_test : CanPT (ApplyP (fun x : ℤ => x < 0)) := by
  pt_intro (x,h)
  pt_apply h pt_fst

@[pt_rule] theorem int_natAbs : CanPT (INPUTP x : ℤ, Bits x.natAbs) := by
  pt_intro (x,h)
  pt_apply h pt_snd

@[pt_rule] theorem int_ofNat :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (Int.ofNat n)) := by
  pt_intro n _
  pt_split
  · pt_false; change ¬ ((n : ℤ) < 0); omega
  · pt_change Bits n; pt

@[pt_rule] theorem int_natCast :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (n : ℤ)) := int_ofNat

@[pt_rule] theorem int_num :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (OfNat.ofNat n : ℤ)) := int_ofNat

@[pt_rule] theorem int_negSucc :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (Int.negSucc n)) := by
  pt_intro n _
  pt_split
  · pt_true; omega
  · pt_change Bits n.succ; pt

/-- `pt_destruct! x with [m _] [m _]`. -/
@[pt_rule] theorem splitOn_int :
    CanPT (INPUTP x : ℤ, ALLP A : PTask s,
      eCase (ALLP m, Bits m ⟶ₚ ALLP _ : x = Int.ofNat m, A) ⟶ₚ
      eCase (ALLP m, Bits m ⟶ₚ ALLP _ : x = Int.negSucc m, A) ⟶ₚ splitOnE x A) := by
  pt_intro x A p n
  pt_change A
  pt_cases h : x < 0
  · pt
  · pt_apply n (x.natAbs - 1) (by omega)
    pt
  · pt_apply p x.natAbs (by change x = (x.natAbs : ℤ); omega)
    pt

@[pt_rule] theorem int_toNat : CanPT (INPUTP x : ℤ, Bits x.toNat) := by
  pt_intro x
  pt_destruct! x with [m _] [m _] <;> simp only [Int.toNat] <;> pt

@[pt_rule] theorem int_negOfNat :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (Int.negOfNat n)) := by
  pt_intro n _
  pt_via if n = 0 then 0 else Int.negSucc n.pred
  · pt
  · cases n <;> simp [Int.negOfNat]

@[pt_rule] theorem int_neg : CanPT (ApplyP (fun x : ℤ => -x)) := by
  pt_intro x
  pt_change Get (Int.neg x)
  pt_destruct! x with [m _] [m _] <;> unfold Int.neg <;> pt

@[pt_rule] theorem int_subNatNat :
    CanPT (ALLP m n : ℕ, Bits m ⟶ₚ Bits n ⟶ₚ Get (Int.subNatNat m n)) := by
  pt_intro m n _ _
  pt_via if n - m = 0 then Int.ofNat (m-n) else Int.negSucc (n-m).pred
  · pt
  · unfold Int.subNatNat; cases n-m <;> simp

@[pt_rule] theorem int_add : CanPT (ApplyP₂ (fun x y : ℤ => x + y)) := by
  pt_intro x y
  pt_change Get (Int.add x y)
  pt_destruct! x with [m _] [m _] <;> pt_destruct! y with [n _] [n _] <;>
    unfold Int.add <;> pt

@[pt_rule] theorem int_mul : CanPT (ApplyP₂ (fun x y : ℤ => x * y)) := by
  pt_intro x y
  pt_change Get (Int.mul x y)
  pt_destruct! x with [m _] [m _] <;> pt_destruct! y with [n _] [n _] <;>
    unfold Int.mul <;> pt

@[pt_rule] theorem int_sub : CanPT (ApplyP₂ (fun x y : ℤ => x - y)) := by
  pt_intro x y
  rw [sub_eq_add_neg]; pt

@[pt_rule] theorem int_lt : CanPT (ApplyP₂ (fun x y : ℤ => x < y)) := by
  pt_intro x y
  rw [← sub_neg]; pt

@[pt_rule] theorem int_le : CanPT (ApplyP₂ (fun x y : ℤ => x ≤ y)) := by
  pt_intro x y
  rw [← not_lt]; pt

@[pt_rule] theorem int_eq : CanPT (EqP ℤ) := by
  pt_intro x y
  rw [le_antisymm_iff]; pt

@[pt_rule] theorem int_min : CanPT (ApplyP₂ (fun x y : ℤ => min x y)) := by
  pt_intro x y
  rw [min_def]; pt

@[pt_rule] theorem int_max : CanPT (ApplyP₂ (fun x y : ℤ => max x y)) := by
  pt_intro x y
  rw [max_def]; pt

@[pt_rule] theorem int_abs : CanPT (ApplyP (fun x : ℤ => |x|)) := by
  pt_intro x
  pt_change Get (max x (-x)); pt

@[pt_rule] theorem int_sign : CanPT (ApplyP Int.sign) := by
  pt_intro x
  pt_via if x < 0 then -1 else if x = 0 then 0 else 1
  · pt
  · split
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    split
    · subst x; rfl
    rw [Int.sign_eq_one_of_pos (by omega)]

@[pt_rule] theorem int_pow : CanPT (ApplyP₂ (fun (x : ℤ) (n : ℕ) => x ^ n)) := by
  pt_intro x n
  pt_change Get (Int.pow x n)
  pt_destruct! x with [m _] [m _] <;> unfold Int.pow <;> pt

@[pt_rule] theorem int_emod : CanPT (ApplyP₂ Int.emod) := by
  pt_intro x y
  pt_destruct! x with [m _] [m _] <;> unfold Int.emod <;> pt

@[pt_rule] theorem int_mod : CanPT (ApplyP₂ (fun x y : ℤ => x % y)) := int_emod

@[pt_rule] theorem int_dvd : CanPT (ApplyP₂ (fun x y : ℤ => x ∣ y)) := by
  pt_intro x y
  rw [Int.dvd_iff_emod_eq_zero]; pt

@[pt_rule] theorem int_tdiv : CanPT (ApplyP₂ Int.tdiv) := by
  pt_intro x y
  pt_destruct! x with [m _] [m _] <;> pt_destruct! y with [n _] [n _] <;>
    unfold Int.tdiv <;> pt

@[pt_rule] theorem int_div : CanPT (ApplyP₂ (fun x y : ℤ => x / y)) := by
  pt_intro x y
  rw [Int.ediv_eq_tdiv]; pt

@[pt_rule] theorem int_ediv : CanPT (ApplyP₂ Int.ediv) := int_div

@[pt_rule] theorem int_fdiv : CanPT (ApplyP₂ Int.fdiv) := by
  pt_intro x y
  rw [Int.fdiv_eq_ediv]; pt

@[pt_rule] theorem int_tmod : CanPT (ApplyP₂ Int.tmod) := by
  pt_intro x y
  rw [Int.tmod_eq_emod]; pt

@[pt_rule] theorem int_fmod : CanPT (ApplyP₂ Int.fmod) := by
  pt_intro x y
  rw [Int.fmod_eq_emod]; pt

@[pt_rule] theorem int_bmod :
    CanPT (INPUTP x : ℤ, ALLP n, Bits n ⟶ₚ Get (x.bmod n)) := by
  pt (unfoldVal := Int.bmod)

@[pt_rule] theorem int_even : CanPT (ApplyP (fun x : ℤ => Even x)) := by
  pt_intro x
  rw [Int.even_iff]; pt

@[pt_rule] theorem int_odd : CanPT (ApplyP (fun x : ℤ => Odd x)) := by
  pt_intro x
  rw [Int.odd_iff]; pt

theorem size_int_add (x y : ℤ) :
    (x+y).natAbs.size ≤ x.natAbs.size + y.natAbs.size :=
  (Nat.size_le_size (Int.natAbs_add_le ..)).trans (size_add ..)

theorem size_int_mul (x y : ℤ) :
    (x*y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  rw [Int.natAbs_mul]
  exact size_mul ..

/-! ### Euclidean algorithm -/

namespace Euclid

private structure State where
  a : ℕ
  b : ℕ
  s : ℤ
  s' : ℤ
  t : ℤ
  t' : ℤ

private noncomputable def task (u : State) :=
  Bits u.a ⋏ₚ Bits u.b ⋏ₚ Get u.s ⋏ₚ Get u.s' ⋏ₚ Get u.t ⋏ₚ Get u.t'

private def step (u : State) : State :=
  if u.a = 0 then u else
  let q : ℤ := ((u.b / u.a : ℕ) : ℤ)
  ⟨u.b % u.a, u.a, u.s' - q*u.s, u.s, u.t' - q*u.t, u.t⟩

private theorem stepPT : CanPT (ALLP u, task u ⟶ₚ task (step u)) := by
  pt_intro u _
  unfold step
  pt_cases h : u.a = 0
  · pt
  · rw [ite_eq_left h]; pt
  · rw [ite_eq_right h]
    unfold task
    dsimp only
    pt

private def target (u : State) :=
  Nat.xgcdAux u.a u.s u.t u.b u.s' u.t'

private theorem invariant (u : State) : target u = target (step u) := by
  by_cases h : u.a = 0
  · rw [step, ite_eq_left h]
  · unfold target
    rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero h), ← Int.natCast_ediv, step, ite_eq_right h]

private theorem invariant_iter (u : State) (n : ℕ) :
    target u = target (step^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (invariant _)

private theorem halfMod {a b : ℕ} (h : 0 < b) (le : b ≤ a) :
    2 * (a % b) ≤ a := by
  have hb := Nat.mod_lt a h
  have he := Nat.mod_add_div a b
  have hl : b ≤ b * (a / b) := Nat.le_mul_of_pos_right _ (Nat.div_pos le h)
  omega

private theorem half (u : State) : 2 * (step (step u)).a ≤ u.a := by
  by_cases h : u.a = 0
  · simp [step, h]
  by_cases h' : u.b % u.a = 0
  · simp [step, h, h']
  simp only [step, h, ↓reduceIte, h']
  exact halfMod (Nat.pos_of_ne_zero h') (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

private theorem done (u : State) (k : ℕ) (h : u.a < 2^k) :
    (step^[2*k] u).a = 0 := by
  induction k generalizing u with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ] at h
    rw [Nat.mul_succ, Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    have := half u
    omega

private structure Bound (u : State) (N M : ℕ) : Prop where
  ha : u.a.size ≤ N
  hb : u.b.size ≤ N
  hs : u.s.natAbs.size ≤ M
  hs' : u.s'.natAbs.size ≤ M
  ht : u.t.natAbs.size ≤ M
  ht' : u.t'.natAbs.size ≤ M

private theorem sub_mul {x y : ℤ} {q N M : ℕ}
    (hx : x.natAbs.size ≤ M) (hq : q.size ≤ N) (hy : y.natAbs.size ≤ M) :
    (x-q*y).natAbs.size ≤ M + (N+1) := by
  refine (Nat.size_le_size (Int.natAbs_sub_le ..)).trans ((size_add_max ..).trans ?_)
  have := size_int_mul q y
  rw [Int.natAbs_natCast] at this
  omega

private theorem bound_step {u : State} {N M} (h : Bound u N M) :
    Bound (step u) N (M+(N+1)) := by
  rcases h with ⟨ha,hb,hs,hs',ht,ht'⟩
  have M' : M ≤ M+(N+1) := by omega
  unfold step
  split
  · exact ⟨ha,hb,hs.trans M',hs'.trans M',ht.trans M',ht'.trans M'⟩
  · have q := (Nat.size_le_size (Nat.div_le_self u.b u.a)).trans hb
    exact ⟨(Nat.size_le_size (Nat.mod_le ..)).trans hb, ha,
      sub_mul hs' q hs, hs.trans M', sub_mul ht' q ht, ht.trans M'⟩

private def start (a b : ℕ) : State := ⟨a,b,1,0,0,1⟩

private theorem bound (a b i : ℕ) :
    Bound (step^[i] (start a b)) (max a.size b.size) (1+i*(max a.size b.size+1)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, zero_mul, add_zero]
    constructor <;> simp [start]
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    exact bound_step ih

private theorem short :
    CanPT (ALLP (u : State) (N M : ℕ) (_ : Bound u N M),
      Little N ⟶ₚ Little M ⟶ₚ ShortTask (task u)) := by
  pt_intro u N M h _ _
  pt_have := little_le _ _ pt_arrow h.ha
  · pt
  pt_have := little_le _ _ pt_arrow h.hb
  · pt
  pt_have := little_le _ _ pt_arrow h.hs
  · pt
  pt_have := little_le _ _ pt_arrow h.hs'
  · pt
  pt_have := little_le _ _ pt_arrow h.ht
  · pt
  pt_have := little_le _ _ pt_arrow h.ht'
  · pt
  unfold task
  pt

theorem algorithm :
    CanPT (ALLP a b : ℕ, Bits a ⟶ₚ Bits b ⟶ₚ (Bits (a.gcd b) ⋏ₚ Get (a.xgcd b))) := by
  pt_intro a b _ _
  let u := step^[2*a.size] (start a b)
  pt_have : task u
  · pt_apply loopPT (2*a.size) (fun i => task (step^[i] (start a b)))
    · pt
    · rw [Function.iterate_zero_apply]
      unfold task start
      dsimp only
      pt
    · pt_intro i _ _
      rw [Function.iterate_succ_apply']
      pt_apply stepPT
      pt
    · pt_intro i _
      pt_apply short _ _ _ (bound a b i) <;> pt
  have z : u.a = 0 := done (start a b) a.size (Nat.lt_size_self a)
  have h : (a.gcd b, a.xgcd b) = (u.b, (u.s',u.t')) := by
    rw [← Nat.xgcdAux_val]
    change target (start a b) = _
    have : target (start a b) = target u := invariant_iter ..
    rw [this, target, z, Nat.xgcd_zero_left]
  rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  pt

end Euclid

attribute [pt_rule] Euclid.algorithm

@[pt_rule] theorem nat_gcdA :
    CanPT (ALLP a b : ℕ, Bits a ⟶ₚ Bits b ⟶ₚ Get (a.gcdA b)) := by
  pt (unfoldVal := Nat.gcdA)

@[pt_rule] theorem nat_gcdB :
    CanPT (ALLP a b : ℕ, Bits a ⟶ₚ Bits b ⟶ₚ Get (a.gcdB b)) := by
  pt (unfoldVal := Nat.gcdB)

@[pt_rule] theorem int_gcd :
    CanPT (INPUTP x y : ℤ, Bits (x.gcd y)) := by
  pt_intro x y
  rw [Int.gcd_def]
  pt

@[pt_rule] theorem int_gcdA : CanPT (ApplyP₂ Int.gcdA) := by
  pt_intro x y
  pt_destruct! x with [m _] [m _] <;> unfold Int.gcdA <;> pt

@[pt_rule] theorem int_gcdB : CanPT (ApplyP₂ Int.gcdB) := by
  pt_intro x y
  pt_destruct! y with [n _] [n _] <;> unfold Int.gcdB <;> pt

@[pt_rule] theorem nat_coprime :
    CanPT (ALLP a b : ℕ, Bits a ⟶ₚ Bits b ⟶ₚ Get (a.Coprime b)) := by
  pt (unfoldVal := Nat.Coprime)

@[pt_rule] theorem nat_gcd : CanPT (ApplyP₂ Nat.gcd) := by
  pt_intro a b
  pt_cases h : a = 0
  · pt
  · rw [h, Nat.gcd_zero_left]; pt
  pt_apply nat_of_bits_le _ a
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_left ..)) <;> pt

@[pt_rule] theorem bits_lcm :
    CanPT (ALLP a b : ℕ, Bits a ⟶ₚ Bits b ⟶ₚ Bits (a.lcm b)) := by
  pt_intro a b _ _
  unfold Nat.lcm
  pt

@[pt_rule] theorem nat_lcm : CanPT (ApplyP₂ Nat.lcm) := by
  pt (unfoldVal := Nat.lcm)

@[pt_rule] theorem int_lcm :
    CanPT (INPUTP x y : ℤ, Bits (x.lcm y)) := by
  pt_intro x y
  rw [Int.lcm_def]; pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
