module

public import Mathlib.Algebra.BigOperators.Fin
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.CircuitIndex

/-!
# Tree bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

@[simp] lemma level_none : T.level none = 0 := rfl
@[simp] lemma level_some (e : T.Edge) : T.level (some e) = e.path.length+1 := rfl

lemma level_le (q : T.Pool) : T.level q ≤ T.N := by
  cases q with
  | none => simp
  | some e => exact e.short

@[simp] lemma left_val : T.left.val = false := rfl
@[simp] lemma right_val (h : T.pair = true) : (T.right h).val = true := rfl

lemma lane_cases (l : T.Lane) :
    l = T.left ∨ ∃ h, l = T.right h := by
  rcases l with ⟨_ | _, h⟩
  · exact .inl rfl
  · exact .inr ⟨Bool.eq_true_of_true_le h, rfl⟩

lemma lane_eq (h : T.pair = false) (l : T.Lane) : l = T.left := by
  rcases lane_cases l with h' | ⟨h', _⟩
  · exact h'
  · simp [h] at h'

lemma tier_le (i : T.Row) : T.tier i ≤ 2*T.N+1 := by
  unfold tier
  have := level_le i.1
  cases i.2.val <;> simp <;> omega

@[simp] lemma feed_none (l : T.Lane) : feed (none, l) = none := rfl
@[simp] lemma Edge.feed_dst (e : T.Edge) : feed e.dst = some e := by simp [Edge.dst, feed]

lemma feed_eq_some {i : T.Row} {e : T.Edge} : feed i = some e ↔ i = e.dst := by
  refine ⟨?_, fun h => h ▸ e.feed_dst⟩
  rcases i with ⟨_|e', l⟩
  · simp
  · simp only [feed]
    split
    · rintro h; cases h
      subst l; rfl
    · simp

lemma Edge.dst_inj : Function.Injective (Edge.dst (T := T)) := by
  intro e e' h
  simpa only [Edge.feed_dst, Option.some.injEq] using congrArg feed h

@[simp] lemma carry_nil (l : T.Lane) : T.carry l [] = (none, l) := rfl

@[simp] lemma carry_none (l : T.Lane) (w : T.Path) : T.carry l (none::w) = T.carry l w := rfl

lemma carry_some (l : T.Lane) (w : T.Path) (j : Fin T.B) (h : w.length < T.N) :
    T.carry l (some j::w) = Edge.dst ⟨l, w, h, j⟩ := by
  simp [carry, carryPool, h, Edge.dst]

lemma Edge.carry_eq_dst (e : T.Edge) : T.carry e.lane (some e.slot::e.path) = e.dst :=
  carry_some _ _ _ e.short

lemma level_carry (l : T.Lane) (w : T.Path) : T.level (T.carry l w).1 ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    cases i with
    | none => rw [carry_none]; exact Nat.le_succ_of_le ih
    | some j =>
      simp only [carry, carryPool]
      split <;> simp

lemma carry_inj {l l' : T.Lane} {w w' : T.Path}
    (hw : w.length ≤ T.N) (hlen : w.length = w'.length)
    (h : T.carry l w = T.carry l' w') : l = l' ∧ w = w' := by
  have : l = l' := congrArg Prod.snd h
  subst l'
  refine ⟨rfl, ?_⟩
  induction w generalizing w' with
  | nil => simpa using hlen.symm
  | cons i w ih =>
    rcases w' with _|⟨i', w'⟩
    · simp at hlen
    have len : w.length = w'.length := Nat.succ.inj hlen
    have hw0 : w.length < T.N := hw
    have hw' : w'.length < T.N := len ▸ hw0
    cases i <;> cases i'
    · rw [ih hw0.le len h]
    · rw [carry_none, carry_some _ _ _ hw'] at h
      have := level_carry l w
      rw [h] at this
      change w'.length+1 ≤ w.length at this
      omega
    · rw [carry_some _ _ _ hw0, carry_none] at h
      have := level_carry l w'
      rw [← h] at this
      change w.length+1 ≤ w'.length at this
      omega
    · rw [carry_some _ _ _ hw0, carry_some _ _ _ hw'] at h
      cases Edge.dst_inj h
      rfl

lemma Edge.src_lt (e : T.Edge) : T.level e.src.1 < T.level e.dst.1 :=
  Nat.lt_succ_of_le (level_carry e.lane e.path)
lemma Edge.src_ne (e : T.Edge) : e.src ≠ e.dst :=
  fun h => (lt_irrefl _ <| h ▸ e.src_lt)

lemma tier_lt {i j : T.Row} (h : T.level i.1 < T.level j.1) : T.tier i < T.tier j := by
  unfold tier
  cases i.2.val <;> simp <;> omega

/-! ## Paths of prescribed depth -/

abbrev Paths (T : MeterTree) (n : ℕ) := List.Vector (Option (Fin T.B)) n

lemma paths_card (T : MeterTree) (n : ℕ) : Fintype.card (T.Paths n) = (T.B+1)^n := by
  simp [Paths]

variable {M : Type*} [AddCommMonoid M]

/-- Create edge at given depth. -/
def edgeAt {n : ℕ} (h : n < T.N) (l : T.Lane) (w : T.Paths n) (j : Fin T.B) : T.Edge :=
  ⟨l, w.1, w.2.symm ▸ h, j⟩

lemma edges_sum (f : T.Edge → M) :
    ∑ e, f e = ∑ n : Fin T.N, ∑ l, ∑ w, ∑ j, f (edgeAt n.isLt l w j) := by
  rw [← Equiv.sum_comp T.edgeEquiv f, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rfl

lemma pools_sum (f : ℕ → M) :
    ∑ x, f (T.level x) = f 0 +
      ∑ n : Fin T.N, (Fintype.card T.Lane * ((T.B+1)^n.val * T.B)) • f (n.val+1) := by
  rw [Fintype.sum_option, edges_sum]
  simp [edgeAt, mul_nsmul']

lemma edges_sum_short (f : T.Edge → M) {L : ℕ} (hL : L ≤ T.N) :
    ∑ e : T.Edge with e.path.length < L, f e =
      ∑ n : Fin L, ∑ l, ∑ w, ∑ j, f (edgeAt (n.isLt.trans_le hL) l w j) := by
  rw [Finset.sum_filter, edges_sum]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hL) (Fin.castLE_injective hL).injOn
    (by simp) ?_ ?_
  · intro n _ hn
    have h : ¬ n.val < L := by
      intro h
      exact hn ⟨⟨_, h⟩, Finset.mem_univ _, rfl⟩
    simp [edgeAt, h]
  · intro n _
    simp [edgeAt]

lemma pools_sum_short (f : ℕ → M) {L : ℕ} (hL : L ≤ T.N) :
    ∑ x : T.Pool with T.level x ≤ L, f (T.level x) = f 0 +
      ∑ n : Fin L, (Fintype.card T.Lane * ((T.B+1)^n.val * T.B)) • f (n.val+1) := by
  rw [Finset.sum_filter, Fintype.sum_option]
  simp only [level_none, level_some, Nat.zero_le, ite_true]
  change f 0 + ∑ e : T.Edge, (if e.path.length < L then _ else _) = _
  rw [← Finset.sum_filter, edges_sum_short _ hL]
  simp [edgeAt, mul_nsmul']

lemma lane_card (T : MeterTree) :
    Fintype.card T.Lane = 1 + T.pair.toNat := by
  cases T with
  | mk b N pair =>
    change Fintype.card {x : Bool // x ≤ pair} = 1 + pair.toNat
    cases pair <;> decide

private lemma geom (a b n : ℕ) :
    a + ∑ i : Fin n, a * ((b+1)^i.val * b) = (b+1)^n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [pow_succ, mul_add, mul_one, add_mul, add_comm (_ * a)]
    rw [Nat.mul_comm a (_ * b)]

lemma rows_card_le (T : MeterTree) :
    Fintype.card T.Row ≤ (T.B+1)^T.N * 4 := by
  have hl : 1 ≤ Fintype.card T.Lane := by rw [lane_card]; omega
  have hu : Fintype.card T.Lane ≤ 2 := by rw [lane_card]; cases T.pair <;> decide
  have h := pools_sum (T := T) (fun _ => (1:ℕ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ] at h
  have hp : Fintype.card T.Pool ≤ (T.B+1)^T.N * 2 := by
    rw [h]
    refine (Nat.add_le_add_right hl _).trans ?_
    rw [geom]
    exact Nat.mul_le_mul_left _ hu
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul hp hu).trans
  exact le_of_eq (Nat.mul_assoc ..)

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

