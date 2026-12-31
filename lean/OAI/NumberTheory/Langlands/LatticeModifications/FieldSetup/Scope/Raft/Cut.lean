module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

/-!
# Two blocks suffice

To orient, split each Frobenius orbit's steps after the first m of them,
m = number of negative steps there. Then the total positions close orbitwise
(the first coordinate by choice of cut; the last then by neutrality), so
we can integrate to a bounded position vector by partial sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

namespace Cut

open Tori Classical

private lemma crossing {I : Type} {n : ℕ} (q : I ≃ Fin n) (w : I → Bool)
    (s : Finset I) :
    ∃ v : Fin (n+1),
      ∑ i ∈ s, ((if (q i).succ ≤ v then (1:ℤ) else 0) - (if w i then 0 else 1)) = 0 := by
  let f (v : Fin (n+1)) :=
    ∑ i ∈ s, ((if (q i).succ ≤ v then (1:ℤ) else 0) - (if w i then 0 else 1))
  change ∃ v, f v = 0
  by_contra! h
  have neg (v) : f v < 0 := by
    refine lt_of_le_of_ne ?_ (h v)
    induction v using Fin.induction with
    | zero =>
      refine Finset.sum_nonpos (fun i _ => ?_)
      simp
      split <;> decide
    | succ r ih =>
      replace ih := lt_of_le_of_ne ih (h _)
      have : f r.succ - f r.castSucc ≤ 1 := by
        unfold f
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ i ∈ s, if i = q.symm r then (1:ℤ) else 0 := Finset.sum_le_sum fun i _ => by
            rw [← q.apply_eq_iff_eq, q.apply_symm_apply]
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
            split_ifs <;> omega
          _ ≤ _ := by simp; split <;> decide
      omega
  refine (neg (Fin.last n)).not_ge (Finset.sum_nonneg (fun i _ => ?_))
  simp [Fin.le_last]
  split <;> decide

private lemma axis {n} (hn : 2 ≤ n) {E : Type} (s : Step n E) (hr : s.rank = 1)
    (d : Bool) (j) :
    s.eta d s.factor j =
      (if j.val = 0 then 1 else if j.val+1 = n then -1 else 0) *
        ((if d then 1 else 0) - (if s.down then 0 else 1)) -
      (if j.val+1 = n then 1 else 0) * s.charge := by
  cases d <;> cases h : s.down <;> simp [Step.eta, Step.charge, hr, h] <;> split_ifs <;> omega

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
  (a : Arrangement S.n S.Emb S.Leg)

private abbrev e (i) := (a.step i).factor
private abbrev v (i) := l.above (e a i)

private def orbit (u) := Finset.univ.filter fun i => v l a i = u

private lemma charge_zero (h : Neutral l.perm a.profile.word) (u) :
    ∑ i ∈ orbit l a u, (a.step i).charge = 0 := by
  have H := h (fun e => if l.above e = u then 1 else 0) (fun _ => by rw [l.above_perm_lap])
  unfold Step.chargeSum at H
  rw [show a.profile.word = a.order.map a.step from rfl, List.map_map,
    ← List.sum_toFinset _ a.nodup, show a.order.toFinset = Finset.univ from by
      ext; simp [a.mem]] at H
  simpa [orbit, v, e, Finset.sum_filter, Function.comp_def, ite_mul] using H

private def sep (u) := (crossing a.legEquiv.symm (fun i => (a.step i).down)
  (orbit l a u)).choose

private def side (i) := decide ((a.legEquiv.symm i).succ ≤ sep l a (v l a i))

private abbrev w (i j) :=
  (a.step i).eta (side l a i) (e a i) j

private lemma w_zero (h : Neutral l.perm a.profile.word) (u j) :
    ∑ i ∈ orbit l a u, w l a i j = 0 := by
  have eq : ∑ i ∈ orbit l a u, ((if side l a i then (1:ℤ) else 0) -
      (if (a.step i).down then 0 else 1)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
      (crossing a.legEquiv.symm (fun i => (a.step i).down) (orbit l a u)).choose_spec
    rw [side, (Finset.mem_filter.mp hi).2, sep]
    simp
  simp_rw [w, e, axis S.hn _ (a.rank_one _)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    charge_zero l a h, eq]
  simp

private def rep (u) := (l.above_surjective u).choose

private def offset (d : S.Emb) (j : Fin S.n) : ℤ :=
  let k := rep l (l.above d);
  -∑ i ∈ orbit l a (l.above d), if l.bearing k (e a i) ≤ l.bearing k d then w l a i j else 0

private lemma degree (h : Neutral l.perm a.profile.word) :
    GoodD l.perm (fun i => (a.step i).eta (side l a i)) (offset l a) := by
  funext d j
  rw [shift_apply]
  simp only [Pi.add_apply, Finset.sum_apply, offset]
  have he : l.above (l.perm.symm d) = l.above d := by
    simpa using (l.above_perm_lap (l.perm.symm d)).symm
  rw [he]
  generalize hk : rep l (l.above d) = k
  have hk' : l.above k = l.above d := by rw [← hk]; exact (l.above_surjective _).choose_spec
  have s : (∑ i, (a.step i).eta (side l a i) d j) =
      ∑ i ∈ orbit l a (l.above d),
        if l.bearing k (e a i) = l.bearing k d then w l a i j else 0 := by
    rw [orbit, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases eq : e a i = d
    · subst d; simp [w, v]
    rw [Step.eta_turn, ite_eq_right (fun he => eq he.1.symm)]
    split
    · rename_i hem
      rw [ite_eq_right (fun hx => eq (l.bearing_inj (hk'.trans hem.symm) hk' hx))]
    · rfl
  rw [s]
  by_cases de : d = k
  · rw [← de]
    have a1 := l.bearing_lap d
    simp_rw [l.bearing_self, Nat.le_zero]
    rw [neg_add_cancel, neg_eq_zero]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (w_zero l a h _ j)
    rw [ite_eq_left (by have := l.bearing_lt d (e a i); omega)]
  · have eq : l.bearing k d = l.bearing k (l.perm.symm d) + 1 := by
      simpa using l.bearing_succ (hk'.trans he.symm) (by simpa)
    rw [eq, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega

private lemma bound (d j) :
    |offset l a d j| ≤ (Fintype.card S.Leg : ℤ) := by
  rw [offset]
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ orbit l a (l.above d), (1 : ℤ) := Finset.sum_le_sum fun i _ => by
      rw [w, Step.eta_turn]
      split <;> try decide
      split
      · split <;> decide
      · decide
    _ ≤ _ := by simpa using Finset.card_le_univ (orbit l a (l.above d))

lemma build (q : S.QuakeShape) (s) (h : Neutral l.perm (q.profile s).word) :
    ∃ b : l.Raft, b.shape = q ∧ b.side = s := by
  let a := q.arr s
  refine ⟨⟨q, s, h, fun d => sep l a (l.above d),
    fun i => (a.step i).eta (side l a i),
    offset l a, fun _ => rfl, degree l a h, bound l a, ?_⟩, rfl, rfl⟩
  intro d hd
  have : orbit l a (l.above d) = ∅ := by
    ext i; simpa [orbit] using hd i
  funext j
  simp [offset, this]

end Cut
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
