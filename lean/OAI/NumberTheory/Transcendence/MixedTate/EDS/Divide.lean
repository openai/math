module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Shores

/-!
# Cancelling the vertex divisor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

namespace Shores

open Finset

variable {k : Type*} [Field k]
variable {P : T k ℕ}

/-! ## Lowering -/

def down : T k ℕ →ₗ[k] T k ℕ :=
  lift fun
    | [] => 0
    | i::w => ∑ j ∈ range i, W k (j::w)

lemma down_nil : down (W k []) = 0 := lift_W _ _

lemma down_cons (i w) : down (W k (i::w)) = ∑ j ∈ range i, W k (j::w) := lift_W _ _

lemma down_empty (P : T k ℕ) : down P [] = 0 := by
  induction P using induct with
  | word w => cases w <;> simp [down_nil, down_cons]
  | _ => simp [*]

lemma down_diff (P : T k ℕ) (i v) :
    down P (i::v) = down P ((i+1)::v) + P ((i+1)::v) := by
  induction P using induct with
  | word w =>
    cases w with
    | nil => simp [down_nil]
    | cons j w =>
      by_cases e : w = v
      · simp [down_cons,e]
        split_ifs <;> first | omega | simp
      · simp [down_cons,e]
  | add _ _ h g =>
    rw [map_add, coeff_add, h, g, add_add_add_comm, coeff_add, coeff_add]
  | smul _ _ h => rw [map_smul, coeff_smul, h, mul_add, coeff_smul, coeff_smul]
  | zero => simp

abbrev Fits (n : ℕ) (P : T k ℕ) := On (fun w => w.length + w.sum < n) P

lemma Fits.residual {n} (h : Fits (n+1) P) (i) : Fits n (res i P) :=
  (h.tail i).mono (by simp; intros; omega)

lemma Fits.lower {n} (h : Fits (n+1) P) : Fits n (down P) := by
  refine h.image down ?_
  rintro (_|⟨i,w⟩) hw
  · rw [down_nil]; exact On.zero
  rw [down_cons]
  change _ ∈ space _ _
  refine sum_mem fun j hj => On.word ?_
  simp at hw hj ⊢
  omega

/-! ## Cancellation -/

lemma sum_scaled (r : k) (u : List k) : (u.map (r*·)).sum = r * u.sum := by
  simpa using List.sum_map_mul_left u id r

/-- Dependence of evaluations on the field parameter. -/
lemma scaled_eval (t : k) (P : T k ℕ) (u : List k) :
    ∃ f : Polynomial k, ∀ r, f.eval r = eval (r*t) (u.map (r*·)) P := by
  induction P using induct_left generalizing u with
  | one =>
    cases u
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [eval,path]⟩
  | add _ _ i j =>
    obtain ⟨f,h⟩ := i u
    obtain ⟨g,h'⟩ := j u
    exact ⟨f+g, by simp [h,h']⟩
  | smul c _ i =>
    obtain ⟨f,h⟩ := i u
    exact ⟨Polynomial.C c * f, by simp [h]⟩
  | letter i P ih =>
    cases u with
    | nil => exact ⟨0, by simp⟩
    | cons x u =>
      obtain ⟨f,h⟩ := ih u
      let L z := Polynomial.X * Polynomial.C (R := k) z
      refine ⟨slot (L t) (L (x+u.sum)) i * f, ?_⟩
      intro r
      rw [Polynomial.eval_mul,h]
      have hL z : (L z).eval r = r * z := by simp only [L, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rcases i with _|_|i <;> simp [slot,hL,eval,path,sum_scaled,← mul_add]

lemma cancel_vertex [Infinite k]
    (h : ∀ t, t ≠ 0 → ∀ u v, Small t u → u ≠ [] →
      (u.sum + v.sum + 1) * S t P u v = 0)
    (t) (ht : t ≠ 0) (u v) (hu : Small t u) (hne : u ≠ []) :
    S t P u v = 0 := by
  choose f hf using scaled_eval t P
  let p := shuffleSum f u v
  have hp (r) : p.eval r = S (r*t) P (u.map (r*·)) (v.map (r*·)) := by
    change Polynomial.evalRingHom r (shuffleSum _ _ _) = _
    rw [map_shuffleSum,S,shuffleSum_map]
    exact shuffleSum_congr (fun w _ => hf w r)
  let q := Polynomial.X * Polynomial.C (u.sum + v.sum) + 1
  have hq (r) : q.eval r = r * (u.sum + v.sum) + 1 := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one]
  have hne' : q ≠ 0 := by
    intro g
    simpa [g] using hq 0
  have hpoly : Polynomial.X * (q * p) = 0 := by
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul,
        hq, hp, mul_add, ← sum_scaled, ← sum_scaled, Polynomial.eval_zero]
    by_cases e : r = 0
    · exact mul_eq_zero_of_left e _
    · refine mul_eq_zero_of_right _ (h _ (mul_ne_zero e ht) _ _ ?_ (by simpa))
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
      rcases hu y hy with rfl|rfl <;> simp [Tiny]
  simp [hne'] at hpoly
  simpa [hpoly] using (hp 1).symm

open CharTwo
variable [CharP k 2]

lemma sum_slot (t x : k) (i : ℕ) :
    (x+1) * (∑ j ∈ range (i+2), slot t x j) = slot t x (i+2) := by
  induction i with
  | zero =>
    simp [sum_range_succ,slot,← add_assoc, add_comm 1 x]
  | succ i ih =>
    rw [sum_range_succ, mul_add, ih, add_mul, one_mul, add_comm (x * _)]
    rw [CharTwo.add_cancel_left, mul_comm]
    simp [slot,pow_succ,mul_assoc]

lemma evaluation_down (h : Shallow 1 P) (t) {u} (hu : u ≠ []) :
    (u.sum + 1) * eval t u (down P) = eval t u P := by
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil hu
  induction h using On.induct with
  | word w hw =>
    rcases w with _|⟨(_|_|i),v⟩
    · simp [down_nil,eval,path,pair]
    · simp [dep] at hw
    · simp [dep] at hw
    · rw [down_cons, map_sum]
      simp only [List.sum_cons,eval,path,test_W,pair,← sum_mul]
      rw [← mul_assoc,sum_slot]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,map_add,mul_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,map_smul,mul_smul_comm,a]

variable [Infinite k]

lemma Dry.lower (h : Dry 0 P) (hs : Shallow 1 P) : Dry 0 (down P) := by
  rw [dry_zero_iff]
  refine ⟨down_empty _, cancel_vertex (fun t ht u v hu hn => ?_)⟩
  rw [← (dry_zero_iff.mp h).2 t ht u v hu hn, S, ← shuffleSum_mul_left]
  refine shuffleSum_congr (fun w hw => ?_)
  rw [← sum_shuffle hw]
  apply evaluation_down hs
  have := length_of_mem_shuffles hw
  exact fun e => by simpa [e,hn] using this.symm

/-! ## The obstruction theorem -/

/-- `Dry` forbids depth as large as the mask. -/
lemma Dry.forbid {m} (h : Dry m P) : Shallow m P := by
  obtain ⟨n,fit⟩ : ∃ n, Fits n P := by
    obtain ⟨n,g⟩ := bounded (fun w => w.length + w.sum) P
    exact ⟨n+1,g.mono (fun _ => Nat.lt_succ_of_le)⟩
  induction n generalizing P m with
  | zero => exact fit.mono (by simp)
  | succ n ih =>
    by_cases e : P = 0
    · rw [e]; exact On.zero
    obtain ⟨w,hw,maximal⟩ := has_max dep e
    by_cases depth : dep w < m
    · exact maximal.mono (fun _ h' => h'.trans_lt depth)
    exfalso
    apply hw
    have d := h.mono (not_lt.mp depth)
    have s : Shallow (dep w + 1) P := maximal.mono (fun _ => Nat.lt_succ_of_le)
    cases r : dep w with
    | zero =>
      -- Lower top weight by cancelling the vertex divisor.
      rw [r] at d s
      have hz : down P = 0 := (ih (d.lower s) fit.lower).eq_zero (by simp)
      rcases w with _ | ⟨(_|i),v⟩
      · exact (dry_zero_iff.mp d).1
      · simp [dep] at r
      · simpa [hz] using (down_diff P i v).symm
    | succ j =>
      -- Lower top weight by extracting a residual.
      rw [r] at d s
      cases w with
      | nil => simp [dep] at r
      | cons i v =>
        by_cases hi : i ≤ 1
        · simp [dep, hi] at r
          rw [← coeff_res]
          exact (ih (d.residual s hi) (fit.residual i)).off (by simp [r])
        · simp [dep,hi] at r

lemma Dry.zero (h : Dry 0 P) : P = 0 :=
  h.forbid.eq_zero (by simp)

end Shores

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
