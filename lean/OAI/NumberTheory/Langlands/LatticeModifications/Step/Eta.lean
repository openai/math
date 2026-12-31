module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Cochar

/-!
# Extremal cocharacters and aligned histograms

Step convention: downward has positive valuation, dominant means valuations weakly
decreasing. `Step.eta s true` is the dominant and `Step.eta s false` the
anti-dominant cocharacter for step `s`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {Emb : Type}
open Classical

def eta (s : Step n Emb) (dom : Bool) : Cochar n Emb := fun e i =>
  let hit := if s.down = dom then i.val < s.rank else n ≤ i.val + s.rank
  if s.factor = e ∧ hit then (if s.down then 1 else -1) else 0

variable (s : Step n Emb)

lemma eta_map (θ : Equiv.Perm Emb) (d : Bool) :
    (s.map θ).eta d = Tori.shift θ (s.eta d) := by
  ext
  simp [eta, Tori.shift_apply, Equiv.eq_symm_apply]
  congr

lemma eta_rev (d : Bool) : s.rev.eta d = -s.eta (!d) := by
  ext e i
  simp only [eta, Pi.neg_apply, rev_factor, rev_down, rev_rank,
    Bool.not_eq_eq_eq_not, apply_ite Neg.neg]
  cases s.down <;> simp

theorem eta_dom (e : Emb) : Antitone (s.eta true e) := by
  intro i j hij
  by_cases h : s.factor = e <;> cases hd : s.down <;>
    simp [eta, h, hd] <;> split_ifs <;> omega

/-- Balanced block with a specified multiplicity per factor. -/
structure Balanced (m : Emb → ℕ) (w : List (Step n Emb)) : Prop where
  rank : ∀ s ∈ w, s.rank = 1
  count [DecidableEq Emb] : ∀ s : Step n Emb, s.rank = 1 → w.count s = m s.factor

variable {w v : List (Step n Emb)} {m : Emb → ℕ}

theorem Balanced.perm (h : Balanced m w) (e : w.Perm v) : Balanced m v :=
  ⟨fun _ hs => h.rank _ (e.mem_iff.mpr hs), fun s hr => by
    rw [← e.count_eq]
    exact h.count s hr⟩

/-- Sum on a dominant balanced block. If `n=1` the contributions cancel. -/
def blockMu (n : ℕ) (m : Emb → ℕ) : Cochar n Emb :=
  fun e i => (if i.val = 0 then m e else 0 : ℤ) - if i.val + 1 = n then m e else 0

theorem shift_blockMu (n : ℕ) (m : Emb → ℕ) (θ : Equiv.Perm Emb)
    (h : ∀ e, m (θ e) = m e) : Tori.shift θ (blockMu n m) = blockMu n m := by
  ext e i
  simp only [Tori.shift_apply, blockMu, show m (θ.symm e) = m e by rw [← h (θ.symm e),
    θ.apply_symm_apply]]


theorem Balanced.sum_eta (h : Balanced m w) (d : Bool) :
    (w.map (fun s => s.eta d)).sum =
    if d then blockMu n m else -(blockMu n m) := by
  ext e i
  let A (b) : Step n Emb := ⟨e, b, 1, by omega, by have := i.isLt; omega⟩
  let P (b : Bool) := if b = d then i.val < 1 else n ≤ i.val + 1
  have factor (l : List (Step n Emb)) (hl : ∀ s ∈ l, s.rank = 1) :
      (l.map (fun s => s.eta d)).sum e i =
        (if P true then l.count (A true) else 0 : ℤ) -
         if P false then l.count (A false) else 0 := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply,
          ih (fun s h => hl _ (List.mem_cons_of_mem _ h))]
      have hr := hl s List.mem_cons_self
      have eq (b) : s = A b ↔ s.factor = e ∧ s.down = b := by
        exact ⟨fun he => by rw [he]; exact ⟨rfl,rfl⟩,
               fun he => Step.ext he.1 he.2 hr⟩
      simp only [List.count_cons, beq_iff_eq, eq]
      change (if s.factor = e ∧ _ then _ else 0 : ℤ) + _ = _
      rw [hr]
      change (if s.factor = e ∧ P s.down then _ else 0 : ℤ) + _ = _
      cases s.down <;> by_cases h : s.factor = e <;> simp [h] <;> split_ifs <;> omega
  rw [factor w h.rank, h.count _ rfl, h.count _ rfl]
  have ilast : n ≤ i.val + 1 ↔ i.val + 1 = n := by omega
  cases d <;> simp [A, P, blockMu, ilast]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
