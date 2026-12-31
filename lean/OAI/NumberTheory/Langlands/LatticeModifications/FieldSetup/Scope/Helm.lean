module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Tack

/-!
# The walk in each pass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Tack

abbrev quay (r : l.Tack) := l.above r.e

def fore (r : l.Tack) : l.Tack :=
  if r.i then ⟨r.e, false⟩ else ⟨l.perm r.e, true⟩

lemma fore_aft (r : l.Tack) : r.fore.aft = r := by
  rcases r with ⟨_, _|_⟩ <;> simp [fore, aft]

lemma aft_fore (r : l.Tack) : r.aft.fore = r := by
  rcases r with ⟨_, _|_⟩ <;> simp [fore, aft]

lemma quay_fore (r : l.Tack) : r.fore.quay = r.quay := by
  rw [quay, ← r.fore.aft_above, r.fore_aft]

def equiv (l : S.Scope p) : l.Tack ≃ S.Emb × Bool :=
  ⟨fun r => (r.e, r.i), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Finite l.Tack := Finite.of_equiv _ (equiv l).symm
instance : Nonempty l.Tack := S.emb_nonempty.map (fun e => ⟨e, true⟩)

lemma card (l : S.Scope p) : Nat.card l.Tack = Nat.card S.Emb * 2 := by
  rw [Nat.card_congr (equiv l), Nat.card_prod]; simp

end Tack

/-- Pointer in each Frobenius orbit. -/
def Helm (l : S.Scope p) :=
  {w : AbovePrime F p → l.Tack // ∀ u, (w u).quay = u}

namespace Helm

instance : Finite l.Helm := by
  have := Finite.of_surjective _ l.above_surjective
  unfold Helm
  infer_instance

abbrev cursor (w : l.Helm) := w.val

def Here (w : l.Helm) (r : l.Tack) : Prop := w.cursor r.quay = r

open Classical

def push (w : l.Helm) (r : l.Tack) : l.Helm :=
  ⟨Function.update w.cursor r.quay r.fore, fun u => by
    by_cases h : u = r.quay
    · subst u; simpa using r.quay_fore
    · simpa [h] using w.property u⟩

lemma push_here (w : l.Helm) (r) : (w.push r).cursor r.quay = r.fore := by
  simp [cursor, push]

lemma push_other (w : l.Helm) {r : l.Tack} {u} (h : u ≠ r.quay) :
    (w.push r).cursor u = w.cursor u := Function.update_of_ne h ..

/-- Start-of-pass condition. -/
def High (w : l.Helm) : Prop := ∀ u, (w.cursor u).i = true

lemma exists_high : ∃ w : l.Helm, w.High := by
  choose e eq using l.above_surjective
  exact ⟨⟨fun u => ⟨e u, true⟩, eq⟩, fun _ => rfl⟩

structure Course (w : l.Helm) (d : Finset l.Tack) : Prop where
  pair (e) : ⟨e, false⟩ ∈ d → ⟨e, true⟩ ∈ d
  cursor_gap (u) : (w.cursor u).i = false → (w.cursor u).aft ∈ d ∧ w.cursor u ∉ d
  transition {r} : r.aft ∈ d → r ∉ d → w.Here r

variable {w : l.Helm} {d : Finset l.Tack} {k : l.Tack}

lemma High.start (h : w.High) : w.Course ∅ :=
  ⟨by simp, fun u hf => by simp [h u] at hf, by simp⟩

lemma Course.finish (c : w.Course d) (all : ∀ k, k ∈ d) : w.High := by
  intro u
  by_contra! h
  exact (c.cursor_gap u (by simpa using h)).2 (all _)

lemma Course.mate (c : w.Course d) (h : w.Here k) (i : k.i = false) : k.aft ∈ d := by
  have := c.cursor_gap k.quay
  rw [h] at this
  exact (this i).1

lemma Course.advance (c : w.Course d) (h : w.Here k) (nd : k ∉ d) :
    (w.push k).Course (insert k d) := by
  constructor
  · intro e m
    rcases Finset.mem_insert.mp m with eq|old
    · subst k; exact Finset.mem_insert_of_mem (c.mate h rfl)
    · exact Finset.mem_insert_of_mem (c.pair _ old)
  · intro u
    by_cases eq : u = k.quay
    · rw [eq, push_here, k.fore_aft]
      rcases k with ⟨e, _|_⟩
      · rintro ⟨⟩
      · simpa [Tack.fore] using mt (c.pair e) nd
    rw [push_other w eq]
    intro i
    obtain ⟨m, n⟩ := c.cursor_gap u i
    have : w.cursor u ≠ k := by intro e; exact eq (by rw [← e, w.property u])
    simp [m, n, this]
  · intro r m n
    unfold Here
    rcases Finset.mem_insert.mp m with eq|old
    · subst k
      rw [show r.quay = r.aft.quay from r.aft_above.symm, push_here, r.aft_fore]
    have hr := c.transition old (fun t => n (Finset.mem_insert_of_mem t))
    have ne : r.quay ≠ k.quay := by
      intro eq
      rw [Here, eq, h] at hr
      exact n (Finset.mem_insert.mpr (Or.inl hr.symm))
    rw [push_other w ne, hr]

lemma Course.pick (c : w.Course d) (n : ¬ ∀ k, k ∈ d) :
    ∃ k, w.Here k ∧ k ∉ d := by
  by_contra! none
  have adv (r : l.Tack) (m : r ∈ d) : r.fore ∈ d := by
    by_contra nd
    exact nd (none _ (c.transition (by rwa [r.fore_aft]) nd))
  apply n
  rintro ⟨e, i⟩
  let r := w.cursor (l.above e)
  have eq : r.quay = l.above e := w.property _
  have m := none r (by rw [Here, eq])
  have chain (j : ℕ) : ⟨l.perm^[j] r.e, true⟩ ∈ d := by
    induction j with
    | zero =>
      generalize r = s at m ⊢
      rcases s with ⟨_, _|_⟩
      · exact c.pair _ m
      · exact m
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact adv _ (adv _ ih)
  specialize chain (l.bearing r.e e)
  rw [l.bearing_iter eq] at chain
  cases i
  · exact adv _ chain
  · exact chain

/-- Traverse all tacks in a pass. -/
theorem walk (P : l.Helm → Finset l.Tack → Prop)
    (hi : w.High) (base : P w ∅)
    (step : ∀ w d k, w.Course d → w.Here k → k ∉ d → P w d →
      P (w.push k) (insert k d)) :
    ∃ w d, w.High ∧ (∀ k, k ∈ d) ∧ P w d := by
  have run (u : l.Helm) (d) (c : u.Course d) (p : P u d) :
      ∃ w d, w.High ∧ (∀ k, k ∈ d) ∧ P w d := by
    have wf : WellFounded ((· > ·) : Finset l.Tack → _ → _) := wellFounded_gt
    induction d using wf.induction generalizing u with
    | _ d ih =>
      by_cases all : ∀ k, k ∈ d
      · exact ⟨_, _, c.finish all, all, p⟩
      obtain ⟨k, h, n⟩ := c.pick all
      exact ih _ (Finset.ssubset_insert n) _ (c.advance h n) (step _ _ _ c h n p)
  exact run _ _ hi.start base

end Helm
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
