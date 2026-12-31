module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterOffice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Fee width dichotomy on generated maps

Assume widths of shot fees are nonnegative, and motion payments are of
nonnegative width with their actual payments approaching them from above.
Then any Go between packets is zero in the raw sense (even before imposing
any vanishing), or the width change is nonnegative and approached from
above by the yearly changes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Filter

variable {I D ι : Type} {M : Machine I} {n : ℕ}

/-- Empty convoy, or successful selector. -/
theorem Convoy.cases_selects (U : UFrame I) (c : Convoy M D n) :
    (∀ᶠ i in U.f, IsEmpty (c.base.box i).idx) ∨ ∃ m, c.Selects U m := by
  classical
  let m : Motion M n := fun i =>
    if h : Nonempty (c.base.box i).idx then c.hop i h.some else
      ⟨0,0,fun _ {_ _} _ => 0⟩
  by_cases h : ∀ᶠ i in U.f, Nonempty (c.base.box i).idx
  · right; refine ⟨m,?_⟩
    filter_upwards [h] with i hi
    exact ⟨hi.some,by simp only [m,dite_eq_left hi]⟩
  · left
    have : ∀ᶠ i in U.f, ¬Nonempty (c.base.box i).idx := Ultrafilter.eventually_not.mpr h
    simpa using this

structure UpFee (s : Station I) (x : Entry I D) : Prop where
  nonneg : 0 ≤ x.width
  approach : Approaches s.U s.F x.year x.width

structure Ascending (s : Station I) (r : Orders M D) : Prop where
  motion {n fee} {m : Motion M n} : r.motion fee m → UpFee s fee
  fired {b p f} : Parcel M s (fun _ => Set.univ) p → r.fired b p f → 0 ≤ p.tag.width

variable [AddCommGroup D] {s : Station I}

theorem Office.Approves.ascending {o : Office M D} {scopeY} {h : Heading D ι} {r}
    (a : o.Approves s scopeY h r) : Ascending s r where
  motion g := by
    obtain ⟨_,t,_⟩ := a.motion _ _ g
    exact ⟨t.nonneg,t.approaches⟩
  fired p g := (a.fired _ _ _ p g).nonneg

theorem UpFee.zero : UpFee s (0 : Entry I D) :=
  ⟨le_rfl,.const (fun _ _ => rfl)⟩

theorem UpFee.add {x y : Entry I D} (h : UpFee s x) (k : UpFee s y) :
    UpFee s (x+y) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.approach.add k.approach⟩

theorem UpFee.nsmul {x : Entry I D} (h : UpFee s x) (n : ℕ) : UpFee s (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ _ ih => rw [succ_nsmul]; exact ih.add h

theorem UpFee.le {x y : Entry I D} (h : UpFee s (y-x)) :
    x.width ≤ y.width ∧ (∀ᶠ i in s.U.f, x.year i ≤ y.year i) :=
  ⟨sub_nonneg.mp h.nonneg, h.approach.le.mono fun _ e =>
    sub_nonneg.mp (h.nonneg.trans e)⟩

private theorem level_le {u v : Vtx n} (h : u ≤ v) : level u ≤ level v :=
  Finset.sum_le_sum fun i _ => by
    by_cases a : u i
    · have b := h i; simp [a] at b
      cases e : v i
      · rw [e] at b; exact False.elim ((by decide : ¬ true ≤ false) b)
      · simp [a]
    · simp [a]

namespace Edict

variable {e : Edict M D ι} {b : Bool} {p q : Sheet M.N D} {f : MX M p.box q.box}

private theorem invite_fee (h : Ascending e.st e.toOrders) (oq : e.loom.OK q)
    (g : e.loom.Inv b p q f) :
    f.Same e.st.U 0 ∨ UpFee e.st (q.tag - p.tag) := by
  cases g with
  | static t => rw [t,sub_self]; exact .inr .zero
  | convoy c a le =>
    obtain empty|⟨m,sel⟩ := c.cases_selects e.st.U
    · left
      filter_upwards [empty] with i hi j
      funext k
      exact False.elim (hi.false k)
    · right
      have z := h.motion (a.motion _ sel)
      obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le (level_le le)
      dsimp only [Convoy.board]
      rw [eq,add_nsmul,← add_assoc,add_sub_cancel_left]
      exact z.nsmul _
  | extra g =>
    right
    cases g with
    | shot k =>
      have p' : Parcel M e.st (fun _ => Set.univ) q :=
        { oq.toParcel with usage := {oq.usage with roles := .of_forall (fun _ _ _ => trivial)} }
      change UpFee _ (_ - 0)
      rw [sub_zero]
      exact ⟨h.fired p' k,oq.approaches⟩
    | relief =>
      change UpFee _ (_ - 0)
      rw [sub_zero]
      exact ⟨le_rfl,.const (fun _ _ => rfl)⟩

/-- Dichotomy, needing only a valid endpoint. -/
theorem dichotomy (h : Ascending e.st e.toOrders) (oq : e.program.ok q)
    (g : e.program.Go b p q f) :
    f.Same e.st.U 0 ∨ UpFee e.st (q.tag - p.tag) := by
  induction g with
  | invited a => exact invite_fee h oq a.1
  | soft _ ih => exact ih oq
  | id => rw [sub_self]; exact .inr .zero
  | zero a => exact .inl a
  | add _ _ ix iy =>
    obtain a|a := ix oq; swap; exact .inr a
    obtain b|b := iy oq; swap; exact .inr b
    left; simpa using a.add b
  | smul c _ ih =>
    refine (ih oq).imp_left fun a => ?_
    filter_upwards [a] with i hi j
    rw [MX.smul_val,hi,MX.zero_val,smul_zero]
  | @seq _ _ _ _ _ x y v _ _ ix iy =>
    obtain a|a := ix v
    · left; simpa using a.seq (.refl y)
    obtain b|b := iy oq
    · left; simpa using (MX.Same.refl x).seq b
    right
    simpa only [sub_add_sub_cancel] using b.add a
  | @wl _ _ _ _ _ _ v _ _ ih =>
    obtain a|a := ih v
    · left; exact (by simpa using a.wl _)
    right
    change UpFee _ (_ + _ - (_ + _))
    rwa [add_sub_add_left_eq_sub]

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
