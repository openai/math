module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Couplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Users

/-! # Returning all the way to the tray -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open Drift

abbrev shore := (g s).shape (g s).base
abbrev Patch := Tray l (shore s)
abbrev roots := Finset (shore s).Coast

def landed (T : Patch s) {i} (x : Actor s i) (w : l.Window) (δ : ℝ) :=
  w.1 = 1 ∧ ∃ j, (x.window w).label ∈ (T.foot j).trace ∧
    Tags.String.Synch δ ((x.window w).string false) (radio (T.root j))

namespace Record
variable {s} {t : Deck s} (R : Record t)

def Called (A : roots s) := ∀ j, (R.r.coast j).Calls A

lemma called (u : (shore s).Coast) : ∃ A : Finset (shore s).Coast,
     u ∈ A ∧ (A : Set (shore s).Coast).Pairwise Shape.Coast.Apart ∧ R.Called A := by
  classical
  obtain ⟨A,hu,apart,h⟩ := Shape.Coast.exists_reps u (Finset.univ.image R.r.coast)
  exact ⟨A,hu,apart,fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

def users (A : roots s) (T : Patch s) : R.r.Labels :=
  fun j => T.users A (R.r.coast j)

lemma well_read [HaveLocale] (A T) : R.r.WellRead (R.users A T) :=
  fun _ => ⟨T.users_large _ _, T.users_fixed _ _⟩

variable {R} {A : roots s} {T : Patch s}

lemma Ready.waste [HaveLocale] (hr : R.Ready) (ha : R.Called A)
    {δ} (loss : ∀ u ∈ A, T.loss u ≤ δ) :
    R.r.waste t.album (R.users A T) ≤ R.r.damage * (R.r.length * δ) := by
  apply mul_le_mul_of_nonneg_left _ hr.works.damage.le
  calc
    _ ≤ ∑ _ : Fin R.r.length, δ := Finset.sum_le_sum fun j _ =>
      (T.users_loss ..).le.trans (loss _ (ha j).call_mem)
    _ = _ := by simp

variable {Y : t.D.Rig} {e : R.X.Arrow Y} {i} {x : Actor s i} {y : Y.Fingers} {a : Seat s}

lemma Couplet.hit (h : R.Couplet e x y a) (hr : R.Ready) {U c} {d : Y.Notes}
    (echo : R.r.Echo t.album U c d)
    {δ} (pos : 0 ≤ δ) (high : R.r.slope * (R.r.length * δ) < t.D.A.depth * y.eval d) :
    ∃ j, (R.r.basin U c j).Hit (Rise.strings (g s).base (guests s a))
      (Rise.label (guests s a)) δ := by
  obtain ⟨f,hf,rfl⟩ := echo
  obtain ⟨_,pn⟩ := hr.music

  by_contra! bad
  rw [map_smul, smul_eq_mul, map_sum, mul_left_comm t.D.A.depth,
     mul_lt_mul_iff_right₀ hr.works.slope,
    Finset.mul_sum] at high
  apply high.not_ge
  calc
    _ ≤ ∑ _ : Fin R.r.length, δ := Finset.sum_le_sum fun j _ => by
      rw [← h.signal, pn.read (hf j) (t.D.stamp.active _ _ _ _ hr.fit),
        (pn.valid (hf j)).stoneHeight_diagram]
      exact not_lt.mp fun lt => bad j ((pn.valid (hf j)).hit pos lt)
    _ = _ := by simp

lemma Couplet.landed [HaveLocale] (h : R.Couplet e x y a) (hr : R.Ready)
    {c} {d : Y.Notes} (echo : R.r.Echo t.album (R.users A T) c d)
    {δ} (pos : 0 ≤ δ) (small : δ ≤ 1)
    (high : R.r.slope * (R.r.length * δ) < t.D.A.depth * y.eval d) :
    ∃ w, Staff.landed s T x w δ := by
  obtain ⟨j,hh⟩ := h.hit hr echo pos high
  obtain ⟨k,_,w,hw,lab,near⟩ := T.thaw_users A _ (Set.Subset.refl _) hh
  refine ⟨w,hw,k,?_,?_⟩
  · change l.view x.label w ∈ _
    rw [h.same]
    exact lab
  · refine ((h.sync_window w).mono small).trans ?_
    exact near.mono (fun i => le_of_eq (mul_one δ).symm)

end Record
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
