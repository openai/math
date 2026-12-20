module

public import OAI.NumberTheory.ShaFiniteness.Tape.Basic

/-!
# Index losses for histories

These identities follow directly from the definition of degree and the
tower index, without assumptions on the tape data or on cuts.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Function Filter

variable {D : Script} {S : Square D} (t : Tape S)

lemma step_eq_move (v X d L) :
    t.step v X d L = (t.red v X).move d L := rfl

lemma lat_cons (m : Move D.K t.Cut) (B) (v) [Decidable (m.v = v)] :
    t.lat (m :: B) v =
      if m.v = v then (t.red v m.X).move m.d (t.lat B v) else t.lat B v := by
  by_cases h : m.v = v <;> simp [lat, h, step_eq_move]

@[simp]
lemma lat_cons_self (m : Move D.K t.Cut) (B) :
    t.lat (m :: B) m.v = (t.red m.v m.X).move m.d (t.lat B m.v) := by
  classical
  rw [lat_cons, ite_eq_left rfl]

lemma lat_cons_of_ne {m : Move D.K t.Cut} {v} (h : m.v ≠ v) (B) :
    t.lat (m :: B) v = t.lat B v := by
  classical
  rw [lat_cons, ite_eq_right h]

lemma lat_append (B) {A : t.Hist} {v} (h : A.At (· ≠ v)) :
    t.lat (A ++ B) v = t.lat B v := by
  induction A with
  | nil => rfl
  | cons m A ih => rw [List.cons_append, lat_cons_of_ne _ h.head, ih h.tail]

lemma lat_eq_zero {A : t.Hist} {v} (h : A.At (· ≠ v)) :
    t.lat A v = 0 := by
  rw [← List.append_nil A, lat_append _ _ h]
  rfl

lemma lat_cons_le (m : Move D.K t.Cut) (B v) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [lat_cons]
  split
  · exact Tower.Sub.move_le _ m.nonneg _
  · exact le_rfl

lemma lat_append_le (A B v) : t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (t.lat_cons_le m _ _).trans ih

lemma lat_nonpos (B v) : t.lat B v ≤ 0 := by
  rw [← List.append_nil B]
  exact t.lat_append_le B [] v

lemma lat_eventually (B) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  induction B with
  | nil => exact .of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v] with v hv hne
    rw [lat_cons_of_ne _ hne.symm, hv]

lemma loss_support_finite (B X) : HasFiniteSupport (fun v => t.loss B v X) :=
  (eventually_cofinite (p := fun v => t.loss B v X = 0)).mp (by
    filter_upwards [t.lat_eventually B] with v hv
    rw [loss, hv, Tower.Sub.idx_self])

lemma wloss_support_finite (B X) :
    HasFiniteSupport (fun v => v.2.weight * t.loss B v X) :=
  (eventually_cofinite (p := fun v : AllVPlace D.K => v.2.weight * t.loss B v X = 0)).mp (by
    filter_upwards [t.lat_eventually B] with v hv
    rw [loss, hv, Tower.Sub.idx_self, mul_zero])

lemma loss_nonneg (B v X) : 0 ≤ t.loss B v X :=
  Tower.Sub.idx_nonneg _ (t.lat_nonpos ..)

lemma idx_support_finite (A B X) :
    HasFiniteSupport (fun v => v.2.weight * (t.red v X).idx (t.lat A v) (t.lat B v)) := by
  apply (eventually_cofinite (p := fun v : AllVPlace D.K =>
    v.2.weight * (t.red v X).idx (t.lat A v) (t.lat B v) = 0)).mp
  filter_upwards [t.lat_eventually A, t.lat_eventually B] with v h k
  rw [h, k, Tower.Sub.idx_self, mul_zero]

lemma deg_sub (A B X) :
    t.deg A X - t.deg B X =
      ∑ᶠ v, v.2.weight * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [deg, deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (t.wloss_support_finite ..) (t.wloss_support_finite ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, loss, loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v),
    add_sub_cancel_left]

lemma deg_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v) (X) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, deg_sub]
  exact finsum_nonneg fun v => mul_nonneg v.2.weight_pos.le (Tower.Sub.idx_nonneg _ (h v))

lemma deg_cons (m : Move D.K t.Cut) (B X) :
    t.deg (m :: B) X = t.deg B X -
      m.v.2.weight * (t.red m.v X).idx (t.lat B m.v)
        ((t.red m.v m.X).move m.d (t.lat B m.v)) := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, deg_sub, finsum_eq_single _ m.v,
    lat_cons_self]
  intro v hv
  rw [lat_cons_of_ne _ hv.symm, Tower.Sub.idx_self, mul_zero]

@[simp]
lemma deg_cons_self (m B) : t.deg (m :: B) m.X = t.deg B m.X := by
  rw [deg_cons, Tower.Sub.idx_move le_rfl m.nonneg, sub_self, zero_mul, mul_zero, sub_zero]

lemma deg_cons_le (m B X) : t.deg (m :: B) X ≤ t.deg B X :=
  t.deg_mono (t.lat_cons_le _ _) X

lemma deg_append_le (A B X) : t.deg (A ++ B) X ≤ t.deg B X :=
  t.deg_mono (t.lat_append_le _ _) X

end OAI.NumberTheory.ShaFiniteness.Tape
