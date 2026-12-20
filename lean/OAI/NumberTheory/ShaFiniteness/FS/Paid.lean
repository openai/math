module

public import OAI.NumberTheory.ShaFiniteness.FS.Charged

/-!
# Cumulative charge

The index change paid on every cut; the increase at a single step
is computed by local indices at the places involved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} (A : W.Bundle)

def drop (L : A.Bases) (X : A.obj.Cut) :=
  ∑ᶠ u, wt u * (A.red u X).idx (A.base u) (L u)

theorem deg_drop (L : A.Bases) (h : ∀ᶠ u in cofinite, L u = A.base u) (X) :
    A.deg X = (A.modify L h).deg X + ↑(A.drop L X) :=
  ((A.modify L h).deg_modify A.base (h.mono (fun _ h => h.symm)) X)

theorem price_drop (L : A.Bases) (h : ∀ᶠ u in cofinite, L u = A.base u)
    {X} (hx : A.Good X) :
    A.price X = (A.modify L h).price X + A.drop L X := by
  have h' : (A.modify L h).Good X := A.good_modify.mpr hx
  apply price_eq
  rw [deg_drop A L h,h'.price,WithBot.coe_add]

@[simp] theorem drop_base (X) : A.drop A.base X = 0 := by simp [drop]


theorem drop_finite (L : A.Bases) (h : ∀ᶠ u in cofinite, L u = A.base u) (X) :
    Function.HasFiniteSupport (fun u => wt u * (A.red u X).idx (A.base u) (L u)) :=
  show ∀ᶠ u in cofinite, _ = 0 from h.mono fun u hu => by rw [hu,Sub.idx_self,mul_zero]

theorem drop_add (L K : A.Bases)
    (h : ∀ᶠ u in cofinite, L u = A.base u)
    (k : ∀ᶠ u in cofinite, K u = A.base u) (X) :
    A.drop L X + (A.modify L h).drop K X = A.drop K X := by
  rw [drop,drop,drop, ← finsum_add_distrib (A.drop_finite L h X)
    ((A.modify L h).drop_finite K ((k.and h).mono (fun _ h => h.1.trans h.2.symm)) X)]
  refine finsum_congr (fun u => ?_)
  rw [← mul_add]; exact congrArg _ ((A.red u X).idx_add ..)

theorem drop_sum (L : A.Bases) (s : Finset V) (h : ∀ u ∉ s, L u = A.base u) (X) :
    A.drop L X = ∑ u ∈ s, wt u * (A.red u X).idx (A.base u) (L u) := by
  refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
  by_contra hn
  exact hu (by simp [h u hn])


theorem drop_nonneg {L} (h : L ≤ A.base) (X) : 0 ≤ A.drop L X :=
  finsum_nonneg fun u => mul_nonneg (W.pos u).le (Sub.idx_nonneg _ (h u))

theorem drop_mono (L : A.Bases) (h : ∀ᶠ u in cofinite, L u = A.base u) (hk : L ≤ A.base) :
    Monotone (A.drop L) := by
  let s := (mem_cofinite.mp h).toFinset
  have hs : ∀ u ∉ s, L u = A.base u := by simp [s]
  intro X Y hxy
  rw [A.drop_sum L s hs,A.drop_sum L s hs]
  exact Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (Sub.idx_mono (A.red_mono u hxy) (hk u)) (W.pos u).le

end WC.Bundle

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

def paid := ((S.slot s).can 0).drop (S.basesWith view B s)

theorem deg_paid (w X) :
    ((S.slot s).can w).deg X =
      (S.chargedWith view B s w).deg X + ↑(S.paid view B s X) :=
  ((S.slot s).can w).deg_drop _ (S.bases_fin view B s) X

theorem price_paid (w) {X} (hx : (S.slot s).Good X) :
    ((S.slot s).can w).price X =
      (S.chargedWith view B s w).price X + S.paid view B s X :=
  ((S.slot s).can w).price_drop _ (S.bases_fin view B s) (hx.can w)

@[simp] theorem paid_nil (X) : S.paid view [] s X = 0 :=
  ((S.slot s).can 0).drop_base X


variable (m : Move D.K S.tape.Cut)

theorem bases_cons (u) :
    S.basesWith view (m :: B) s u =
      if u.1 = m.v.1 then
        ((S.slot s).red u (S.guard view s m u)).part (S.basesWith view B s u)
          ((S.slot s).shift u m.d (S.basesWith view B s u))
      else S.basesWith view B s u := rfl

def bite :=
  (S.chargedWith view B s 0).drop (S.basesWith view (m :: B) s)

theorem paid_cons (X) :
    S.paid view (m :: B) s X = S.paid view B s X + S.bite view B s m X :=
  (((S.slot s).can 0).drop_add _ _ (S.bases_fin view B s) (S.bases_fin view (m :: B) s) X).symm

theorem bite_eq (X) :
    S.bite view B s m X =
      ∑ u ∈ D.fiber m.v.1, D.wt u * ((S.slot s).red u X).idx
        (S.basesWith view B s u) (S.basesWith view (m :: B) s u) :=
  (S.chargedWith view B s 0).drop_sum (S.basesWith view (m :: B) s)
    (D.fiber m.v.1) (fun u hu => by
      rw [S.bases_cons, ite_eq_right ((D.mem_fiber _ _).not.mp hu)]; rfl) X

theorem price_bite (w) {X} (hx : (S.slot s).Good X) :
    (S.chargedWith view B s w).price X =
      (S.chargedWith view (m :: B) s w).price X + S.bite view B s m X := by
  have h := (S.price_paid view B s w hx).symm.trans (S.price_paid view (m :: B) s w hx)
  rw [paid_cons] at h
  linarith only [h]


namespace Current

variable {Good : S.tape.Cut → Prop}
variable {S view B} (H : S.Current Good view B)
include H

theorem bases_cons_le : S.basesWith view (m :: B) s ≤ S.basesWith view B s := by
  intro u
  rw [S.bases_cons]
  split
  · exact Sub.part_le _ (H.shift_pos s u m.nonneg)
  · exact le_rfl

theorem bases_le : S.basesWith view B s ≤ (S.slot s).base := by
  induction B with
  | nil => exact le_rfl
  | cons m B ih => exact (H.tail.bases_cons_le s m).trans (ih H.tail)

theorem paid_nonneg (X) : 0 ≤ S.paid view B s X :=
  ((S.slot s).can 0).drop_nonneg (H.bases_le s) X

theorem paid_mono : Monotone (S.paid view B s) :=
  ((S.slot s).can 0).drop_mono _ (S.bases_fin view B s) (H.bases_le s)

theorem bite_nonneg (X) : 0 ≤ S.bite view B s m X :=
  (S.chargedWith view B s 0).drop_nonneg (H.bases_cons_le s m) X

theorem bite_mono : Monotone (S.bite view B s m) :=
  (S.chargedWith view B s 0).drop_mono _
    (((S.bases_fin view (m :: B) s).and (S.bases_fin view B s)).mono
      (fun _ h => h.1.trans h.2.symm)) (H.bases_cons_le s m)

theorem enfs_le : S.enfsWith view B s ≤ (S.slot s).enf := by
  intro u
  by_cases hu : Unram D.K u.1
  · rw [S.enfs_eq view B s u hu, (S.slot s).enf_eq hu]
    exact H.bases_le s u
  · rw [H.enfs_ram s hu]


theorem restore (w) :
    (S.chargedWith view B s w).Integral ((S.slot s).can w) (S.slot s).obj.id :=
  ((S.slot s).can w).integral_shrink _ (S.bases_fin view B s) (H.bases_le s)

theorem restore_apart (w) :
    (S.apartWith view B s w).Integral ((S.slot s).sep w) (S.slot s).obj.id :=
  ((S.slot s).sep w).integral_shrink _ (S.enfs_enf view B s) (H.enfs_le s)

theorem drop_eq_paid (w) (L K : (S.slot s).Bases)
    (h : ∀ᶠ u in cofinite, L u = (S.slot s).base u)
    (ha : ∀ u : FinPlace D.K, Unram D.K u.1 →
      L u = (S.slot s).base u ∧ K u = S.basesWith view B s u)
    (hr : ∀ u : FinPlace D.K, ¬ Unram D.K u.1 → K u = L u) (X) :
    (((S.slot s).can w).modify L h).drop K X = S.paid view B s X := by
  refine finsum_congr (fun u => congrArg (D.wt u * ·) ?_)
  change ((S.slot s).red u X).idx (L u) (K u) =
    ((S.slot s).red u X).idx ((S.slot s).base u) (S.basesWith view B s u)
  by_cases hu : Unram D.K u.1
  · rw [(ha u hu).1,(ha u hu).2]
  · rw [hr u hu,H.bases_ram s hu,Sub.idx_self,Sub.idx_self]


theorem drop_apart (w X) :
    ((S.slot s).sep w).drop (S.enfsWith view B s) X = S.paid view B s X :=
  H.drop_eq_paid s w _ _ (S.slot s).enf_fin
    (fun u hu => ⟨(S.slot s).enf_eq hu,S.enfs_eq view B s u hu⟩)
    (fun _ hu => H.enfs_ram s hu) X

theorem deg_apart (w X) :
    ((S.slot s).sep w).deg X =
      (S.apartWith view B s w).deg X + ↑(S.paid view B s X) := by
  rw [← H.drop_apart s w]
  exact ((S.slot s).sep w).deg_drop _ (S.enfs_enf view B s) X

theorem price_apart (w) {X} (hx : (S.slot s).Good X) :
    ((S.slot s).sep w).price X =
      (S.apartWith view B s w).price X + S.paid view B s X := by
  rw [← H.drop_apart s w]
  exact ((S.slot s).sep w).price_drop _ (S.enfs_enf view B s) (hx.sep w)

end Current
end Square
end OAI.NumberTheory.ShaFiniteness
