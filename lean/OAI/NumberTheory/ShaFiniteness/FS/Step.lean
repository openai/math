module

public import OAI.NumberTheory.ShaFiniteness.FS.Paid
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/-!
# Local clearance of a charge

Divisibility is needed only on the affected branches. On the others,
the image lands in the reduction of the guard.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

theorem bases_cons_mem (m u) {x} (hx : x ∈ S.basesWith view B s u)
    (hx' : x ∈ (S.slot s).red u (S.guard view s m u)) :
    x ∈ S.basesWith view (m :: B) s u := by
  rw [bases_cons]
  split
  · exact Sub.mem_part_of_mem hx hx'
  · exact hx

theorem branch_guard_le (m u σ) (h : D.here u σ ≠ m.v) :
    (S.slot s).branch σ ⊤ ≤ S.guard view s m u := by
  let Z := ((S.slot s).pr {τ | D.here u τ ≠ m.v}).range
  have k : (S.slot s).Split Z := (S.slot s).split_top.map (D.rat_proj _)
  refine le_trans ?_ (show Z ≤ S.guard view s m u from le_sup_right)
  have e := k σ
  unfold Z at e
  rwa [Stage.Obj.Hom.range,BAction.branch_pr,ite_eq_left (show σ ∈ {τ | D.here u τ ≠ m.v} from h)] at e

namespace Current

variable {Good : S.tape.Cut → Prop}
variable {S view B} (H : S.Current Good view B)
include H

variable (m : Move D.K S.tape.Cut) {u : FinPlace D.K}


/-- To test the additional condition at an active place it suffices
to test affected branch components. -/
theorem mem_cons_of_affected (hu : Unram D.K u.1)
    {x} (hx : x ∈ S.basesWith view B s u)
    (ha : ∀ σ, D.here u σ = m.v →
      (S.slot s).bp u σ x ∈ S.basesWith view (m :: B) s u) :
    x ∈ S.basesWith view (m :: B) s u := by
  rw [← (S.slot s).sum_bp_apply u x]
  refine (S.basesWith view (m :: B) s u).sg.sum_mem (fun σ _ => ?_)
  by_cases he : D.here u σ = m.v
  · exact ha σ he
  · exact S.bases_cons_mem view B s m u
      (H.splitLat_bases s hu σ hx)
      ((S.slot s).red_mono u (S.branch_guard_le view s m u σ he)
        ((S.slot s).bp_carries u σ ⊤ (by simp)))

theorem mem_cons_shift {x} (hx : x ∈ (S.slot s).shift u m.d (S.basesWith view B s u)) :
    x ∈ S.basesWith view (m :: B) s u := by
  rw [S.bases_cons]
  split
  · exact Sub.le_part _ _ _ hx
  · exact H.shift_pos s u m.nonneg hx


theorem sends_cons {T : D.Bop} (ht : T.Rat) (h : S.Honors B u T)
    (hu : Unram D.K u.1) (hi : T.IntegralAt u.2)
    (ha : ∀ σ, D.here u σ = m.v → (T σ).DivAt D.n (D.emb u.2 σ) m.d) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view (m :: B) s u) := by
  intro x hx
  refine H.mem_cons_of_affected s m hu (H.sends_bases_unram s ht h hu hi hx) (fun σ he => ?_)
  rw [← Hom.mul_apply,Board.bp,← (S.slot s).hot_mul (D.rat_proj _) ht]
  refine H.mem_cons_shift s m (H.sends_shift_unram s ((D.rat_proj _).mul ht)
    ((H.honors_proj _ _).mul h (D.rat_proj _) ht) hu ?_ hx)
  intro τ
  by_cases k : τ = σ
  · simpa [k,D.proj_apply] using ha σ he
  · simp [D.proj_apply,k]

theorem sends_cons_scalar (ha : Unram D.K m.v.1)
    {f : D.R} (hf : f.Good D.n) (hs : f.Scalar)
    (hd : f.DivAt D.n m.v.2.rep m.d) (u) :
    ((S.slot s).hot u (D.lift f)).Sends
      (S.basesWith view B s u) (S.basesWith view (m :: B) s u) := by
  have h := H.honors_scalar (D.rat_lift hf.rat) (D.scalar_lift hs) u
  by_cases k : u.1 = m.v.1
  · refine H.sends_cons s m (D.rat_lift hf.rat) h (k.symm ▸ ha)
      ((D.good_lift hf).integralAt _) (fun σ he => ?_)
    rw [← he] at hd
    exact hd.congr (VPlace.mk_rep _)
  · rw [S.bases_cons,ite_eq_right k]
    exact H.sends_bases s (D.rat_lift hf.rat) h ((D.good_lift hf).integralAt _)
      (D.blockConst_lift _ _)

end Current
end Square
end OAI.NumberTheory.ShaFiniteness
