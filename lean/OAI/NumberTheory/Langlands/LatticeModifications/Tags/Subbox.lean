module

public import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Native subboxes and independent coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Profile

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {P : Profile n E} {D : Tags P A R} {I : ℝ → Ideal R} {p : ℝ}
  {d e : P.BoxIdx → ℝ}

namespace String

/-- Testing output vertices suffices if known in some positive box.
(The latter clause accommodates zero legs.) -/
lemma box_of_post (h : D.DepthOK I p) (he : Native p e) {x y : D.String}
    {s : ℝ} (hs : 0 < s) (hc : Coset.Close (I s) (x.lat 0) (y.lat 0))
    (hp : ∀ i, Coset.Close (I (e (P.outIdx i))) (x.post i) (y.post i)) :
    Box I e x y := by
  have last : Coset.Close (I (e (.inl (Fin.last _)))) (x.lat (Fin.last _)) (y.lat (Fin.last _)) := by
    rcases Fin.eq_zero_or_eq_succ (Fin.last P.word.length) with hz | ⟨i,hi⟩
    · rw [hz]
      have loop (k : ℕ) : Coset.Close (I (p^k * s)) (x.lat 0) (y.lat 0) := by
        induction k with
        | zero => simpa
        | succ k ih =>
          rw [pow_succ',mul_assoc,x.start,y.start,hz]
          exact ih.shiftMap _ _ _ _ (h.fw (mul_pos (pow_pos (lt_trans zero_lt_one h.one_lt) _) hs))
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (e (.inl 0) / s) h.one_lt
      exact (loop k).mono (h.anti ((div_le_iff₀ hs).mp hk.le))
    · rw [hi]
      exact hp (.inl i)
  refine ⟨?_,fun i => hp (.inr i)⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [x.start,y.start]
    apply Coset.Close.mono _ (h.anti he.cut)
    exact last.shiftMap _ _ _ _ (h.fw (he.pos _))
  | succ i => exact hp (.inl i)

end String

namespace Framed

variable (h : D.DepthOK I p) (hd : Native p d) (x : D.Framed)
  {z w : P.SliceIdx → A}

local notation "ι" => algebraMap A R
local notation "J" => fun t => Ideal.comap ι (I t)

include h hd

lemma post_perturb (hz : InBox J d z) (i : P.Panel) :
    (x.perturb I z).post i =
      (P.step i).stroke (D.z i)
        ((x.perturb I z).prev i * Gauge.map ι (x.data.before i))
        (fun j => z ⟨i,j⟩) := by
  rw [post_eq, perturb_data h hd x hz, VertexData.before_shift,map_mul,← mul_assoc]
  rfl

/-- Comparison at one output, allowed up to the *preceding* depth. -/
lemma close_post_iff (hz : InBox J d z) (hw : InBox J d w)
    (i : P.Panel) {t : ℝ}
    (ht : ∀ j, i = .inl j → t ≤ d (.inl j.castSucc)) :
    Coset.Close (I t) ((x.perturb I z).string.post i)
        ((x.perturb I w).string.post i) ↔
      ∀ j, z ⟨i,j⟩ - w ⟨i,j⟩ ∈ (J) t ⊔ Ideal.span {D.tag i} := by
  rw [string_post, string_post, post_perturb h hd x hz, post_perturb h hd x hw]
  apply Step.close_stroke_iff _ (D.z_val i).symm
  refine Gauge.Congr.mul ?_ rfl
  cases i with
  | inr => rfl
  | inl j =>
    refine Gauge.Congr.mono ?_ (h.anti (ht j rfl))
    exact ((perturb_box h hd x hz).latFrame h hd _).symm.trans
      ((perturb_box h hd x hw).latFrame h hd _)

lemma smaller_iff (hz : InBox J d z) (hw : InBox J d w) (he : Native p e)
    (step : ∀ j : P.Leg, e (.inl j.succ) ≤ d (.inl j.castSucc)) :
    String.Box I e (x.perturb I z).string (x.perturb I w).string ↔
      ∀ c : P.SliceIdx,
        z c - w c ∈ (J) (e (P.outIdx c.1)) ⊔ Ideal.span {D.tag c.1} := by
  have test (i) := close_post_iff h hd x hz hw i (t := e (P.outIdx i))
    (by rintro j rfl; exact step j)
  constructor
  · rintro box ⟨i,j⟩
    exact (test i).mp (box.post i) j
  · intro rhs
    have b := ((perturb_box h hd x hz).string h hd).symm.trans
      ((perturb_box h hd x hw).string h hd)
    exact String.box_of_post h he (hd.pos _) (b.lat 0)
      fun i => (test i).mpr fun j => rhs ⟨i,j⟩

omit h hd in
/-- Recentering with arbitrary independent-coordinate ideals between the old
depth and an admissible smaller box. Precisely the expected tuple of
congruences mod tag can be imposed simultaneously on actual lifts.
-/
lemma recenter_iff (h : D.BoxOK I p) (hd : Native p d) (x : D.Framed)
    (hz : InBox J d z) (hw : InBox J d w) (he : Native p e)
    (step : ∀ j : P.Leg, e (.inl j.succ) ≤ d (.inl j.castSucc))
    (K : P.SliceIdx → Ideal A)
    (upper : ∀ c, K c ≤ (J) (d (P.outIdx c.1)))
    (lower : ∀ c, (J) (e (P.outIdx c.1)) ≤ K c) :
    (∃ v, InBox J d v ∧ (x.perturb I v).string = (x.perturb I z).string ∧
      ∀ c, v c - w c ∈ K c) ↔
      ∀ c, z c - w c ∈ K c ⊔ Ideal.span {D.tag c.1} := by
  constructor
  · rintro ⟨v,hv,eq,hvw⟩ c
    have b := (smaller_iff h.toDepthOK hd x hz hv he step).mp (by
      rw [eq]) c
    rw [← sub_add_sub_cancel (z c) (v c) (w c)]
    exact add_mem ((sup_le_sup_right (lower c) _) b) (Submodule.mem_sup_left (hvw c))
  · intro rhs
    choose a ha r hr eq using fun c => Submodule.mem_sup.mp (rhs c)
    have had : InBox J d a := fun c => upper c (ha c)
    have hb := hw.add had
    have box := (smaller_iff h.toDepthOK hd x hz hb he step).mpr fun c => by
      have : z c - (w+a) c = r c := by
        rw [Pi.add_apply, ← sub_sub, ← eq]
        exact add_sub_cancel_left ..
      rw [this]
      exact Submodule.mem_sup_right (hr c)
    obtain ⟨m,hm,hm'⟩ := exists_perturb h he _ _ box.symm
    have hkd (c) : m c ∈ K c := lower c (hm c)
    have hmd : InBox J d m := fun c => upper c (hkd c)
    rw [perturb_perturb h.toDepthOK hd _ hb hmd] at hm'
    exact ⟨_,hb.add hmd,hm',fun c => by
      rw [Pi.add_apply,Pi.add_apply,add_assoc,add_sub_cancel_left]
      exact add_mem (ha c) (hkd c)⟩

end Framed
end OAI.NumberTheory.Langlands.LatticeModifications.Tags
