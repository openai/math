module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splice
public import OAI.NumberTheory.Langlands.EN.HeatGrade
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
From a broad moving shear to a masked one, via grading an intersection.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roll

open MT EN

variable {G : Geo finiteKit} {A B : AL}

lemma le_iff {x y : Em G A} : x ≤ y ↔ Sees x y.state id := Iff.rfl

section
variable [EmCore G] (f : B →+ A)

lemma rk_splice (x : Em G A) (y : Em G B) :
    rk (splice x y f) = rk x + rk y :=
  (lon_push ..).trans (Em.rk_pair x y)

lemma splice_inf {x z : Em G A} {y w : Em G B}
    (hx : x ≤ z) (hy : y ≤ w) :
    splice z y f ⊓ splice x w f = splice x y f := by
  have e : splice z y f ⊔ splice x w f = splice z w f := by
    apply le_antisymm (sup_le (splice_mono _ le_rfl hy) (splice_mono _ hx le_rfl))
    have h := sees_sup_iff.mp (Sees.self (splice z y f ⊔ splice x w f))
    rw [le_iff, sees_splice]
    exact ⟨((sees_splice ..).mp h.1).1, ((sees_splice ..).mp h.2).2⟩
  refine (eq_of_le_of_rk_ge (le_inf (splice_mono _ hx le_rfl) (splice_mono _ le_rfl hy)) ?_).symm
  have hr := rk_sup_add_rk_inf (splice z y f) (splice x w f)
  rw [e, rk_splice, rk_splice, rk_splice] at hr
  rw [rk_splice]
  linarith only [hr]

lemma splice_max {t} {x : Em G A} (hx : x ≤ Em.c G A t) :
    splice x (Em.c G B t) f = x.pair (Em.c G B t) := by
  refine eq_of_le_of_rk_ge ?_ (by rw [rk_splice,Em.rk_pair])
  rw [le_iff, sees_splice]
  obtain ⟨w,v⟩ := sees_pair_iff.mp (Sees.self (x.pair (Em.c G B t)))
  exact ⟨w.sub ((v.comp f (show Sees (Em.c G A t) .. from
    emit_anchor _ _ _ (le_refl t))).mono hx),v⟩

end

lemma gate (f : B →+ A)
    (e : (A.prod B).lab.Gate (A.prod B).lab)
    (he : ∀ a b, e (a,b) = (a + f b,b)) (z : Em G A) :
    push e.symm (z.state ⊗ₑ 0) = (splice z 0 (-f)).state := by
  have h : e = (wireGate _ _ (addGate A B (-f))).symm := by
    apply Lab.Gate.ext; rintro ⟨a,b⟩
    rw [he]
    change _ = (a - -f b,b)
    rw [sub_neg_eq_add]
  rw [h]; rfl

variable [HeatGrade] [EmCoreTheorem] [Control G] [Split G]
  {Ω : Type} {H : Submodule ℝ (Ω → ℝ)}

public lemma mask (j : JAction G H)
    {x z : Ω → Em G A}
    (hx : j.EmGood x) (hr : (fun i => rk (x i)) ∈ H)
    {t : ℝ} (ht : 0 ≤ t)
    (lo : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ z i) (hi : ∀ i, z i ≤ Em.c G A t)
    (f : Ω → B →+ A)
    (e : Ω → (A.prod B).lab.Gate (A.prod B).lab)
    (eqn : ∀ i a b, e i (a,b) = (a + f i b,b))
    (hz : j.good (fun i => push (e i).symm ((z i).state ⊗ₑ 0))) :
    j.good (fun i => push (e i).symm ((x i).state ⊗ₑ 0)) := by
  let u i := splice (z i) 0 (-f i)
  let v i := splice (x i) (Em.c G B t) (-f i)
  have hu : j.EmGood u := j.congr hz (fun i => gate _ _ (eqn i) _)
  have hv : j.EmGood v := j.em_congr
    ((j.pair_iff ..).mpr ⟨hx, j.em_const _⟩) (fun i =>
      (splice_max _ ((le i).trans (hi i))).symm)
  have h0 : 0 ≤ Em.c G B t := Em.c_zero G B ▸ Em.c_le_c _ _ ht
  have inf (i) : u i ⊓ v i = splice (x i) 0 (-f i) := splice_inf _ (le i) h0
  have hr' : (fun i => rk (u i ⊓ v i)) ∈ H := by
    simpa only [inf,rk_splice,Em.rk_zero,add_zero] using hr
  refine j.congr ((j.inf_sup hu hv ht ?_ ?_ hr').1) (fun i => ?_)
  · intro i
    rw [← Em.c_zero, ← splice_c (-f i), ← splice_c (-f i), Em.c_zero, Em.c_zero]
    exact ⟨splice_mono _ ((lo i).trans (le i)) le_rfl, splice_mono _ (hi i) h0⟩
  · intro i
    rw [← Em.c_zero, ← splice_c (-f i), ← splice_c (-f i), Em.c_zero, Em.c_zero]
    exact ⟨splice_mono _ (lo i) h0, splice_mono _ ((le i).trans (hi i)) le_rfl⟩
  · change (u i ⊓ v i).state = _; rw [inf, gate _ _ (eqn i)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roll
