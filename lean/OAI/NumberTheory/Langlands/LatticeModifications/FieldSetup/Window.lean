module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ring

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open _root_.OAI.NumberTheory.Langlands.Witt MGL Tori Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

lemma pin_neg (l : S.Scope p) (R) : l.pin (-R) = (l.pin R)⁻¹ := by
  have f := l.pin_add 0 0
  rw [add_zero] at f
  apply eq_inv_of_mul_eq_one_left
  rw [←pin_add,neg_add_cancel]
  exact (mul_eq_right.mp f.symm)

lemma Commute_diag (a b : Fin S.n → Idele F) : Commute (diag a) (diag b) :=
  (Commute.all _ _).map _

lemma Commute_pin {B h} (hw : S.Writable B h) (hp : p ∉ B) (l : S.Scope p) (R) :
    Commute (l.pin R) h := by
  apply ext_eval
  intro v
  rw [map_mul,map_mul,pin,eval_insertPrime]
  cases v with
  | infinite => simp [factorsPrime]
  | finite v =>
    by_cases hv : v.p = p
    · obtain ⟨a,e⟩ := hw v (hv.symm ▸ hp)
      rw [factorsPrime,dite_eq_left hv,←e,part]
      exact (Commute.all _ _).map _
    · simp [factorsPrime,hv]

attribute [local instance] diagLaw

theorem ringLaw (S : FieldSetup F) (P : ∀ (p) (l : S.Scope p), l.Pins) : S.RingLaw := by
  intro p l J I r M i s t z B h ho rd hc hw hp hn A
  let R := r.retune M i
  have hnR : shift l.perm (-R) = -R := by
    rw [map_neg,r.invariant M i rd ho hn]
  obtain ⟨j,hj,hg⟩ := P p l (-R) hnR
  refine ⟨j,rfl,hc,A,?_⟩
  let a := Tori.translate M.η (r.assigned M i)
  have lbl :
      l.view (r.label M i h) (1,j,1) = toAuto ((M.ink h).shifted (r.stop i s).x) := by
    rw [Rigging.label,view_pinned,hj,←pin,pin_neg,Rigging.multiplier,map_mul,←pin_eq]
    have e : Commute (l.pin R) (diag a * h) := by
      refine Commute.mul_right ?_ (Commute_pin hw hp l R)
      rw [pin_eq]; exact (Commute.all _ _).map _
    rw [mul_assoc (l.pin _),e.eq,mul_inv_cancel_right]
    rfl
  have hx := ((r.nest.cue z).isPose hn A (r.label M i h)).mark hn.degree hnR hg
  rw (occs := .pos [1]) [lbl, r.c_eq M i rd,
      show r.nest.D + -R = r.D M i by unfold R Rigging.retune; rw [←sub_eq_add_neg,sub_sub_cancel]] at hx
  exact hx
