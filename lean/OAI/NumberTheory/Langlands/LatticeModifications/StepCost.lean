module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ticks
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# Degree jumps
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Digit Fr Matrix

attribute [local instance] degreeAPI

variable {p : Nat.Primes}
local notation "A" => AinfC p
local notation "R" => FrameC p

namespace Step

variable {n : ℕ} {E : Type} {s : Step n E}

open Classical in
lemma deg_diag_down (hd : s.down) (hr : s.rank = 1)
    (t : StringTag p) (e) :
    deg (s.diag t.z e) = if e = s.factor then 1 else 0 := by
  let j : Fin n := ⟨0,s.rank_pos.trans_le s.rank_le⟩
  have high i : s.High e i ↔ e = s.factor ∧ i = j := by
    simp [High,hd,hr,j,Fin.ext_iff]
  rw [diag,ite_eq_left hd]
  change Fr.ord (s.shrink t.z.val e).det = _
  rw [shrink, Matrix.det_diagonal, Finset.prod_eq_single j]
  · simp only [high, and_true]
    split
    · exact FieldSetup.Coil.ord_tag t
    · exact Fr.ord_one
  · intro i _ hi; rw [ite_eq_right]; simp [high,hi]
  · simp

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma deg_diag (hr : s.rank = 1)
    (t : StringTag p) (e) :
    deg (s.diag t.z e) = if e = s.factor then -s.charge else 0 := by
  unfold charge
  cases hd : s.down
  · have h := deg_diag_down (s := s.rev) (by simp [hd]) hr t e
    rw [diag_rev, Pi.inv_apply, deg_inv] at h
    simp [hr] at h ⊢
    split at h <;> simp_all
    omega
  · rw [deg_diag_down hd hr]; simp [hr]

public lemma Modifies.cost [Finite E] (hr : s.rank = 1)
    (t : StringTag p) {L M : Coset n E A R}
    (h : s.Modifies t.z L M) :
    M.redDegree = L.redDegree - s.charge := by
  obtain ⟨g,rfl,rfl⟩ := h
  classical
  let := Fintype.ofFinite E
  simp [Coset.redDegree_mk_Fr, finsum_eq_sum_of_fintype, deg_mul, deg_diag hr,
    Finset.sum_add_distrib,sub_eq_add_neg]

end Step

namespace FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p}

public lemma Quake.cost_leg {q : l.Quake} {s} (x : q.String s) (i) :
    (x.lat i.succ).redDegree = (x.lat i.castSucc).redDegree -
      (q.shape.step ((q.arr s).legEquiv i)).charge := by
  change _ = _ - ((q.arr s).step _).charge
  rw [← Arrangement.word_get]
  exact Step.Modifies.cost (by rw [Arrangement.word_get, Arrangement.rank_one])
    (q.tag (.inl ((q.arr s).legEquiv i))) (x.leg i)

variable {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}

public lemma Plate.Realized.cost_leg (hx : X.Realized) (i) :
    vertexDeg (X.vertex i.succ) = vertexDeg (X.vertex i.castSucc) -
      (a.step ((a.arr s).legEquiv i)).charge := by
  obtain ⟨z,x,h⟩ := hx
  rw [vertexDeg_eq,vertexDeg_eq,h.vertex,h.vertex]
  exact Quake.cost_leg x i

public lemma Plate.Realized.cost_aux (hx : X.Realized) (i) : deg (X.aux i) = 1 := by
  obtain ⟨z,x,h⟩ := hx
  have hh := Step.Modifies.cost rfl (z (.inr i)) (x.auxMod i)
  rw [← h.aux] at hh
  change (Coset.mk A (fun _ : Unit => X.aux i)).redDegree =
    (Coset.mk A (1 : Gauge (S.aux.dim i + 1) Unit R)).redDegree - (-1) at hh
  simpa [Coset.redDegree_mk_Fr, finsum_eq_sum_of_fintype,deg_one] using hh

end FieldSetup.Scope
end OAI.NumberTheory.Langlands.LatticeModifications
