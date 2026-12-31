module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Vertex propagation on a string
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Fr

variable {p : Nat.Primes}
local notation "A" => AinfC p
local notation "R" => FrameC p

section

variable {n : ℕ} {E : Type} {x y : Gauge n E (FrameC p)}

lemma Coset.mk_eq_mate (h : mk A x = mk A y) (d : ℝ) (e : E) :
    Mate d (x e) (y e) :=
  Close.mate (by rw [h]) _

variable {s : Step n E} {z : (FrameC p)ˣ} {d : ℝ}

private lemma shrink_est (hz : IsInt d z.val) (s : Step n E) (e : E) :
    IntM d (z.val • (s.diag z e).val) := by
  classical
  change IntM d (z.val • Gauge.matrix (s.diag z) e)
  rw [s.matrix_diag]
  intro i j
  rw [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · exact hz.mul hz
  · simp
  · rwa [mul_one]
  · simp

lemma Step.Modifies.duo
    (h : s.Modifies z (Coset.mk A x) (Coset.mk A y))
    (hz : IsInt d z.val) (e : E) : Duo d z (x e) (y e) := by
  obtain ⟨u,hx,hy⟩ := h
  refine Duo.both ?_ (Coset.mk_eq_mate hx ..) (Coset.mk_eq_mate hy ..)
  have hh : Duo d z 1 (s.diag z e) := by
    rw [Duo, scale_subAt, scale_subAt, inv_one, one_mul, mul_one]

    exact ⟨by simpa [Step.diag_rev] using shrink_est hz s.rev e, shrink_est hz s e⟩
  simpa only [Pi.mul_apply, mul_one] using hh.left (u e)

end

namespace FieldSetup.Scope.Plate

open Coil

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {X : l.Plate a s}

lemma Realized.shellac (hx : X.Realized) (i) : Shellac (X.z i) 1 := by
  obtain ⟨_,_,h⟩ := hx
  rw [h.z]
  exact .tag _

lemma Realized.start (hx : X.Realized) (d : ℝ) (e) :
    Mate d (X.vertex 0 e) (twist p 1 (X.vertex (Fin.last _) (l.perm.symm e))) := by
  obtain ⟨_,x,h⟩ := hx
  have g := x.start
  rw [← h.vertex, ← h.vertex, Tags.twist_mk] at g
  unfold twist
  rw [turn_one]
  exact Coset.mk_eq_mate g d e

lemma Realized.leg (hx : X.Realized) (i) :
    ((a.profile s).step (.inl i)).Modifies
      (X.z ((a.arr s).panelEquiv (.inl i))) (X.lat i.castSucc) (X.lat i.succ) := by
  obtain ⟨_,x,h⟩ := hx
  rw [lat,lat,h.vertex,h.vertex,h.z]
  exact x.leg i

lemma Realized.aux (hx : X.Realized) (i) :
    ((a.profile s).step (.inr i)).Modifies
      (X.z ((a.arr s).panelEquiv (.inr i))) (Coset.mk A 1) (X.ap i) := by
  obtain ⟨_,x,h⟩ := hx
  erw [ap,h.aux,h.z]
  exact x.auxMod i

lemma Realized.leg_duo (hx : X.Realized) (i : (a.profile s).Leg) (d : ℝ) (e) :
    Duo d (X.z ((a.arr s).panelEquiv (.inl i)))
      (X.vertex i.castSucc e) (X.vertex i.succ e) :=
  (hx.leg _).duo ((hx.shellac _).whole _) _

lemma Realized.aux_duo (hx : X.Realized) (i) (d : ℝ) :
    Duo d (X.z ((a.arr s).panelEquiv (.inr i))) 1 (X.aux i) :=
  (hx.aux _).duo ((hx.shellac _).whole _) ()

lemma Realized.vertex_duo (hx : X.Realized) (i : (a.profile s).Vertex)
    (u : Finset S.clock.Panel)
    (hu : ∀ j : (a.profile s).Leg, j.val < i.val →
      (a.arr s).panelEquiv (.inl j) ∈ u) (d : ℝ) (e) :
    Duo d (∏ j ∈ u, X.z j) (X.vertex 0 e) (X.vertex i e) := by
  classical
  induction i using Fin.induction generalizing u with
  | zero => exact duo_self ((Shellac.prod hx.shellac u).whole _) _
  | succ i ih =>
    rw [← Finset.prod_erase_mul _ _ (hu i (Nat.lt_succ_self _))]
    refine (ih _ ?_).trans (hx.leg_duo i d e)
    intro j hj
    exact Finset.mem_erase.mpr ⟨(a.arr s).panelEquiv.injective.ne
      (by simpa using show j ≠ i from (show j < i from hj).ne), hu _ (Nat.lt_succ_of_lt hj)⟩

end FieldSetup.Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications
