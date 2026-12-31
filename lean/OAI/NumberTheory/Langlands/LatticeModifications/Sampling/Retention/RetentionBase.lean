module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Retention: generic small values -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
open Bulb Wall AG Space _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {F : FieldOver G} {ι : Type} {d : ℕ}
    {D : Raw G ι (Fin d)} {P : Relay D} {α : Type} {U : UFrame α}


section
variable {k A B J : Type} [Field k] [CommRing A] [CommRing B] [IsDomain A]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)

/-- A nonzero function vanishing under specialization is independent of
functions which specialize independently. -/
lemma independent_more (x : Option J → A) (h₀ : x none ≠ 0)
    (h : f (x none) = 0) (hi : AlgebraicIndependent k (fun j => f (x (some j)))) :
    AlgebraicIndependent k x := by
  let y := fun j => x (some j)
  rw [show x = fun o => o.elim (x none) y by ext o; cases o <;> rfl]
  refine AlgebraicIndependent.option_iff.mpr ⟨.of_comp f hi,fun bad => ?_⟩
  obtain ⟨⟨a,ha⟩,hne,t,rfl⟩ := bad.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h₀)
  rw [← MvPolynomial.aeval_range] at ha
  obtain ⟨p,hp⟩ := ha
  have : p = 0 := algebraicIndependent_iff.mp hi p (by
    dsimp [y] at hp
    rw [← MvPolynomial.comp_aeval_apply,hp,map_mul,h,zero_mul])
  rw [this,map_zero] at hp
  exact hne (Subtype.ext hp.symm)

end

lemma small_of_depth {V : Type} [NormedAddCommGroup V] {x : V} (h : 0 < -Real.log ‖x‖) :
    x ≠ 0 ∧ ‖x‖ < 1 := by
  have : x ≠ 0 := by rintro rfl; simp at h
  exact ⟨this,(Real.log_neg_iff (norm_pos_iff.mpr this)).mp (neg_pos.mp h)⟩

open MvPolynomial

abbrev Val (F : FieldOver G) (ι : Type) (d : ℕ) :=
  Base G ι (Fin d) →ₐ[G.k] unitBall F.K

structure Width (F : FieldOver G) (ι : Type) (d : ℕ) where
  s : unitBall F.K
  ne : s ≠ 0
  small : ‖s‖ < 1
  n : Bulb.J ι (Fin d) ↪ ℕ

namespace Width

variable {L : Width F ι d}

def Fit (L : Width F ι d) (r : ℝ) (v : Val F ι d) : Prop :=
  0 < r ∧ v (X none) = L.s ∧
    (fun j => -Real.log ‖v (X (some j))‖) ∈ band L.n r

lemma Fit.deep {r v} (h : L.Fit r v) (j) : v (X j) ≠ 0 ∧ ‖v (X j)‖ < 1 := by
  cases j with
  | none => rw [h.2.1]; exact ⟨L.ne,L.small⟩
  | some j => exact small_of_depth ((pow_pos h.1 _).trans (h.2.2 j trivial).1)

abbrev stack (U : UFrame α) (v : α → Val F ι d) : Base G ι (Fin d) →ₐ[G.k] F.V U :=
  (fling U (fun i => CommAlgCat.ofHom (v i))).hom

variable (T : TwoStage F U) {r : α → ℝ} {v : α → Val F ι d}

lemma coarse [Finite ι] (hr : Tendsto r U.f (𝓝[>] 0))
    (hv : ∀ᶠ i in U.f, L.Fit (r i) (v i)) :
    T.reduce (stack U v (X none)) = 0 ∧
      AlgebraicIndependent G.k
        (fun j => T.frac (T.reduce (stack U v (X (some j))))) := by
  constructor
  · refine (T.reduce_zero _).mpr (show
      ∃ c < (1 : ℝ), ∀ᶠ i in U.f, ‖v i (X none)‖ ≤ c
      from ⟨‖L.s‖, L.small, hv.mono fun i h => by rw [h.2.1]⟩)
  · let := Fintype.ofFinite ι
    simp_rw [T.reduce_eq]
    refine band_independent T hr (hv.mono fun i h => h.2.2) _
      (fun i j => (v i (X (some j)) : F.K)) (fun j => T.coarsen_eq _) ?_
    filter_upwards [hv] with i h j
    rw [neg_neg,Real.exp_log (norm_pos_iff.mpr (h.deep _).1)]; rfl

lemma fine (hv : ∀ᶠ i in U.f, L.Fit (r i) (v i)) (j) :
    T.residue (T.reduce (stack U v (X j))) = 0 := by
  rw [T.residue_reduce]
  exact (F.vRes_zero _ _).mpr (hv.mono fun i h => (h.deep j).2)

lemma gen [Finite ι] (hr : Tendsto r U.f (𝓝[>] 0))
    (hv : ∀ᶠ i in U.f, L.Fit (r i) (v i)) :
    Function.Injective (stack U v) := by
  obtain ⟨T⟩ := TwoStage.nonempty F U
  have hc := coarse T hr hv
  rw [show stack U v = aeval (fun j => stack U v (X j)) by ext; simp]
  refine independent_more T.reduce _ ?_ hc.1 (.of_comp T.frac hc.2)
  intro h
  have : ∀ᶠ i in U.f, v i (X none) = 0 := U.cls_eq.mp h
  obtain ⟨i,h₁,h₂⟩ := (this.and hv).exists
  exact (h₂.deep _).1 h₁

lemma avoid (L : Width F ι d) [Finite ι] {p : Base G ι (Fin d)} (ne : p ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v, L.Fit r v → v p ≠ 0 := by
  by_contra! h
  obtain ⟨r,hr,bad⟩ := exists_seq_forall_of_frequently h
  choose v hv hp using bad
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have lim : Tendsto r U.f (𝓝[>] 0) := hr.mono_left (Ultrafilter.of_le _)
  apply ne
  apply gen lim (.of_forall hv)
  rw [map_zero]
  exact U.cls_eq.mpr (.of_forall hp)

end Width
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Retention
