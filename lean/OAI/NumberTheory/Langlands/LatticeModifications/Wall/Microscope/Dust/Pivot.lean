module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Dust.Total

public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Local integral pivoting modulo dust -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} {X Y Z : Slip F.K}

namespace Dust
variable (d : Dust F)

open Matrix
variable (n : ℕ)
  {ι : Type} [DecidableEq ι] [Fintype ι]

private lemma two {x y : (Q X).W} (h : d.pair n x y) :
    ∃ a b, y + b * (x + a * y) ∈ d.dust X n := by
  rcases h with ⟨c,h⟩|⟨c,h⟩
  · exact ⟨1-c,-1,by convert (d.dust X n).neg_mem h using 1; ring⟩
  · exact ⟨0,-c,by simpa [sub_eq_add_neg] using h⟩

private def clears (c : Finset ι) (N : Matrix ι ι (Q X).W) :=
  ∀ i, i ∉ c → ∀ j ∈ c, N i j ∈ d.dust X n

private lemma preserve (c : Finset ι) {N : Matrix ι ι (Q X).W}
    (h : d.clears n c N) {k l} (hl : l ∉ c) (a : (Q X).W) :
    d.clears n c (transvection k l a * N) := by
  intro i hi j hj
  by_cases he : i = k
  · subst i
    rw [transvection_mul_apply_same]
    exact Ideal.add_mem _ (h _ hi _ hj) (Ideal.mul_mem_left _ _ (h _ hl _ hj))
  · rw [transvection_mul_apply_of_ne _ _ _ _ he]
    exact h _ hi _ hj

private lemma spin (M : Matrix ι ι (Q X).W) (c : Finset ι) : X.Locally fun _ f =>
    ∃ B, det B = 1 ∧ d.clears n c (B * (res f).w.mapMatrix M) := by
  induction c using Finset.induction with
  | empty => exact .self ⟨1, det_one, by simp [clears]⟩
  | @insert k c hk ih =>
    have step (r : Finset ι) : X.Locally fun Y f =>
        ∃ B, det B = 1 ∧ d.clears n c (B * (res f).w.mapMatrix M) ∧
        ∀ i ∈ r, i ∉ insert k c → (B * (res f).w.mapMatrix M) i k ∈ d.dust Y n := by
      induction r using Finset.induction with
      | empty => simpa using ih
      | @insert i r hi ih' =>
        refine ih'.bind ?_
        rintro Y f ⟨B,hb,hc,hr⟩
        by_cases hip : i ∈ insert k c
        · exact .self ⟨B,hb,hc,fun j hj hj' => hr j
            ((Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction)) hj'⟩
        simp only [Finset.mem_insert,not_or] at hip
        let N := B * (res f).w.mapMatrix M
        refine (d.total (N k k) (N i k) n).mono fun Z g h => ?_
        obtain ⟨a,b,hab⟩ := d.two n h
        refine ⟨transvection i k b * (transvection k i a * (res g).w.mapMatrix B), ?_,?_⟩
        · rw [det_mul,det_mul,← RingHom.map_det,hb,map_one,
            det_transvection_of_ne _ _ hip.1,
            det_transvection_of_ne _ _ (Ne.symm hip.1),one_mul,one_mul]
        rw [mul_assoc,mul_assoc,res_comp,
          show ((res g).comp (res f)).w.mapMatrix M =
            (res g).w.mapMatrix ((res f).w.mapMatrix M) from rfl,← map_mul]
        have hc' : d.clears n c ((res g).w.mapMatrix N) :=
          fun i hi j hj => d.map_dust g (hc i hi j hj)
        refine ⟨d.preserve n c (d.preserve n c hc' hip.2 _) hk _, ?_⟩
        intro j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [transvection_mul_apply_same,transvection_mul_apply_same,
            transvection_mul_apply_of_ne _ _ _ _ hip.1]
          exact hab
        · have hji : j ≠ i := by rintro rfl; contradiction
          have hjk : j ≠ k := by rintro rfl; simp at hj'
          rw [transvection_mul_apply_of_ne _ _ _ _ hji,
            transvection_mul_apply_of_ne _ _ _ _ hjk]
          exact d.map_dust g (hr j hj hj')
    refine (step Finset.univ).mono ?_
    rintro Y f ⟨B,hb,hc,hr⟩
    refine ⟨B,hb,fun i hi j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr i (Finset.mem_univ i) hi
    · exact hc i (fun h => hi (Finset.mem_insert.mpr (Or.inr h))) j hj

lemma pivot (M : Matrix ι ι (Q X).W) (P : ι → Prop) : X.Locally fun Y f =>
    ∃ B : Matrix ι ι (Q Y).W, det B = 1 ∧ ∀ i, P i → ∀ j, ¬P j →
      (B * (res f).w.mapMatrix M) i j ∈ d.dust Y n := by
  classical
  refine (d.spin n M (Finset.univ.filter fun i => ¬P i)).mono ?_
  rintro _ _ ⟨B,hb,hc⟩
  exact ⟨B,hb,fun i hi j hj => hc i (by simpa) j (by simpa)⟩
