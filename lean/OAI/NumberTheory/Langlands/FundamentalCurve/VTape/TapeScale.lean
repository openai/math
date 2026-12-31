module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeMatrix

/-!
# Scaling a volume

At each vertex individually we can rotate the profiles by a right translation
(at incident edges) and adjust the width and volume accordingly. Simultaneous
rotation using a central time multiplies all profiles by a constant.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}

open Finset
open scoped NNReal

lemma SymEdges.smul (hp : SymEdges S P) (c : ℝ≥0) : SymEdges S (c • P) where
  rev i hi j hj := by simp [LProfile.rev_smul, hp.rev _ hi _ hj]
  diag i hi := by simp [hp.diag i hi]

private lemma central_turn (F : LProfile G) {c : ℝ≥0} {z : TimeGroup G}
    (hz : scale z = c) (hc : ∀ x, z * x = x * z) :
    (F.rev.right z).rev.right z = c • F := by
  ext x
  change scale (x * z⁻¹)⁻¹ * (scale ((x * z⁻¹)⁻¹ * z⁻¹)⁻¹ * F ((x * z⁻¹)⁻¹ * z⁻¹)⁻¹) =
    c * F x
  rw [mul_inv_rev (x * z⁻¹)⁻¹,inv_inv,inv_inv,← mul_assoc z x,hc x,mul_inv_cancel_right,
    mul_inv_rev,inv_inv,scale_mul,scale_inv,mul_assoc,inv_mul_cancel_left₀ (scale_ne_zero x),
    hz]

namespace Valid
variable [Arith.Compatible R] {t : VTape R G} (h : t.Valid)
include h


lemma vol_turn {i : ι} (hi : i ∈ S)
    (hp : SymEdges S P) (hq : SymEdges S Q)
    (z : TimeGroup G)
    (he : ∀ j ∈ S, j ≠ i → ∀ l ∈ S, l ≠ i → Q j l = P j l)
    (ht : ∀ j ∈ S, j ≠ i → Q i j = (P i j).right z)
    (hw : ∀ j ∈ S, j ≠ i → w j = k j)
    (hs : w i = scale z * k i) :
    t.vol S w Q = scale z * t.vol S k P := by
  classical
  rw [← insert_erase hi]
  refine h.vol_rotate (notMem_erase i S) (by rwa [insert_erase hi])
    (by rwa [insert_erase hi]) ?_ z ?_ ?_ hs
  · intro j hj l hl
    exact he _ (mem_erase.mp hj).2 (mem_erase.mp hj).1 _ (mem_erase.mp hl).2 (mem_erase.mp hl).1
  · intro j hj
    exact ht _ (mem_erase.mp hj).2 (mem_erase.mp hj).1
  · intro j hj
    exact hw _ (mem_erase.mp hj).2 (mem_erase.mp hj).1

lemma vol_smul (hp : SymEdges S P) (c : ℝ≥0) (hc : 0 < c) :
    t.vol S ((c : ℝ) • k) (c • P) = (c : ℝ) ^ S.card * t.vol S k P := by
  classical
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log c),1)
  have hz : scale z = c := Real.exp_log hc
  have hcomm (x) : z * x = x * z := by
    apply Prod.ext (mul_comm _ _); simp [z]
  let F (T : Finset ι) i j :=
    if i ∈ T then if j ∈ T then c • P i j else (P i j).right z
    else if j ∈ T then ((P i j).rev.right z).rev else P i j
  have sym T : SymEdges S (F T) := by
    constructor
    · intro i hi j hj
      by_cases hi' : i ∈ T <;> by_cases hj' : j ∈ T <;>
        simp [F,hi',hj',hp.rev i hi j hj,hp.rev j hj i hi,LProfile.rev_smul]
    · intro i hi
      by_cases hi' : i ∈ T <;> simp [F,hi',hp.diag i hi]
  let w (T : Finset ι) i := if i ∈ T then scale z * k i else k i
  have iter (T : Finset ι) (ht : T ⊆ S) :
      t.vol S (w T) (F T) = (c : ℝ) ^ T.card * t.vol S k P := by
    induction T using Finset.induction with
    | empty => simp [w,F]
    | insert i T hi ih =>
      rw [card_insert_of_notMem hi, pow_succ',mul_assoc,← ih ((subset_insert ..).trans ht),← hz]
      refine h.vol_turn (ht (mem_insert_self ..)) (sym T) (sym _) z ?_ ?_ ?_ ?_

      · intro j _ hji l _ hli; simp [F,hji,hli]
      · intro j _ hji
        by_cases hj : j ∈ T
        · simp [F,hji,hi,hj,central_turn _ hz hcomm]
        · simp [F,hji,hi,hj]
      · intro j _ hji; simp [w,hji]
      · simp [w,hi]
  refine Eq.trans ?_ (iter S le_rfl)
  exact vol_congr (fun _ hi => by simp [w,hi,hz]) (fun _ hi _ hj => by simp [F,hi,hj])

end Valid

variable [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]
open MatrixVolume
open Arith hiding width
open scoped Analysis.Langlands.Frobenius BlockNorm

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

variable [ChargeTensorAPI] [Fintype ι] {D : Sq p.dim ι}

lemma homogeneous (hD : Herm p.alg D) {s : ℝ} (hs : 0 < s) :
    h.V.v (s • D) = s ^ Fintype.card ι * h.V.v D := by
  let c : ℝ≥0 := ⟨s,hs.le⟩
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  have cs : (c : ℝ) = s := rfl
  have hp' : Presents p W univ (c • P) (s • D) :=
    ⟨hp.toSymEdges.smul c,fun _ hi _ hj => h.smul _ (hp.wave _ hi _ hj),
      fun i hi j hj hn => by simp [LProfile.coord_smul,hp.coord _ hi _ hj hn,cs]⟩
  have hw : width a (s • D) = s • width a D := by
    ext i; simp [width]; ring
  rw [h.V_eq hp,h.V_eq hp',hw]
  simpa [cs] using h.vol_smul (k := width a D) hp.toSymEdges c hs

lemma V_probe_right (hD : Herm p.alg D) (x : ι → Mat p.dim)
    (hx : ∀ i, x i ∈ p.alg) (r : ℝ) (z : TimeGroup G) :
    h.V.v (augment a D (fun i => x i * p.S z) (scale z * r)) =
      scale z * h.V.v (augment a D x r) := by
  obtain ⟨P,hp⟩ := h.present (S := univ) hD
  choose A hw hc using fun i => h.onto (hx i)
  let B i := (A i).right z
  have hb : ∀ i, (B i).coord p = x i * p.S z := by simp [B,hc]

  rw [h.V_probe hp hw hc, h.V_probe hp (A := B) (fun i => h.right (hw i) z) hb]
  have hp := hp.toSymEdges
  refine h.vol_turn (mem_univ (.inr ())) (hp.probe A) (hp.probe B) z ?_ ?_ ?_ rfl
  · rintro (i|⟨⟩) _ hi (j|⟨⟩) _ hj
    · rfl
    · exact (hj rfl).elim
    all_goals exact (hi rfl).elim
  all_goals
    rintro (i|⟨⟩) _ hi
    · rfl
    · exact (hi rfl).elim

lemma scale_law (c : ℝ) (hc : 0 < c) :
    ∃ U : Mat p.dim, U ∈ p.alg ∧ U * star U = 1 ∧
      ∀ {κ : Type} [Fintype κ] {D : Sq p.dim κ}, Herm p.alg D →
      ∀ x : κ → Mat p.dim, (∀ i, x i ∈ p.alg) → ∀ r : ℝ,
        h.V.v (augment a D (fun i => Real.sqrt c • (x i * U)) (c*r)) =
          c * h.V.v (augment a D x r) := by
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log c),1)
  have hz : scale z = c := Real.exp_log hc
  refine ⟨p.ρ z,p.ρ_mem_alg z, ?_, ?_⟩
  · rw [← p.ρ_inv, ← map_mul,mul_inv_cancel,map_one]
  · intro _ _ _ hD x hx r
    simpa only [p.S_apply,hz,mul_smul_comm] using h.V_probe_right hD x hx r z

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
