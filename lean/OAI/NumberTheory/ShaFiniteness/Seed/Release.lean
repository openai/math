module

public import OAI.NumberTheory.ShaFiniteness.Seed.Harvest
import OAI.NumberTheory.ShaFiniteness.Section.Discriminant
import OAI.NumberTheory.ShaFiniteness.Twist.Inertia

/-!
# The field of definition and optional division
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

private def neutral (E : Geo) : Twist E where
  coc := fun _ => 0
  coc_mul := by simp
  coc_alg := fun _ => (Algebraic E).zero_mem
  smooth := ⟨⊥,inferInstance,fun _ _ => rfl⟩
  ctr := fun _ => 0
  cov := by simp
  fix := by simp
  atInfinity := ⟨0,by simp⟩

private lemma neutral_act (E : Geo) (g P) : (neutral E).twist g P = E.auto g P :=
  add_zero _

variable {ι : Type*} {E : Geo} {K : Amb} [NumberField K] {p : Nat.Primes}
  {A : Pad p → ι → Pt} {P : Pt} {J k : ℕ} {C H : ℝ}

private lemma neutral_defined (K : Amb) (h : P ∈ Algebraic E) :
    P ∈ Defined E ((neutral E).field K P) :=
  fun g hg => (neutral_act E g P).symm.trans ((neutral E).defined_field K h g hg)

variable [Pads]

private lemma Harvest.field (h : Harvest E K A k J H P)
    (hun : Unram K p) (hc : CheapSpan E C) (hJ : 3 ≤ J) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧ P ∈ Defined E L ∧
      Unram L p ∧ finrank ℚ L ≤ J * finrank ℚ K ∧
      rdLog L ≤ 2 * (2*(C*J + J*H) + (adelicCost K + 1) +
        (log J + log (finrank ℚ K))) := by
  let L := (neutral E).field K P
  have : NumberField L := (neutral E).numberField_field K h.alg
  obtain ⟨Z,hz,hZ⟩ := h.orbit
  have horb : ((neutral E).orbit K P).ncard ≤ J := by
    rw [← hz, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ Z.finite_toSet
    intro x hx
    obtain ⟨g,hg,rfl⟩ := (neutral E).mem_orbit.mp hx
    rw [neutral_act]
    exact hZ g hg
  have hdeg : finrank ℚ L ≤ J * finrank ℚ K := by
    rw [(neutral E).finrank_field K h.alg]
    gcongr
  refine ⟨L,inferInstance,Twist.le_field ..,neutral_defined K h.alg,?_,hdeg,?_⟩
  · apply Pads.unram_le _ hun
    intro e
    exact Pads.localDiff_local (((neutral E).field_le h.alg).mpr
      ⟨le_sup_left, fun g hg => (neutral_act E g P).trans (h.defined e g hg)⟩)
  · have hh := section_discr (neutral E) K P h.alg id Function.injective_id h.alg
      (hc.span K J) (by simpa) (by simpa) (H := C*J)
      (fun _ hf g hg => by rw [neutral_act]; exact (Cheap.cov hf) g hg P)
      (fun f hf w => by
        cases w with
        | inf g => exact Cheap.arch hf g _
        | fin e => simpa [winf,wbase] using Cheap.fin hf e P)
    have hlog : log (finrank ℚ L) ≤ log J + log (finrank ℚ K) := by
      have hL : 0 < (finrank ℚ L : ℝ) := Nat.cast_pos.mpr finrank_pos
      have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← log_mul hj.ne' (Nat.cast_pos.mpr finrank_pos).ne']
      apply log_le_log hL
      exact_mod_cast hdeg
    simp only [id_eq,Nat.cast_one,one_pow,one_mul] at hh
    apply hh.trans
    gcongr
    exact h.ht

lemma division_extension (hun : Unram K p) (hp : P ∈ Defined E K)
    (S : Finset Nat.Primes) (hgood : ∀ q ∉ S, E.Good q) (hclean : p ∉ S)
    (n : ℕ) [NeZero n] (hn : ∀ q ∉ S, ¬ q.val ∣ n) :
    ∃ (L : Amb) (_ : NumberField L) (Q : Pt), n • Q = P ∧ K ≤ L ∧ Q ∈ Defined E L ∧
      Unram L p ∧ finrank ℚ L ≤ n^2 * finrank ℚ K ∧
      rdLog L ≤ rdLog K + ∑ q ∈ S, (log q.val + 2*log n) := by
  classical
  let Q := DivisibleBy.div P n
  have he : n • Q = P := DivisibleBy.div_cancel P (NeZero.ne _)
  have ha : Q ∈ Algebraic E := by
    rw [← nsmul_mem_algebraic n, he]
    exact Defined.algebraic K hp
  let L := (neutral E).field K Q
  have : NumberField L := (neutral E).numberField_field K ha
  have hg (g : AutC) (hf : Fixes g K) : E.auto g Q - Q ∈ grid n := by
    rw [mem_grid,smul_sub,← map_nsmul,he,hp g hf,sub_self]
  have hdeg : finrank ℚ L ≤ n^2 * finrank ℚ K := by
    let Z := Finset.univ.image (fun t : Grid n => t.val + Q)
    have hZ (g : AutC) (hf : Fixes g K) : (neutral E).twist g Q ∈ Z := by
      rw [neutral_act]
      exact Finset.mem_image.mpr ⟨⟨_,hg g hf⟩,Finset.mem_univ _,sub_add_cancel _ _⟩
    refine ((neutral E).finrank_field_le K Z hZ).trans (Nat.mul_le_mul_right _ ?_)
    exact Finset.card_image_le.trans (by simp [Grid.card])
  have hd (q) (hq : q ∉ S) (e : Pad q) : localDiff L e ≤ localDiff K e :=
    Pads.localDiff_le fun g hi hf => ((neutral E).fixes_field_iff ha).mpr
      ⟨hf,(neutral_act E g Q).trans (auto_inertia (hgood q hq) (hn q hq) ha hi (hg g hf))⟩
  have hKL := (neutral E).le_field K Q
  refine ⟨L,inferInstance,Q,he,hKL,neutral_defined K ha,
    Pads.unram_le (hd p hclean) hun, hdeg,
    Pads.rdLog_le S _ (fun q _ e => ?_) hd⟩
  have hl := Pads.localDiff_extension e hKL hdeg
  simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat, add_assoc] using hl

/-- Turn a harvested point into the requested low-height twisted point. -/
lemma Harvest.release {T : Twist E} {U : Pt} {t : ι → Pt} {n : ℕ} [NeZero n]
    (h : Harvest E K (pins (p := p) T U n t) k J H P)
    (hun : Unram K p) (hc : CheapSpan E C) (hJ : 3 ≤ J) (hU : T.Defined K U)
    (S : Finset Nat.Primes) (hgood : ∀ q ∉ S, E.Good q) (hclean : p ∉ S)
    (hn : ∀ q ∉ S, ¬ q.val ∣ n) :
    ∃ (L : Amb) (_ : NumberField L) (X : Pt), K ≤ L ∧ T.Defined L X ∧
      Unram L p ∧ finrank ℚ L ≤ (n^2 * J) * finrank ℚ K ∧
      rdLog L ≤ 2 * (2*(C*J + J*H) + (adelicCost K + 1) +
        (log J + log (finrank ℚ K))) +
        ∑ q ∈ S, (log q.val + 2*log n) ∧
      height E X ≤ 2 * (height E U + H / (n:ℝ)^2) ∧
      ∀ i, Often L ((k:ℝ) / J) (fun e : Pad p =>
        E.rho (.fin e) (n • (X - T.ctr e) - t i) < 1) := by
  obtain ⟨F, _, hKF, hP, huF, hdF, hrF⟩ := h.field hun hc hJ
  obtain ⟨L, _, Q, he, hFL, hQ, hu, hd, hr⟩ :=
    division_extension huF hP S hgood hclean n hn
  have hKL := hKF.trans hFL
  refine ⟨L,inferInstance,U+Q,hKL,(hU.mono hKL).add hQ,hu,?_,?_,?_,?_⟩
  · rw [mul_assoc]; exact hd.trans (Nat.mul_le_mul_left _ hdF)
  · exact hr.trans (by gcongr)
  · have ha := Defined.algebraic L hQ
    apply (height_add_le hU.algebraic ha).trans
    have ht : height E Q ≤ H / (n:ℝ)^2 := by
      rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2), mul_comm, ← height_nsmul n ha, he]
      exact h.ht
    gcongr
  · intro i
    refine (h.often L hKL (Defined.mono hFL hP) i).imp le_rfl (fun e hnear => ?_)
    rw [dst,pins,smul_sub] at hnear
    rw [smul_sub,smul_add,he]
    convert hnear.trans_lt (rad_lt p) using 2
    abel

end Seed
end OAI.NumberTheory.ShaFiniteness
