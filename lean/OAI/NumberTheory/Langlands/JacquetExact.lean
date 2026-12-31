module

public import OAI.NumberTheory.Langlands.JacquetBasic
public import OAI.NumberTheory.Langlands.SmRep.CoinvExact
public import OAI.NumberTheory.Langlands.FiniteRS.Cone
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.MGL.Cartan
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.Contract
import OAI.NumberTheory.Langlands.SmRep.Twist
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.SmRep.DualBasic

/-!
# Unipotent coinvariants and Jacquet

Unipotents are unions of compact subgroups, so Jacquet is exact.
Also matrix coefficients from the kernel vanish in the corresponding
direction at infinity.

Cartan decomposition with independent nonnegative gaps and an
additional scalar power of the uniformizer; compactness modulo center
of cuspidal coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}
open MGL

lemma indCompact_unipotent {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) :
    SmRep.IndCompact (s.unipotent K) := by
  intro _ h
  obtain ⟨S,hS,hc,_⟩ := s.exists_compact_open h.isCompact
  exact ⟨S,hS,hc⟩

lemma indCompact_unip : SmRep.IndCompact (unip n K) :=
  indCompact_unipotent (Blocks.ones n)

variable (a b : ℕ) (h : a+b=n)
variable {π σ τ : SmRep (MGL n K)}

lemma exactOp_jacquet : SmRep.ExactOp (jacquet (K := K) a b h) :=
  (SmRep.exactOp_twist _).comp (SmRep.exactOp_coinv
    (normalizes_blockHom a b h) (indCompact_unipotent _))

lemma _root_.OAI.NumberTheory.Langlands.SmRep.SES.jacquet {f : π.Hom σ} {g : σ.Hom τ} (e : SmRep.SES f g) :
    SmRep.SES (jacquetMap a b h f) (jacquetMap a b h g) :=
  (e.coinv (normalizes_blockHom a b h) (indCompact_unipotent _)).twist _

lemma jacquetMap_injective {f : π.Hom σ} (hf : Function.Injective f) :
    Function.Injective (jacquetMap a b h f) :=
  SmRep.Hom.coinv_injective (normalizes_blockHom a b h) (indCompact_unipotent _) hf

/-- Vanishing with a large diagonal gap, in the Jacquet kernel. -/
lemma eval_diag_zero {x : π} (hx : jacquetProj a b h π x = 0) (l : π.dual) :
    ∃ t : ℕ, ∀ d : Fin n → Kˣ,
      (∀ i j, (Blocks.bin a b h).idx i < (Blocks.bin a b h).idx j →
        ‖(d i : K)‖ ≤ ‖(uniformizer K : K)‖ ^ t * ‖(d j : K)‖) →
      π.eval l (π.ρ (diag d) x) = 0 := by
  obtain ⟨m,_,hm⟩ := exists_congrK_subset
    ((π.dual.isOpen_stabilizer l).mem_nhds (π.dual.stabilizer l).one_mem)
  have hl : l ∈ π.dual.fixed (congrK n K m) := fun _ hg => hm hg
  obtain ⟨S,hS,hw⟩ := (isCoinv_jacquetProj a b h π).finite_witness hx
  obtain ⟨t,ht⟩ := (Blocks.bin a b h).contract_compact m hS.isCompact
  refine ⟨t, fun d hd => hw ((π.eval l).comp (π.ρ (diag d))) (fun u hu y => ?_)⟩
  change π.eval l (π.ρ (diag d) (π.ρ u.val y)) = (1 : ℂ) • π.eval l (π.ρ (diag d) y)
  rw [one_smul]
  have heval := (π.dual_fixed_iff _ _).mp hl _ (ht d hd u hu) (π.ρ (diag d) y)
  rwa [← SmRep.ρ_mul, inv_mul_cancel_right, SmRep.ρ_mul] at heval

end

/-! ## Cartan gaps -/

variable {n : ℕ}
open MGL FiniteRS

/-- Nonnegative gaps, last (central) coordinate zero. -/
def positiveCone (n : ℕ) : Set (Grid n) :=
  {r | 0 ≤ r ∧ ∀ i, cut i = n → r i = 0}

/-- Normalize a Cartan exponent vector by removing a central scalar. -/
lemma exists_vals {v : Grid n} (h : Antitone v) :
    ∃ r ∈ positiveCone n, ∃ z : ℤ, ∀ j, v j = z + vals r j := by
  cases n with
  | zero => exact ⟨0,⟨le_rfl, fun i => i.elim0⟩,0,fun j => j.elim0⟩
  | succ n =>
    let z := v (Fin.last n)
    obtain ⟨r,e⟩ := vals_bijective.surjective (fun i => v i - z)
    have hlast (i : Fin (n+1)) (hi : cut i = n+1) : r i = 0 := by
      rw [← vals_last r i hi, e, show i = Fin.last n from Fin.ext (Nat.succ.inj hi)]
      exact sub_self _
    refine ⟨r, ⟨?_,hlast⟩, z, fun i => by rw [e]; dsimp only; omega⟩
    intro i
    change 0 ≤ r i
    rcases (cut_le i).eq_or_lt with hi|hi
    · exact (hlast i hi).ge
    · rw [← vals_gap r i ⟨cut i,hi⟩ rfl, e, sub_nonneg]
      exact sub_le_sub (h (show i.val ≤ cut i from Nat.le_succ _)) le_rfl

lemma antitone_vals {r : Grid n} (h : 0 ≤ r) : Antitone (vals r) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hj hi hi
  · exact le_rfl
  · exact (hi (hij.trans hj)).elim
  · exact h k
  · exact le_rfl

lemma vals_gap_le {r : Grid n} (h : 0 ≤ r) {i j k : Fin n}
    (hj : j.val < cut i) (hk : cut i ≤ k.val) :
    r i + vals r k ≤ vals r j := by
  let u : Fin n := ⟨cut i, lt_of_le_of_lt hk k.isLt⟩
  have h₁ := antitone_vals h (show j ≤ i from Nat.le_of_lt_succ hj)
  have h₂ := antitone_vals h (show u ≤ k from hk)
  have := vals_gap r i u rfl
  omega

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Cartan decomposition, separating a scalar uniformizer power. -/
lemma cartan_gaps (g : MGL n K) :
    ∃ r ∈ positiveCone n, ∃ (z : ℤ) (k k' : maxK n K),
      g = k.val * (scalar (Fin n) (uniformizer K ^ z) * tor K r) * k'.val := by
  obtain ⟨k,k',v,hv,e⟩ := cartan g
  obtain ⟨r,hr,z,h⟩ := exists_vals hv
  refine ⟨r,hr,z,k,k',?_⟩
  rw [e, ← diag_const, tor, ← map_mul]
  have hd : (fun i => uniformizer K ^ v i) =
      (fun _ => uniformizer K ^ z) * avec K r := by
    funext i
    rw [h, zpow_add]
    rfl
  rw [hd]

variable {π : SmRep (MGL n K)}

lemma eval_tor_zero {i : Fin n} {b : ℕ} (h : cut i + b = n)
    {x : π} (hx : jacquetProj (cut i) b h π x = 0) (l : π.dual) :
    ∃ N : ℤ, ∀ r : Grid n, 0 ≤ r → N ≤ r i → ∀ z : Kˣ,
      π.eval l (π.ρ (scalar (Fin n) z * tor K r) x) = 0 := by
  obtain ⟨t,ht⟩ := eval_diag_zero _ _ h hx l
  refine ⟨t, fun r hr hi z => ?_⟩
  rw [← diag_const, tor, ← map_mul]
  apply ht
  intro j k hjk
  rw [Bool.lt_iff, Blocks.idx_bin_eq_false, Blocks.idx_bin_eq_true] at hjk
  have hu : t + vals r k ≤ vals r j := (add_le_add_left hi _).trans
    (vals_gap_le hr hjk.1 hjk.2)
  have hv := (upow_norm_anti K).antitone hu
  simp only [upow, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    norm_mul, norm_pow] at hv
  simp only [Pi.mul_apply, avec, Units.val_mul, norm_mul]
  rw [mul_left_comm (_ ^ t)]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

/-- Reduction to all Cartan vectors with left-right compact translates. -/
lemma compact_of_finite_gaps
    (h : ∀ (l : π.dual) (x : π),
      Set.Finite {r ∈ positiveCone n | ∃ z : Kˣ,
        π.eval l (π.ρ (scalar (Fin n) z * tor K r) x) ≠ 0}) :
    CompactCoefficients π := by
  intro l x
  let L := (fun g => π.dual.ρ g l) '' (maxK n K : Set (MGL n K))
  let X := (fun g => π.ρ g x) '' (maxK n K : Set (MGL n K))
  have hc := isCompact_maxK n K
  let S := ⋃ l' ∈ L, ⋃ x' ∈ X, {r ∈ positiveCone n | ∃ z : Kˣ,
    π.eval l' (π.ρ (scalar (Fin n) z * tor K r) x') ≠ 0}
  have hf : S.Finite := (π.dual.finite_image_ρ l hc).biUnion fun l' _ =>
    (π.finite_image_ρ x hc).biUnion fun x' _ => h l' x'
  refine ⟨_,(hc.mul (hf.image (tor K)).isCompact).mul hc,fun g hg => ?_⟩
  obtain ⟨r,hr,z,k,k',rfl⟩ := cartan_gaps g
  have hrS : r ∈ S := by
    have hL : π.dual.ρ k.val⁻¹ l ∈ L := ⟨_, (maxK n K).inv_mem k.property, rfl⟩
    have hX : π.ρ k'.val x ∈ X := ⟨_, k'.property, rfl⟩
    refine Set.mem_biUnion hL (Set.mem_biUnion hX ⟨hr, uniformizer K ^ z, ?_⟩)
    rwa [SmRep.eval_ρ, inv_inv, ← SmRep.ρ_mul, ← SmRep.ρ_mul]
  refine ⟨uniformizer K ^ z, k.val * tor K r * k'.val,
    Set.mul_mem_mul (Set.mul_mem_mul k.property (Set.mem_image_of_mem _ hrS)) k'.property, ?_⟩
  rw [← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute _ k.val]
  simp only [mul_assoc]

lemma Cuspidal.compact (hc : Cuspidal π) : CompactCoefficients π := by
  apply compact_of_finite_gaps
  intro l x
  let S := {r ∈ positiveCone n | ∃ z : Kˣ,
    π.eval l (π.ρ (scalar (Fin n) z * tor K r) x) ≠ 0}
  have (i : Fin n) : ∃ N : ℤ, ∀ r ∈ S, r i ≤ N := by
    rcases (cut_le i).eq_or_lt with hi|hi
    · exact ⟨0,fun _ hr => (hr.1.2 i hi).le⟩
    · have e := Nat.add_sub_of_le (cut_le i)
      have := hc.jacquet _ _ e (cut_pos i) (Nat.sub_pos_of_lt hi)
      obtain ⟨N,hN⟩ := eval_tor_zero e (x := x) (Subsingleton.elim ..) l
      refine ⟨N,?_⟩
      rintro r ⟨hr,z,hz⟩
      exact le_of_not_ge fun h => hz (hN r hr.1 h z)
  choose N hN using this
  exact (finite_deg_le (0 : Grid n) (deg N)).subset fun r hr =>
    ⟨hr.1.1, deg_mono fun i => hN i r hr⟩

end OAI.NumberTheory.Langlands.BZ
