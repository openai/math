module
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Langlands.Satake.Delta
public import OAI.NumberTheory.Langlands.SphericalRepresentations
public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.Topology.Langlands.TotallyDisconnected

/-!
# No cusp forms of higher rank on the spherical spectrum

For a right spherical eigenfunction nonzero at identity, the first
minuscule relation forces support on upper triangular matrices with
arbitrarily large last-to-first diagonal ratio. This contradicts
compactness modulo center, applied to a matrix coefficient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Satake
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n r : ℕ}
  {π : SmRep (MGL n K)}

lemma hecke_fixed {v : π} (hv : v ∈ π.fixed (maxK n K)) (r : ℕ) :
    ∑ W : Cell n K r, π.ρ W.rep v ∈ π.fixed (maxK n K) := by
  intro k hk
  have h : RightK (fun g => π.ρ g v) := by
    intro g k hk; dsimp; rw [map_mul, Module.End.mul_apply, hv k hk]
  simpa [hecke,Module.End.mul_apply] using h.hecke_left r hk


private lemma hecke_vector (ha : π.Admissible) (hs : π.Spherical) (r : ℕ) :
    ∃ (v : π), v ∈ π.fixed (maxK n K) ∧ v ≠ 0 ∧
      ∃ c : ℂ, ∑ W : Cell n K r, π.ρ W.rep v = c • v := by
  let S := π.fixed (maxK n K)
  let f : Module.End ℂ S :=
    (∑ W : Cell n K r, π.ρ W.rep).restrict (by
      intro v hv; simpa using hecke_fixed hv r)
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  have : FiniteDimensional ℂ S := ha _ (isOpen_maxK n K)
  obtain ⟨c,h⟩ := f.exists_eigenvalue
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  exact ⟨v,v.2,fun e => hv.2 (Subtype.ext e), c, by
    simpa [f] using congrArg Subtype.val hv.apply_eq_smul⟩

private def dropBy (i j : Fin n) : borel n K →* ℝ where
  toFun g := ‖(diagProj g j : K) * (diagProj g i)⁻¹.val‖
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,Pi.mul_apply,Pi.mul_apply,Units.val_mul,mul_inv,Units.val_mul,
      mul_mul_mul_comm, norm_mul]


omit [LocalFld K] [IsUltrametricDist K] in
private lemma drop_pos (i j : Fin n) (g : borel n K) : 0 < dropBy i j g :=
  norm_pos_iff.mpr (mul_ne_zero (diagProj g j).ne_zero (diagProj g i)⁻¹.ne_zero)

omit [LocalFld K] [IsUltrametricDist K] in
private lemma drop_bdd {π : SmRep (MGL n K)} (hc : CompactCoefficients π)
    (i j : Fin n) (l : π.dual) (v : π) :
    BddAbove (dropBy i j '' {g : borel n K | π.eval l (π.ρ g v) ≠ 0}) := by
  obtain ⟨C,hc,h⟩ := hc l v
  let d (g : MGL n K) := ‖g.val j j * g⁻¹.val i i‖
  have hd : Continuous d := by unfold d; fun_prop
  refine (hc.image hd).bddAbove.mono ?_
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,x,hx,e⟩ := h g hg
  have : dropBy i j g = d g := by
    change ‖_ * (diagProj g i)⁻¹.val‖ = _
    unfold d
    rw [val_diagProj, ← Pi.inv_apply, ← map_inv, val_diagProj]
    rfl
  refine ⟨x,hx,?_⟩
  rw [this,e]
  unfold d
  rw [mul_inv_rev, ← map_inv]
  congr 1
  simp [-map_inv]
  field_simp

private def down (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (J : Finset (Fin n)) : borel n K :=
  ⟨step K J, diag_mem_borel _⟩


private lemma drop_heights (i j : Fin n) (h : i ≠ j) :
    dropBy i j (down K {j}) < 1 ∧
      ∀ J : Finset (Fin n), j ∉ J → 1 ≤ dropBy i j (down K J) := by
  constructor
  · simpa [dropBy,down,step,h] using norm_uniformizer_lt_one K
  · intro J hj
    by_cases hi : i ∈ J
    · simpa [dropBy,down,step,hi,hj] using one_le_inv₀
        (norm_pos_iff.mpr (uniformizer K).ne_zero) |>.mpr (norm_uniformizer_lt_one K).le
    · simp [dropBy,down,step,hi,hj]

private lemma expanded (i j : Fin n) (h : i ≠ j) (f : MGL n K → ℂ) (h1 : f 1 ≠ 0)
    (hb : BddAbove (dropBy i j '' {g : borel n K | f g ≠ 0})) :
    ∃ b : borel n K, f b = 0 ∧ f (b * (down K {j})).val ≠ 0 ∧
      ∀ p : Ech n K 1, p.1.val ≠ {j} → f (b.val * triangular p) = 0 := by

  let d := dropBy (K:=K) i j
  let S := d '' {g : borel n K | f g ≠ 0}
  have hp : 1 ∈ S := ⟨1,h1,map_one _⟩
  let a := down K {j}
  obtain ⟨ha,hJ⟩ := drop_heights (K:=K) i j h
  have ht : sSup S * d a < sSup S :=
    mul_lt_of_lt_one_right (zero_lt_one.trans_le (le_csSup hb hp)) ha
  obtain ⟨_,⟨g,hg,rfl⟩,hgt⟩ := exists_lt_of_lt_csSup ⟨_,hp⟩ ht
  let b := g / a
  have high : sSup S < d b := by
    rw [← mul_lt_mul_iff_of_pos_right (drop_pos i j a)]
    change _ < d b * d a
    rwa [← map_mul, div_mul_cancel]
  have zero (x : borel n K) (hx : d b ≤ d x) : f x = 0 :=
    not_ne_iff.mp fun ne => high.not_ge (hx.trans (le_csSup hb ⟨x,ne,rfl⟩))
  refine ⟨b,zero b le_rfl,by rwa [div_mul_cancel],fun p ne => ?_⟩
  let u : borel n K := ⟨echU p, unip_le_borel (echU_mem_unip p)⟩
  apply zero (b * (u * down K p.1.val))
  have du : d u = 1 := by
    have e := (mem_unip_iff_diagProj u).mp (echU_mem_unip p)
    simp only [d, dropBy, MonoidHom.coe_mk, OneHom.coe_mk, e]
    simp
  rw [map_mul, map_mul, du, one_mul]
  apply le_mul_of_one_le_right (drop_pos i j b).le
  apply hJ
  exact fun hj => ne (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj)
    (by simp [mem_subsets.mp p.1.2])).symm


private lemma last_pairs : pairs ({Fin.last n}) = ∅ := by
  ext ⟨i,j⟩
  simp
  rintro rfl _; exact Fin.le_last _

private lemma last_triangular (p : Ech (n+1) K 1) (h : p.1.val = {Fin.last n}) :
    triangular p = (down K {Fin.last n}).val := by
  have : echU p = 1 := by
    ext i j
    have ne : (i,j) ∉ pairs p.1.val := by rw [h,last_pairs]; simp
    simp only [echU,val_fromIntegers_apply,shearInt,shear_apply,dite_eq_right ne,
      add_zero,Units.val_one, Matrix.one_apply]
    split <;> rfl
  rw [triangular,this,one_mul,h]
  rfl


lemma rank_le_one (ha : π.Admissible) (hs : π.Spherical) (hc : CompactCoefficients π) :
    n ≤ 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
  by_contra! gt
  obtain ⟨v,hv,hv0,c,e⟩ := hecke_vector ha hs 1
  obtain ⟨l,hl⟩ := SmRep.exists_dual hv0
  let f g := π.eval l (π.ρ g v)
  let j := Fin.last n
  obtain ⟨b,hb,ne,z⟩ := expanded 0 j (by simp [j]; omega) f (by simp [f,hl])
    (drop_bdd hc 0 j l v)
  have zero : hecke 1 (fun g => f (b.val * g)) = 0 := by
    simp only [hecke,f,map_mul,Module.End.mul_apply, ← map_sum, e, map_smul]
    exact (congrArg (c • ·) hb).trans (smul_zero _)
  have right : RightK (fun g => f (b.val * g)) := by
    intro g k hk; simp [f,Module.End.mul_apply,hv k hk]
  rw [right.hecke_eval 1 (fun J => if J = {j} then f (b * down K {j}).val else 0) (by
    intro p
    split
    · rw [last_triangular _ ‹_›]; rfl
    · exact z p ‹_›)] at zero
  rw [Finset.sum_eq_single {j}] at zero
  · simp [j,last_pairs] at zero
    exact ne zero
  · intro J _ h; simp [h]
  · simp

end OAI.NumberTheory.Langlands.Satake
