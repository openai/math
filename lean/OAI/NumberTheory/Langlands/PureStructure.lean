module

public import OAI.NumberTheory.Langlands.WD.PureOps
public import OAI.NumberTheory.Langlands.Jordan.WeightFunction
public import OAI.NumberTheory.Langlands.FRep.FRepHom
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Pure pairs split
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function

section group
variable {k : Type} [Field k] {G : Type*} [Group G]
  {X Y : FRep k G}

variable [IsAlgClosed k]

open Jordan

theorem weightEnd_congr (X : FRep k G) (g : G) {φ ψ : k → k}
    (h : ∀ x ∈ X.roots g, φ x = ψ x) :
    weightEnd (X.ρ g) φ = weightEnd (X.ρ g) ψ := by
  classical
  refine max_ext (X.ρ g) (fun x y hy => ?_)
  by_cases hx : x ∈ X.roots g
  · rw [weightEnd_apply _ _ hy, weightEnd_apply _ _ hy, h x hx]
  · change x ∉ (X.ρ g).charpoly.roots at hx
    have hem : Module.End.maxGenEigenspace (X.ρ g) x = ⊥ := by
      rw [← Submodule.finrank_eq_zero, LinearMap.finrank_maxGenEigenspace_eq,
        ← Polynomial.count_roots, Multiset.count_eq_zero]
      exact hx
    rw [hem, Submodule.mem_bot] at hy
    rw [hy, map_zero, map_zero]

theorem Hom.semiconj_weightEnd (f : X.Hom Y) (g : G) (φ : k → k) :
    Semiconj f (weightEnd (X.ρ g) φ) (weightEnd (Y.ρ g) φ) :=
  Jordan.semiconj_weightEnd f.toLinearMap (f.comm g) φ


theorem Hom.section_of_disjoint (p : X.Hom Y) (hp : Surjective p) (g : G)
    (hg : ∀ z, Commute (X.ρ g) (X.ρ z))
    (hd : Disjoint ((X.sub p.ker).roots g) (Y.roots g)) :
    ∃ s : Y.Hom X, RightInverse s p := by
  classical
  let φ (x : k) := if x ∈ Y.roots g then (1:k) else 0
  have h₁ : weightEnd (Y.ρ g) φ = 1 :=
    (Y.weightEnd_congr g (ψ := 1) (fun x hx => ite_eq_left hx)).trans (map_one _)
  have h₀ : weightEnd ((X.sub p.ker).ρ g) φ = 0 :=
    ((X.sub p.ker).weightEnd_congr g (ψ := 0)
      (fun x hx => ite_eq_right (Multiset.disjoint_left.mp hd hx))).trans (map_zero _)
  let P := Hom.mk' X X (weightEnd (X.ρ g) φ) fun z x =>
    LinearMap.congr_fun (commute_weightEnd (hg z).symm φ).symm.eq x
  have hk : p.ker ≤ P.ker := by
    intro x hx
    change weightEnd (X.ρ g) φ (X.subtype p.ker ⟨x, hx⟩) = 0
    rw [← (X.subtype p.ker).semiconj_weightEnd, h₀]
    rfl
  let e := p.quotEquiv p.ker rfl hp
  refine ⟨(P.liftQ p.ker hk).comp e.symm.toIntertwiningMap, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hp y
  change p (P.liftQ p.ker hk (e.symm (e (X.mkQ p.ker x)))) = _
  rw [e.symm_apply_apply]

  change p (weightEnd (X.ρ g) φ x) = _
  rw [p.semiconj_weightEnd, h₁]
  rfl

end group


variable {k W : Type} [Field k] [Group W] [TopologicalSpace W] [WeilDegree W]
    [IsAlgClosed k] {s : Scale k}
    {ι : Type} [Finite ι] {w : ι → ℝ} {X Y : ι → FRep k W}

theorem Embeds.component_of_weighs (h : (pi X).Embeds (pi Y))
    (hx : ∀ i, (X i).Weighs s (w i)) (hy : ∀ i, (Y i).Weighs s (w i))
    (hw : Injective w) (i : ι) : (X i).Embeds (Y i) := by
  classical
  have hi : (X i).Embeds (pi X) := by
    refine ⟨single X i, LeftInverse.injective (g := proj X i) (fun x => ?_)⟩
    rw [proj_apply, single_apply, Pi.single_eq_same]
  obtain ⟨f, hf⟩ := hi.trans h
  let u j : (X i).Hom (Y j) := (proj Y j).comp f
  refine ⟨u i, fun x y hxy => hf (funext fun j => ?_)⟩
  by_cases hij : i = j
  · subst j; exact hxy
  · change u j x = u j y
    rw [((hx i).subsingleton_hom (hy j) (hw.ne hij)).allEq (u j) 0]
    rfl

theorem Iso.component_of_weighs (h : (FRep.pi X).Iso (FRep.pi Y))
    (hx : ∀ i, (X i).Weighs s (w i)) (hy : ∀ i, (Y i).Weighs s (w i))
    (hw : Injective w) (i : ι) : (X i).Iso (Y i) :=
  (h.embeds.component_of_weighs hx hy hw i).antisymm
    (h.symm.embeds.component_of_weighs hy hx hw i)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WD

open Function WeilDegree

variable {k W : Type} [Field k] [CharZero k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    [IsAlgClosed k] (D : WD k W)

theorem root_fil {j : ℤ} {g : W} {x : k} (hx : x ∈ (D.filRep j).roots g) :
    ∃ i ≤ j, x ∈ (D.gr i).roots g := by
  by_cases hj : j ≤ -(D.r.dim : ℤ)
  · have hd : (D.filRep j).dim = 0 :=
      (D.r.dim_sub_eq_zero _).mpr (D.filSub_low hj)
    rw [(FRep.roots_eq_zero_iff ..).mpr hd] at hx
    simp at hx
  rw [(D.ses_gr j).roots, Multiset.mem_add] at hx
  obtain h | h := hx
  · obtain ⟨i, hi, hx⟩ := root_fil h
    exact ⟨i, by omega, hx⟩
  · exact ⟨j, le_rfl, h⟩
termination_by (j + D.r.dim).toNat

omit [IsAlgClosed k] in
theorem ker_mkTop_embeds (m : ℕ) :
    ((D.kerPowRep (m+1)).sub (D.mkTop m).ker).Embeds (D.filRep (m-1)) := by
  let q : (D.kerPowRep (m+1)).Hom D.r := D.r.subtype _
  let f := q.comp ((D.kerPowRep (m+1)).subtype (D.mkTop m).ker)
  refine ⟨FRep.Hom.codRestrict f _ (fun x => (D.mkTop_eq_zero x.val).mp x.property), ?_⟩
  intro x y he
  have he' := congrArg Subtype.val he
  exact Subtype.ext (Subtype.ext he')


namespace PureStructure
variable {A B : WD k W} {s : Scale k} {w : ℝ}

theorem split (h : A.PureFor s w) : A.Split := by
  refine split_iff.mpr fun m => ?_
  have hopen : (A.kerPowRep (m+1)).OpenKer := A.openKer.sub _
  obtain ⟨n, hn, hc⟩ := hopen.exists_central_power
  let g := frob W ^ n
  have hg : (deg g : ℝ) ≠ 0 := by simp [g, hn.ne']
  apply (A.mkTop m).section_of_disjoint (A.mkTop_surjective m) g
  · intro z
    unfold g
    rw [map_pow]
    exact hc _ z
  · rw [Multiset.disjoint_left]
    intro x hx hy
    obtain ⟨j, hj, hx⟩ := A.root_fil (Multiset.mem_of_le ((A.ker_mkTop_embeds m).roots_le g) hx)
    have hEq := s.unique_weight W
      ((h.gr j).hasNorm (A.openKer_gr j) hx)
      ((h.top m).hasNorm (A.openKer_top m) hy)
    have : (j : ℝ) = m := sub_right_inj.mp (mul_left_cancel₀ hg hEq)
    have : j = m := by exact_mod_cast this
    omega


theorem iso_iff_coinv (ha : A.PureFor s w) (hb : B.PureFor s w) :
    A.Iso B ↔ A.coinv.Iso B.coinv := by
  refine ⟨Iso.coinv, fun h => ((split ha).iso_iff_top (split hb)).mpr fun m => ?_⟩
  let b := A.r.dim + B.r.dim + m + 1
  have hA : A.N ^ b = 0 := pow_eq_zero_of_le (by unfold b; omega) A.N_pow_dim
  have hB : B.N ^ b = 0 := pow_eq_zero_of_le (by unfold b; omega) B.N_pow_dim
  have H := ((split ha).coinv_iso hA).symm.trans (h.trans ((split hb).coinv_iso hB))
  refine H.component_of_weighs (fun i => ha.top i) (fun i => hb.top i) ?_
    ⟨m, by unfold b; omega⟩
  intro i j he
  exact Fin.ext (Nat.cast_injective (sub_right_inj.mp he))

theorem iso_iff_r (ha : A.PureFor s w) (hb : B.PureFor s w) :
    A.Iso B ↔ A.r.Iso B.r := by
  refine ⟨Iso.r, fun h => ((split ha).iso_iff_gr (split hb)).mpr fun j => ?_⟩
  let b := A.r.dim + B.r.dim + j.natAbs + 1
  have hA : A.N ^ b = 0 := pow_eq_zero_of_le (by unfold b; omega) A.N_pow_dim
  have hB : B.N ^ b = 0 := pow_eq_zero_of_le (by unfold b; omega) B.N_pow_dim
  have H := ((split ha).r_iso_gr hA).symm.trans (h.trans ((split hb).r_iso_gr hB))
  refine H.component_of_weighs (fun i => ha.gr i) (fun i => hb.gr i) ?_
    ⟨j, Finset.mem_Ioo.mpr (by unfold b; omega)⟩
  intro i j he
  exact Subtype.ext (Int.cast_injective (sub_right_inj.mp he))

theorem subsingleton_hom {v : ℝ} (ha : A.PureFor s w) (hb : B.PureFor s v) (hw : w < v) :
    Subsingleton (A.Hom B) := by
  obtain ⟨l⟩ := (split ha).lifts
  refine ⟨fun f g => l.hom_ext (fun m x => ?_)⟩
  let i : (A.kerPowRep (m+1)).Hom (A.filRep m) :=
    A.r.inclusion (A.kerPow_le_filSub (by omega))
  suffices h : Subsingleton ((A.top m).Hom (B.filRep m)) by
    have he := h.allEq ((f.mapFil m).comp (i.comp (l.s m))) ((g.mapFil m).comp (i.comp (l.s m)))
    have hz := congrArg Subtype.val (DFunLike.congr_fun he x)
    exact hz
  apply FRep.subsingleton_hom_of_disjoint (g := frob W)
  rw [Multiset.disjoint_left]
  intro y hy hy'
  obtain ⟨j, hj, hj'⟩ := B.root_fil hy'
  have hw' : w - m < v - j := by
    have : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  exact Multiset.disjoint_left.mp ((ha.top m).disjoint (hb.gr j) hw'.ne) hy hj'

end PureStructure

end OAI.NumberTheory.Langlands.WD
