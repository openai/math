module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitResidue
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.LatticeModifications.RelPicFr

/-! # Frobenius on weights and fixed chains -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step QC

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}


section

lemma semi_red {X : Space k} [PerfectLocal p X] {G : GD X} [PerfectLocal p G.arr]
    {s : GhostSystem p G n} (L : s.Lat) :
    Nonempty (SemiCorr p 1 L.red (L.fr 1).red) := by
  have e : (L.fr 1).shrink 1 = (L.shrink 1).fr 1 :=
    GhostSystem.Lat.ext fun _ _ _ => (Lat.map_shrink ..).symm
  exact (show ∀ M h, M = (L.shrink 1).fr 1 →
      Nonempty (SemiCorr p 1 L.red ((L.fr 1).quot M h)) from by
    rintro _ _ rfl
    exact ⟨L.frCorr _ 1 L.down_shrink.le⟩) _ _ e

lemma frob_iso :
    Nonempty ((pull (lat.frob p k n 1)).obj (lat.red ..) ≅
      (frobPull p _).obj (lat.red ..)) := by
  let L := lat.universal p k n
  obtain ⟨c⟩ := semi_red L
  obtain ⟨e⟩ := c.compare (SemiCorr.zero p L.red).succ
  obtain ⟨u,-⟩ := (L.fr 1).exists_redIso (lat.frob p k n 1) (by
    intro A _ x
    change ((lat.lattice x).map _).pt = _
    rw [← lat.frob_pt,lat.pt_lattice])
  exact ⟨u.symm ≪≫ (EQC.forget _).mapIso e⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

lemma power_c1 {X : Space k} (L : Line X) (m : ℕ) (h : m ≠ 0) :
    c1 (L.pow m) = (m : ℚ) • c1 L := by
  cases m
  · contradiction
  rename_i m
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    change c1 ((L.pow (m+1 : ℕ)).mul L) = _
    rw [c1_mul,ih,Nat.cast_succ (m+1),add_smul,one_smul]

variable (p k) in
abbrev redline : Line (lat p k 1) := ⟨_,lat.hasRank_red ..⟩

lemma frob_one :
    A.pull (lat.frob p k 1 1) (c1 (redline p k)) = (p : ℚ) • c1 (redline p k) := by
  rw [← c1_pull, ← power_c1 _ _ (Fact.out (p := p.Prime)).ne_zero]
  exact c1_iso ((Classical.choice frob_iso) ≪≫ (redline p k).frobPowerIso p)

lemma frob_c1 (d : ℤ) :
    A.pull (lat.frob p k 1 d) (c1 (redline p k)) =
      ((p : ℚ) ^ d) • c1 (redline p k) := by
  have h : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  induction d using Int.induction_on with
  | zero => rw [lat.frob_zero,A.pull_id,zpow_zero,one_smul]
  | succ i ih =>
    rw [lat.frob_add,A.pull_comp,ih,map_smul,frob_one,← mul_smul,zpow_add₀ h,zpow_one]
  | pred i ih =>
    apply smul_right_injective _ h
    dsimp only
    rw [← map_smul,← frob_one,← A.pull_comp,← lat.frob_add,
      show (1:ℤ) + (-i-1) = -i by omega,ih,smul_smul]
    congr 1
    nth_rw 2 [← zpow_one (p : ℚ)]
    rw [← zpow_add₀ h]
    congr 1
    omega

end

variable (d : ℤ) (σ : Equiv.Perm E)

variable (p k n) in
public abbrev clock : torus p k n E ⟶ torus p k n E :=
  latSpace.F p k 1 d (σ.prodCongr (Equiv.refl (Fin n)))

public lemma clock_line [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
    (e : E) (i : Fin n) :
    A.pull (clock p k n d σ) (chern (weightLine p k e i) 1) =
      ((p : ℚ) ^ d) • chern (weightLine p k (σ.symm e) i) 1 := by
  let π (z : E) : torus p k n E ⟶ lat p k 1 := pi.π _ (z,i)
  have eq : clock p k n d σ ≫ π e = π (σ.symm e) ≫ lat.frob p k 1 d := rfl
  have h (z) : chern (weightLine p k z i) 1 = A.pull (π z) (c1 (redline p k)) :=
    c1_pull (redline p k) (π z)
  rw [h,h,← A.pull_comp,eq,A.pull_comp,frob_c1,map_smul]

lemma F_pt {A : CommAlgCat.{0} k} [PerfectRing A p] (L : Lats p n E A) :
    (latSpace.F p k n d σ).app (Lats.pt L) =
      Lats.pt (Lats.map (pfrobPow A p d) (L ∘ σ.symm)) :=
  funext fun _ => lat.frob_pt ..

variable [Finite E]

lemma split_clock (D D' : E → Fin n → ℤ) (h : ∀ e, D' (σ e) = D e) :
    splitMap p k D ≫ latSpace.F p k n d σ = clock p k n d σ ≫ splitMap p k D' := by
  apply PerfectLocal.hom_ext p
  intro A _ y
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective y
  rw [Space.comp_app,splitMap_pt,F_pt,Space.comp_app,clock,F_pt,splitMap_pt,split_map]
  refine congrArg _ (congrArg (Lats.map _) (funext fun e => ?_))
  have eq : D' e = D (σ.symm e) := by rw [← h,σ.apply_symm_apply]
  simp [split,twistLines,eq]

public lemma input_clock :
    input p k n E ≫ latSpace.F p k n d σ = clock p k n d σ ≫ input p k n E :=
  split_clock _ _ _ _ (fun _ => rfl)

public lemma seat_clock {u : List (Step n E)} (a : Idxs u) :
    fixedChain p k a ≫ chain.F p k d σ u =
      clock p k n d σ ≫ fixedChain p k (Idxs.rename σ u a) := by
  apply chain.hom_ext
  intro i
  rw [Category.assoc,chain.F_vertex,← Category.assoc,fixedChain_vertex,
    Category.assoc,fixedChain_vertex]
  exact split_clock _ _ _ _ (fun e => Idxs.depth_rename σ a e i)

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
