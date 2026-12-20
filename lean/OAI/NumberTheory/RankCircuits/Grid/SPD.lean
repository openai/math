module

public import OAI.NumberTheory.RankCircuits.SPD.Topology
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-!
# Internal SPD operations

Transfer larger statements as needed with `standardize`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w


@[internal] def HSPD (I : Obj) : Obj := ★(SPD I)
@[internal] def stdSPD {i : Type*} (x : SPD i) : HSPD (fixed i) := ★(x)

variable {I : Obj}

@[internal] def pmat (p : HSPD I) : HMatrix I I ℝ := ★(p.mat)

variable [HIdx I]

instance : One (HSPD I) := ⟨★ᵢ[I](1)⟩
instance : Inv (HSPD I) := ⟨fun p => ★ᵢ[I](p⁻¹)⟩

@[internal] def peval (p : HSPD I) (x : I ⟶ᵢ ℝˢ) : ℝˢ := ★ᵢ[I](p.eval x)
@[internal] def plogdet (p : HSPD I) : ℝˢ := ★ᵢ[I](p.logdet)
@[internal] def ppull (p : HSPD I) (g : HGL I ℝ) : HSPD I := ★ᵢ[I](p.pull g)

@[internal] def pscale (p : HSPD I) (c : ℝˢ) : HSPD I := ★ᵢ[I](p.scale c)
@[internal] def pdiag (x : I ⟶ᵢ ℝˢ) : HSPD I := ★ᵢ[I](SPD.diagE x)
@[internal] def pflat (g : HGL I ℝ) (x : I ⟶ᵢ ℝˢ) : HSPD I := ★ᵢ[I](SPD.flat g x)

@[internal] def pdist (p q : HSPD I) : ℝˢ := ★ᵢ[I](dist p q)
@[internal] def pchord (p q : HSPD I) (t : ℝˢ) : HSPD I := ★ᵢ[I](p.chord q t)
@[internal] def plogm (p : HSPD I) : HMatrix I I ℝ := ★ᵢ[I](p.logm)

variable (p q : HSPD I)
theorem pdist_nonneg : 0 ≤ pdist p q := by standardize; exact dist_nonneg
@[simp] theorem pdist_self : pdist p p = 0 := by standardize; exact dist_self _
theorem pdist_comm : pdist p q = pdist q p := by standardize; exact dist_comm ..
theorem pdist_triangle (r : HSPD I) : pdist p r ≤ pdist p q + pdist q r := by
  standardize; exact dist_triangle ..
theorem pdist_ppull (g : HGL I ℝ) : pdist (ppull p g) (ppull q g) = pdist p q := by
  standardize; exact SPD.dist_pull ..
theorem pdist_pchord (s t : ℝˢ) :
    pdist (pchord p q s) (pchord p q t) = |t-s| * pdist p q := by
  standardize; exact SPD.dist_chord ..
theorem pdist_pflat (g : HGL I ℝ) (x y : I ⟶ᵢ ℝˢ) :
    pdist (pflat g x) (pflat g y) = hvnorm (y-x) := by
  standardize
  simp [SPD.dist_eq,SPD.dsq_flat,Grid.vnorm,dotProduct,sq]

theorem exists_pflat : ∃ g a b, p = pflat g a ∧ q = pflat g b := by
  standardize; exact SPD.exists_flat ..

theorem pchord_pflat (g : HGL I ℝ) (x y : I ⟶ᵢ ℝˢ) (t : ℝˢ) :
    pchord (pflat g x) (pflat g y) t = pflat g ((1-t) • x + t • y) := by
  standardize; exact SPD.chord_flat ..

theorem peval_nonneg (x : I ⟶ᵢ ℝˢ) : 0 ≤ peval p x := by
  standardize; exact SPD.eval_nonneg ..
theorem peval_le (x : I ⟶ᵢ ℝˢ) : peval q x ≤ hexp (pdist p q) * peval p x := by
  standardize; exact SPD.eval_le ..

theorem pdist_stdSPD {i : Type*} [Fintype i] [DecidableEq i] (x y : SPD i) :
    pdist (stdSPD x) (stdSPD y) = std (dist x y) := by standardize; rfl

end OAI.NumberTheory.RankCircuits.NSA
