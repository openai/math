module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatchPaths
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual

/-!
# Common steps in matching realizations

Generic comparison criterion: Model X (homology) coincides
with cell dual if P agrees and model filtrations are perpendicular
to the corresponding cell filtrations.

Lattice Betti coordinates `v x` are (complex) column vectors.
Dual cell comparison expression on such vectors.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups AGp Geo Cell Module Matrix

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD


local notation "σ" => algebraMap qbar ℂ

variable {n : Type} [DecidableEq n] [Fintype n]

lemma Groups.RSys.IsMHS.eq_of_le {K : IntermediateField ℚ ℂ} {X Y : RSys K HT n}
    (hx : X.IsMHS id) (hy : Y.IsMHS id) (hp : X.P = Y.P)
    (hw : X.W id ≤ Y.W id) (hf : X.F id ≤ Y.F id) : X = Y := by
  have hm : hx.mhs.IsHom hy.mhs 1 :=
    ⟨(X.isHom_id).rat, fun w => by simpa using hw w, fun p => by simpa using hf p⟩
  refine RSys.ext hp (funext fun z => Units.ext ?_)
  simpa [hx.mhs_action, hy.mhs_action] using hm.comm z

variable {C : Cell (SchFT qbar)}

lemma Cell.Frames.eq_dual_of_le [MumfordTate.FrameMixed] (r : C.Frames σ 1 n)
    {X : HSys n} (hx : X.IsMHS id) (hp : X.P = r.hsys.dual.P)
    (hw : ∀ w, X.W id w ≤ dotPerp (r.W (-1-w)))
    (hf : ∀ p, X.F id p ≤ dotPerp (r.F (1-p))) : X = r.hsys.dual := by
  have hr := (r.hsys_hasMHS .val).isMHS
  refine hx.eq_of_le hr.dual hp (fun w => ?_) (fun p => ?_)
  · rw [hr.exhausts.dual_W, r.hsys_W]
    exact hw w
  · rw [hr.exhausts.dual_F, r.hsys_F]
    exact hf p

namespace AGp.BettiRule

variable {L V : Type*} [AddCommGroup L] [AddCommGroup V] [Module ℚ V] {j : L →ₗ[ℤ] V}

/-- Coordinates in a compatible pair of frames. -/
structure Coord (q : BettiRule qbarPt C j) (v : L → n → ℂ) (r : C.Frames (algebraMap qbar ℂ) 1 n)
    : Prop where
  eq (x : L) (i : n) : (q.Z (r.b i) x : ℂ) = v x i

namespace Coord

variable {q : BettiRule qbarPt C j} {v : L → n → ℂ}
  {r : C.Frames (algebraMap qbar ℂ) 1 n} (h : q.Coord v r)
include h

omit [DecidableEq n] [Fintype n] in
lemma Z_bc (x : L) (i : n) :
    q.Z (r.bc i) x = v x i :=
  (q.Z_post (algebraMap ℚ ℂ).toAddMonoidHom _ _).trans (h.eq x i)

omit [DecidableEq n] in
lemma dot (x : L) (w : n → ℂ) :
    v x ⬝ᵥ w = q.Z (r.B w) x := by
  rw [dotProduct_comm, Frames.B_apply]
  simp only [dotProduct, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    h.Z_bc, smul_eq_mul]

variable [Comparison]

omit [DecidableEq n] in
lemma span : Submodule.span ℂ (Set.range v) = ⊤ := by
  apply dotPerp_injective
  rw [dotPerp_top]
  refine bot_unique fun w hw => ?_
  rw [Submodule.mem_bot]
  apply r.bijective_B.injective
  apply q.Z.injective
  rw [map_zero, map_zero]
  refine LinearMap.ext fun x => ?_
  rw [← h.dot, dotProduct_comm, LinearMap.zero_apply]
  exact mem_dotPerp.mp hw _ (Submodule.subset_span ⟨x,rfl⟩)

lemma dual_P_mul (x : L) (i : n) :
    (r.hsys.dual.P.val *ᵥ v x) i = q.Z (C.period σ 1 (r.d i)) x := by
  rw [r.period_d]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.Z_bc]
  rfl

lemma P_eq {G : AGp (Sp qbar)} (D : Basis n qbar G.ratLie)
    (lift : L → G.Lie qbarPt) (P : GL n ℂ)
    (hl : ∀ x, (extendBasis qbarPt D).equivFun.symm (P.val *ᵥ v x) = lift x)
    (he : ∀ i x, q.Z (C.period σ 1 (r.d i)) x = extendDual qbarPt (D.dualBasis i) (lift x)) :
    P = r.hsys.dual.P := by
  have ec (i) : extendDual qbarPt (D.dualBasis i) = (extendBasis qbarPt D).coord i :=
    LinearMap.ext_on_range (G.span_extend qbarPt) fun x => by
      simp [Basis.coord_apply]
  have hm : P.val.mulVecLin = r.hsys.dual.P.val.mulVecLin := by
    refine LinearMap.ext_on_range h.span fun x => funext fun i => ?_
    rw [mulVecLin_apply, mulVecLin_apply, h.dual_P_mul, he, ec]
    exact congrFun ((extendBasis qbarPt D).equivFun.symm_apply_eq.mp (hl x)) i
  exact Units.ext (ext_of_mulVec_single fun _ => LinearMap.congr_fun hm _)

omit [DecidableEq n] in
lemma le_dotPerp_F {U : Type*} [AddCommGroup U] [Module ℂ U] (log : L → U)
    (pLog : (n → ℂ) →ₗ[ℂ] U) (hv : ∀ x, pLog (v x) = log x)
    (hf : ∀ c ∈ C.F σ 1 1, ∃ ℓ : Dual ℂ U, ∀ x, q.Z c x = ℓ (log x))
    (hd : ∀ a : C.ι, 0 ≤ C.deg a) (p : ℤ) :
    (if p < 0 then ⊤ else if p = 0 then LinearMap.ker pLog else ⊥) ≤ dotPerp (r.F (1-p)) := by
  split
  · rw [Frames.F, C.F_eq_bot_of_lt σ 1 (fun a => by have := hd a; omega),
      Submodule.comap_bot, LinearMap.ker_eq_bot.mpr r.bijective_B.injective, dotPerp_bot]
  split
  · subst p; rw [sub_zero]
    refine fun u hu => mem_dotPerp.mpr fun w hw => ?_
    obtain ⟨ℓ,hℓ⟩ := hf (r.B w) hw
    have eq (z) : z ⬝ᵥ w = ℓ (pLog z) := by
      have hz : z ∈ Submodule.span ℂ (Set.range v) := h.span ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨x,rfl⟩ := hx
        rw [h.dot, hℓ, hv]
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, map_add, map_add]
      | smul c x _ hx => rw [smul_dotProduct, hx, map_smul, map_smul]
    rw [eq, LinearMap.mem_ker.mp hu, map_zero]
  · exact bot_le

end Coord
end AGp.BettiRule

lemma AGp.exists_deRham_basis {U V : Type*} [AddCommGroup U] [Module qbar U]
    [Module.Finite qbar U] [AddCommGroup V] [Module qbar V]
    {f : Dual qbar U →ₗ[qbar] V} (hf : Function.Bijective f) (b : Basis n qbar V) :
    ∃ D : Basis n qbar U, ∀ i, b i = f (D.dualBasis i) := by
  obtain ⟨D,rfl⟩ := BettiRule.dualFrame_surjective
    (LinearEquiv.ofBijective f hf).symm b
  exact ⟨D, by simp⟩

end OAI.NumberTheory.Transcendence
