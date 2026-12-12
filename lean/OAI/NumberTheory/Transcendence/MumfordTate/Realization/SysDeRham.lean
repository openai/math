module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodFormula

/-! # De Rham property of full systems from cells -/

public section

open AlgebraicGeometry Matrix Module

namespace OAI.NumberTheory.Transcendence
open MumfordTate Groups Deep Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ} {i : ℤ}

namespace Deep.PP

variable (pp : PP) [pp.Spec] (p : Nat.Primes) (ι : qbar →+* Qpbar p)
  {X : Cell (SchFT (Qpbar p))} (d : Basis n (Qpbar p) (X.HD i)) (b : Basis n ℚ_[p] (X.ET p i))

lemma period_inv_mulVec_repr (x : X.HD i) :
    ((pp.period d b)⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ d.equivFun x) =
      BD.inc p ∘ (b.baseChange _).equivFun (pp p X i x) := by
  have e : algebraMap (Qpbar p) _ ∘ d.equivFun x =
      BD.inc p ∘ (algebraMap _ _ ∘ d.equivFun x) := funext fun _ => ((BD.inc p).commutes _).symm
  rw [pp.period_inv_val d.formsBasis b, e, ← pp.matrix_mulVec_repr d]
  exact funext fun _ => ((BD.inc p).toRingHom.map_mulVec ..).symm

lemma filteredPeriod (Y : Sys K n)
    (h : ∀ (j : ℤ) (x : X.HD i),
      pEmbedAlg p ι ∘ d.equivFun x ∈ Y.FdR RI.hod j ↔ x ∈ X.FD i j) :
    Y.FilteredPeriod p ι (pp.period d b) := by
  let e := tateCycloCp p ι
  refine .mk_span ?_ ?_
  · intro j v hv a
    obtain ⟨x,rfl⟩ := d.equivFun.surjective v
    rw [period_inv_mulVec_repr, Function.comp_apply]
    rcases le_total j 0 with hj | hj
    · exact BD.fil_anti p hj ((BD.fil_zero _).mpr ⟨_,rfl⟩)
    lift j to ℕ using hj
    obtain ⟨y,hy⟩ := pp.filtered e j ((h _ x).mp hv)
    rw [hy, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
    refine (BD.mem_fil (BD.t_parameter e) ..).mpr ?_
    rw [zpow_natCast]
    exact ⟨_,rfl⟩
  · let f := (b.baseChange (BDPlus p)).equivFun
    have hs := congrArg (Submodule.map f.toLinearMap) (pp.span e X i)
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective] at hs
    refine RSys.deepFil_span _ hs ?_
    rintro _ ⟨y,⟨j,x,hx,hy⟩,rfl⟩
    refine RSys.deepFil_div (BD.t_parameter e) _ ((h _ x).mpr hx) ?_
    rw [period_inv_mulVec_repr, hy, map_smul, zpow_natCast]
    funext a
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow]
    rfl

end Deep.PP

namespace Cell.Frames

variable {k : Type} [Field k] {X : Cell (SchFT k)} {s : k →+* ℂ}
  (r : X.Frames s i n)

section

variable [ArtinKit] {l : Type} [Field l] [IsAlgClosed l]
  {Y : Cell (SchFT l)} {u : k →+* l}
  {f : Along Y X (Sp.map u)} (hf : f.IsCart) {t : l →+* ℂ} (hu : t.comp u = s)
  (p : ℕ) [Fact p.Prime]

noncomputable def alongEt : Basis n ℚ_[p] (Y.ET p i) :=
  (hf.isBC_etLift p i (Geo.hol_pt_comp hu)).basis r.b

omit [DecidableEq n] [Fintype n] in
lemma alongEt_apply (j) :
    r.alongEt hf hu p j = f.etLift p i (Geo.hol_pt_comp hu) (r.b j) :=
  (hf.isBC_etLift ..).basis_apply ..

end

variable (pp : PP)

section

variable {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
  {Y : Cell (SchFT (Qpbar p))} {u : k →+* Qpbar p}
  {f : Along Y X (Sp.map u)} (hf : f.IsCart) (hu : (pEmbedAlg p ι).comp u = s)

lemma pPeriod_alongEt [ArtinKit] [Geo.DRComparison] [pp.Basic] :
    r.pPeriod pp p ι = pp.period (r.along hf hu).d (r.alongEt hf hu p) := by
  rw [r.pPeriod_along pp hf hu, funext (along_d hf hu r), funext (alongEt_apply r hf hu p)]

end

variable [RealizationKit] [pp.Spec]

lemma sys_filteredPeriod (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    {u : k →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s) :
    (r.sys pp K).FilteredPeriod p ι (r.pPeriod pp p ι) := by
  have hf := X.isCart_bc (Sp.map u)
  have hz : (r.along hf hu).arch ⊤ = r.arch ⊤ :=
    (archRule_natural ⊤).obj_along hf hu .top r
  rw [pPeriod_alongEt r pp hf hu]
  apply pp.filteredPeriod
  intro j x
  change vecMap (pEmbedAlg p ι) _ ∈ (r.arch ⊤).FdR id j ↔ _
  rw [← hz, arch_FdR, vecMap_mem_vecSpan_iff, d_mem_FD]

theorem sys_isDeRham (hs : LandsIn s qbar) (h : LandsIn s K) :
    (r.sys pp K).IsDeRham := by
  refine .mk' (r.sys_etale pp hs h) (r.sys_hasMHS pp h).isMHS
    (fun p ι => r.pPeriod pp p ι) (fun p ι => (r.sys_pp ..).symm)
    (fun p ι => r.sys_filteredPeriod pp p ι (hs.pEmbedAlg_comp p ι)) ?_
    (fun _ => r.pPeriod_post pp hs)
  intro p ι σ
  rw [sys_rhoAdic]
  exact r.pPeriod_conjugate pp hs hs r rfl ι fun x =>
    (mem_GK _).mp σ.2 _ (h.mem x)

end Cell.Frames
end OAI.NumberTheory.Transcendence
