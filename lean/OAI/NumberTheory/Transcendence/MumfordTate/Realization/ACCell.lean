module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrSpread
public import OAI.NumberTheory.Transcendence.Deep.Frob.Honest
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ACScalar
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange

/-!
# Integral crystalline periods

For a proper cell over ℚ (smooth projective terms), one can choose
frames such that for almost all p the inverse comparison (de Rham to
étale) has entries in the integral crystalline period ring.

* Spread to ℤ[1/n!] and use integral de Rham classes there for
  the frame over ℚ; possible by flat base change.
* Integral Betti basis gives étale basis integral on the étale
  lattice at every prime.
* Thus the existence of integral coupons redeeming model classes
  (hypothesis `Honest`) gives actual integrality.

We work existentially since this suffices for transfer to all systems.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix Module Filter

namespace OAI.NumberTheory.Transcendence

open MumfordTate Groups Deep Crys Spread Arith.Local

-- As in CForms Detector Staircase
lemma Spread.awayToRat_flat (m : ℕ) : (awayToRat m).Flat := by
  let := (awayToRat m).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := AwayFactorial m) (A := ℚ)
    (Subsingleton.elim ..)
  have : IsFractionRing (AwayFactorial m) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (m.factorial : ℤ)) _ _
  exact IsLocalization.flat _ (nonZeroDivisors (AwayFactorial m))

namespace Cell.Frames

variable [ArtinKit]
  {k : Type} [Field k] {s : k →+* ℂ} {X : Cell (SchFT k)} {i : ℤ}
  {n : Type} {r : X.Frames s i n}

lemma integral_alongEt {l : Type} [Field l] [IsAlgClosed l] {t : l →+* ℂ} {u : k →+* l}
    {Y : Cell (SchFT l)} {f : Along Y X (Sp.map u)} (hf : f.IsCart) (hu : t.comp u = s)
    (p : ℕ) [Fact p.Prime]
    (hb : X.IntegralBasis (Sp.pt s) i r.b) :
    OAI.NumberTheory.Transcendence.IntegralBasis (Y.etTower p i).toRat (r.alongEt hf hu p) := by
  let ht := Geo.hol_pt_comp hu
  refine hb.transport (fun x => Y.BETZ _ p i (f.pullB ℤ i ht x))
    (f.etLift p i ht).toAddMonoidHom.toIntLinearMap ?_ ?_ (r.alongEt_apply hf hu p)
  · intro x
    change _ = f.etLift p i ht _
    rw [← BET_castB, Along.etLift_apply]
    exact congrArg _ (f.postS_pullB i ht (algebraMap ℤ ℚ).toAddMonoidHom x)
  · rw [← Function.comp_def, Set.range_comp, (hf.bijective_pullB ℤ i ht).2.range_eq, Set.image_univ]
    exact (Y.isBaseChange_BETZ ..).isBC.span id (by simp)

variable {pp : PP} [pp.Basic] [Geo.Comparison]
variable {p : ℕ} [Fact p.Prime]

lemma integral_entry [Fintype n] [DecidableEq n]
    {u : k →+* Qpbar p}
    {Y : Cell (SchFT (Qpbar p))} {f : Along Y X (Sp.map u)} (hf : f.IsCart)
    {ι : qbar →+* Qpbar p} (hu : (pEmbedAlg p ι).comp u = s)
    (hb : X.IntegralBasis (Sp.pt s) i r.b) (a b : n)
    (h : pp.Redeemed (f.pullD i (r.d b))) :
    (r.pPeriod pp p ι)⁻¹ a b ∈ ACBD p := by
  have he : PP.EntryIntegral (r.alongEt hf hu p) a := by
    intro z
    obtain ⟨v,hv⟩ := (integral_alongEt hf hu p hb).coord_exists z a
    refine ⟨v,?_⟩
    rw [ATower.toRat, TensorProduct.mk_apply] at hv
    exact hv.symm
  obtain ⟨w,hw⟩ := h.repr he
  rw [r.pPeriod_alongEt pp hf hu, pp.period_inv_apply (Basis.formsBasis _),
    PP.matrix_apply, along_d, hw, ACBD.mem]
  exact ⟨w,BT.toBD_def _⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_ac_frames [BasicFacts.{0}] [LogFam.EvalFacts]
    (hh : pp.Honest) (Z : Cell (SchFT ℚ))
    (h : ∀ j, Smooth (Z.X j).π ∧ IsProjective (Z.X j).π)
    (s : ℚ →+* ℂ) (i : ℤ) :
    ∃ (n : ℕ) (r : Z.Frames s i (Fin n)),
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι a b, (r.pPeriod pp p ι)⁻¹ a b ∈ ACBD p := by
  obtain ⟨m,M,hM,⟨e⟩⟩ := (cell_descends_rat Z (@Smooth ⊓ @IsProjective) h).exists
  obtain ⟨_,_,D,hD,A,⟨e'⟩⟩ := M.exists_map_good hM
  let g := ((M.bc _).lcomp e.hom).rcomp e'.inv
  have hg : g.IsCart := ((M.isCart_bc _).lcomp e.hom).rcomp e'.inv
  have hbc := hg.eval_isBC_fromN_pull (fun _ => hD.smooth _) (awayToRat_flat m) s i
  obtain ⟨n,B,hB⟩ := Z.exists_integralBasis (Sp.pt s) i
  have : ∃ d : Basis (Fin n) ℚ (Z.HD i), ∀ b, d b ∈ Set.range ((Z.fromN i).comp (g.pullN i)) := by
    obtain ⟨T,hT,hspan,hi⟩ := exists_linearIndependent ℚ (Set.range ((Z.fromN i).comp (g.pullN i)))
    have ht : Submodule.span ℚ T = ⊤ := hspan.trans (hbc.span id (by simp))
    let b := Basis.mk hi (by rw [Subtype.range_val, ht])
    refine ⟨b.reindex (b.indexEquiv (ofB B).d), fun j => hT ?_⟩
    simp [b]
  obtain ⟨d,hd⟩ := this
  let r : Z.Frames s i (Fin n) := ⟨B,d⟩
  refine ⟨n,r,?_⟩
  filter_upwards [eventually_awayToPadicInt m] with p ⟨α⟩ ι a b
  let u := algebraMap ℚ (Qpbar p)
  refine integral_entry (r := r) (Z.isCart_bc (Sp.map u)) (Subsingleton.elim ..) hB a b ?_
  obtain ⟨x,hx⟩ := hd b
  change Z.fromN i (g.pullN i x) = r.d b at hx
  rw [← hx, Along.pullD_fromN, ← Along.pullN_apply, ← Along.pullN_comp]
  refine hh ((algebraMap ℤ_[p] _).comp α) ?_ hD _ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (m.factorial : ℤ)) (Subsingleton.elim ..)

end Cell.Frames
end OAI.NumberTheory.Transcendence
