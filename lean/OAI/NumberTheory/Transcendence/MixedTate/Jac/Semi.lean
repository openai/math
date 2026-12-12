module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Develop
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

/-!
# Meromorphicity of development to a semiabelian variety

If periods around punctures are purely toric, the logarithmic
singularities exponentiate to meromorphic points (the torus part
has integral exponents). Thus the developing map is algebraic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Analytic Filter Set Topology Betti MeromorphicPoint

variable {G : AGp (Sp ℂ)}

def evalPt (z : ℂ) : G.pt (Sp.pt C₀) →+ G.pt cfiber :=
  G.map (eval z) (eval_base z)

lemma hol_point {f : ℂ → G.pt cfiber} (hf : HolAt f 0) :
    ∃ p : G.pt (Sp.pt C₀), ∀ᶠ z in 𝓝 (0 : ℂ), evalPt z p = f z := by
  let g : ℂ → G.alg.pt cfiber := f
  have hg : HolAt g 0 := hf
  obtain ⟨x,hx,e⟩ := of_hol_base G.alg.π (fun z => (g z).val)
    (regAt_subtype.mp hg) (fun z => (g z).prop)
  exact ⟨G.mkPt x hx, e.mono fun z he => (G.rawEquiv _).injective (Subtype.ext he)⟩

variable [AGp.ExpTheory]

/-- Monomial torus point, using integral exponents. -/
lemma toric_point (h : G.IsTorus) (l : G.lattice cfiber) :
    ∃ p : G.pt (Sp.pt C₀), ∀ w, evalPt (Complex.exp w) p =
      G.exp cfiber ((w / (2 * Real.pi * Complex.I)) • (l : G.Lie cfiber)) := by
  let c := h.coords
  obtain ⟨n,rfl⟩ := (c.lattice cfiber).surjective l
  obtain ⟨t,ht⟩ := uniformizer
  refine ⟨(c.pt _).symm (fun i => Additive.ofMul (t ^ n i)), fun w =>
    (c.pt cfiber).injective (funext fun i => Additive.toMul.injective ?_)⟩
  unfold evalPt
  rw [c.naturality, AddEquiv.apply_symm_apply]
  apply Units.ext
  change (((Units.map _) (t ^ n i) : ℂˣ) : ℂ) =
    c.val (G.exp cfiber ((w / tatePeriod) • _)) i
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]
  change (MeromorphicPoint.eval _ _) ^ _ = _
  rw [ht _ (Complex.exp_ne_zero w), c.val_exp, map_smul, Pi.smul_apply, c.lie_lattice,
    smul_eq_mul, ← Complex.exp_int_mul]
  congr 1
  field_simp [tatePeriod_ne_zero]

lemma residue_point (s : G.SemiData) (v : G.Lie cfiber)
    (hv : (2 * Real.pi * Complex.I) • v ∈ G.lattice cfiber)
    (he : s.p.d cfiber ((2 * Real.pi * Complex.I) • v) = 0) :
    ∃ p : G.pt (Sp.pt C₀), ∀ w, evalPt (Complex.exp w) p = G.exp cfiber (w • v) := by
  obtain ⟨l,hl⟩ := (s.seq.exact_dZ cfiber ⟨_,hv⟩).mp (Subtype.ext he)
  have h : s.i.d cfiber l.val = _ := congrArg Subtype.val hl
  obtain ⟨q,hq⟩ := toric_point s.torus l
  refine ⟨s.i.pt _ q, fun w => ?_⟩
  have e : s.i.pt cfiber (evalPt (Complex.exp w) q) =
      evalPt (Complex.exp w) (s.i.pt _ q) := s.i.naturality ..
  rw [← e, hq, AGp.pt_exp, map_smul, h, smul_smul,
    div_mul_cancel₀ _ Complex.two_pi_I_ne_zero]

variable {U X D : SchFT qbar} {j : U ⟶ X} {d : D ⟶ U}

def Weight (s : G.SemiData) (j : U ⟶ X) (g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber) : Prop :=
  ∀ x, (pullH ℚ (j.an qfiber) 1).dualMap x = 0 →
    s.p.d cfiber (g ((πH ℚ (d.an qfiber) 1).dualMap x)) = 0

variable {s : G.SemiData} {g : H1 d qfiber →ₗ[ℚ] G.Lie cfiber}
  {c : PathCocycle (U.pt qfiber) (G.Lie cfiber)}

omit [AGp.ExpTheory] in
lemma Weight.scale (h : Weight s j g) (n : ℕ) : Weight s j (n • g) := by
  intro x hx
  rw [LinearMap.smul_apply, map_nsmul, h x hx, smul_zero]

variable [Nonempty (D.pt qfiber)]

lemma semi_disk [IsOpenImmersion j.hom] (hu : IsCurve U)
    (hc : Moderate j c) (hr : Rep g c) (hw : Weight s j g)
    {f : U.pt qfiber → G.pt cfiber} (hd : (c.map (G.exp cfiber)).Develops f)
    {φ} (hφ : Disk j φ) :
    ∃ x : G.pt (Sp.pt C₀), ∀ᶠ z in 𝓝[≠] (0 : ℂ), evalPt z x = f (φ z) := by
  obtain ⟨o,v,⟨p,hp,hq⟩,F,hF,he⟩ := hc.residue hφ
  have hlat : (2 * Real.pi * Complex.I) • v ∈ G.lattice cfiber := by
    rw [← hp, AGp.mem_lattice]
    exact (hd p).trans (sub_self _)
  have hvan : s.p.d cfiber ((2 * Real.pi * Complex.I) • v) = 0 := by
    rw [← hp, hr.absolute hu]
    apply hw
    apply LinearMap.ext
    intro a
    refine (loopValue_pull (j.an qfiber) p a).trans ?_
    rw [loopValue_homotopic hq, loopValue_refl]
    rfl
  obtain ⟨x,hx⟩ := residue_point s v hlat hvan
  have hh : HolAt (fun z => f o + G.exp cfiber (F z)) 0 :=
    regAt_const.add ((AGp.regAt_exp _).comp (holAt_iff.mpr hF))
  obtain ⟨y,hy⟩ := hol_point hh
  refine ⟨y + x, ?_⟩
  filter_upwards [he, hy.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hez hyz hz
  obtain ⟨q,hq⟩ := hez _ (Complex.exp_log hz)
  have hxz := hx (Complex.log z)
  rw [Complex.exp_log hz] at hxz
  have hdq : G.exp cfiber (c.eval q) = _ := hd q
  rw [map_add, hyz, hxz, add_assoc, ← map_add, ← hq, hdq, add_sub_cancel]

variable [AlgebraizeMap]

lemma semi_alg [AGp.GeometryTheory] {J : Type} [Finite J]
    {b : J → (SFT.base (Sp qbar) ⟶ X)} (hu : IsCurveCap b j)
    (hc : Moderate j c) (hr : Rep g c) (hw : Weight s j g)
    {f : Based d G.zeroHom cfiber} (hd : (c.map (G.exp cfiber)).Develops f.map) :
    f.IsAlg := by
  have := hu.pair.openImm
  have := s.qp
  refine algebraize_disk hu f.map (hol_development hu.curve hc.regular f.map hd) ?_
  intro φ hφ
  obtain ⟨x,hx⟩ := semi_disk hu.curve hc hr hw hd hφ
  exact ⟨x.val, hx.mono fun z hz => congrArg (fun t => t.val) hz⟩

theorem compact_map (hu : IsCompactCurve U) (hs : IntegerSpan (d.an qfiber))
    (hG : G.AbVar) (hc : Moderate (𝟙 U) c) (h : Rep g c)
    (hr : LinearMap.range g ≤ G.latticeQ cfiber) :
    ∃ f : Based d G.zeroHom cfiber, f.IsAlg ∧ (∀ x, f.push x = 0 ↔ g x = 0) ∧
      (G.latticeQ cfiber ≤ LinearMap.range g → Function.Surjective f.push) := by
  have := hG.connected cfiber
  obtain ⟨n,f,hn,hd,hf⟩ := develop hu.toIsCurve hs hr hc.regular h
  have := hu.smooth
  have := hu.projective
  have := hG.qp
  exact ⟨f, algebraize f.map (hol_development hu.toIsCurve (hc.scale n).regular f.map hd),
    hf.kernel hn, hf.surjective hn⟩

theorem semi_map [AGp.GeometryTheory] {J : Type} [Finite J]
    {b : J → (SFT.base (Sp qbar) ⟶ X)} (hu : IsCurveCap b j)
    (hs : IntegerSpan (d.an qfiber)) (hc : Moderate j c) (h : Rep g c)
    (hw : Weight s j g) (hr : LinearMap.range g ≤ G.latticeQ cfiber) :
    ∃ f : Based d G.zeroHom cfiber, f.IsAlg ∧ (∀ x, f.push x = 0 ↔ g x = 0) ∧
      (G.latticeQ cfiber ≤ LinearMap.range g → Function.Surjective f.push) := by
  have := s.good.connected cfiber
  obtain ⟨n,f,hn,hd,hf⟩ := develop hu.curve hs hr hc.regular h
  exact ⟨f, semi_alg hu (hc.scale n) (h.scale n) (hw.scale n) hd, hf.kernel hn, hf.surjective hn⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jac
