module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Skeleton
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CrystalPoint
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CrystalFrobenius
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs

/-!
# Crystal gauges of measurements

Combine relative Frobenius and absolute comparison. At Teichmüller points
we have simultaneously

* flag-preserving absolute comparison `P` with controlled L-multiplier
  and prescribed T-block (via spot checks);
* `φ(P)=P G`, for `G` the relative Frobenius.

Since `φ` sends the Teichmüller point to its p-th power, it follows that
`G` preserves the flag, scales the L-pairing between x and x^p and has
prescribed T-block, the crystalline slot dual. Via `Point` we get an L crystal
gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Deep Arith.Local Groups Matrix Polynomial F Filter Betti

variable {p : Nat.Primes} (ι : qbar →+* Qpbar p)

lemma teich_test_phi {a : F.Integers p} (ha : IsTeich a) :
    ∃ x : Qpbar p, IsAlgebraic ℚ x ∧ algebraMap _ ℂ_[p] x = a ∧
      pPhi p ι (pEmbedAlg p ι x) = pEmbedAlg p ι (x ^ (p : ℕ)) := by
  obtain ⟨n,h,ha⟩ := ha
  have hn := p.property.coprime_iff_not_dvd.mp h
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _))
  have ha' : (a : ℂ_[p]) ^ n = 1 := congrArg Subtype.val ha
  obtain ⟨x,hx⟩ : (a : ℂ_[p]) ∈ (⊥ : IntermediateField (Qpbar p) _) := by
    rw [← (algebraicClosure (Qpbar p) ℂ_[p]).eq_bot_of_isAlgClosed_of_isAlgebraic,
      mem_algebraicClosure_iff]
    exact .of_pow hn' (ha'.symm ▸ isAlgebraic_one)
  change algebraMap _ ℂ_[p] x = a at hx
  have hx' : x ^ n = 1 := (algebraMap _ ℂ_[p]).injective (by rw [map_pow, hx, ha', map_one])
  refine ⟨x, .of_pow hn' (hx'.symm ▸ isAlgebraic_one), hx, ?_⟩
  obtain ⟨g,hg⟩ := exists_geoFrob p
  have := pPhi_cr p ι (BC.unram p ⟨x,root_mem_unram hn hx'⟩)
  rw [BC.φ_unram hg, crEmbed_apply, crEmbed_apply, BC.coe_unram, BC.coe_unram] at this
  rw [← hg.root hn hx']
  rw [pEmbedAlg_apply, pEmbedAlg_apply]
  exact this

lemma FrobEquation.cloud {I : Type} [Fintype I]
    {P : Matrix I I (BDPlus p)} {G : Matrix I I (Qpbar p)} (h : FrobEquation P G) :
    let P' := P.map ((pEmbed p ι).comp (BD.inc p).toRingHom)
    P'.map (pPhi p ι).toRingHom = P' * G.map (pEmbedAlg p ι) := by
  obtain ⟨C,hC,he⟩ := h
  intro P'
  have hP : P' = (C.map (BC p).val).map (pEmbed p ι) := by rw [hC]; rfl
  conv_lhs => rw [hP]
  have : ((C.map BC.φ).map (BC p).val).map (pEmbed p ι) =
      P' * G.map (pEmbedAlg p ι) := by
    rw [he, Matrix.map_mul]
    exact congrArg (P' * ·) (show _ = G.map (pEmbedAlg p ι) from Matrix.ext fun i j =>
      (pEmbedAlg_apply ..).symm)
  rw [← this]
  ext i j
  have := pPhi_cr p ι (C i j)
  rw [crEmbed_apply, crEmbed_apply] at this
  exact this

variable {ι} {t : Sys ⊥ Unit}

private lemma mult_aux
    (ht : (t.cr pPhi p ι).val () () = (resCard ⊥ ι : ℂ)⁻¹) :
    (gl1 (t.pp p ι)).val⁻¹ * pPhi p ι (gl1 (t.pp p ι)).val = ((p : ℕ) : ℂ) := by
  rw [resCard_bot] at ht
  change (gl1 (t.cr pPhi p ι)).val = _ at ht
  rw [RSys.cr, Phi.over_bot, map_mul, Units.val_mul] at ht
  apply inv_injective
  rw [mul_inv, inv_inv, ← ht, ← map_inv₀, ← Units.val_inv_eq_inv_val, ← map_inv]
  rfl

section

variable [StiffGeometry] {pp : PP} {S : Setup} {X : Sys ⊥ S.T}

/-- Taking the quotient of a good comparison and its image by crystalline
Frobenius, when the point goes to its p-th power. -/
theorem Setup.Capsule.frob_good {τ : ℂ} (r : S.Capsule τ)
    (ht : (t.cr pPhi p ι).val () () = (resCard ⊥ ι : ℂ)⁻¹)
    {x : Qpbar p} (hx : pPhi p ι (pEmbedAlg p ι x) = pEmbedAlg p ι (x ^ (p : ℕ)))
    {P G : Matrix S.indices S.indices ℂ}
    (he : P.map (pPhi p ι).toRingHom = P * G)
    (hu : IsUnit P)
    (h : IsGood P (r.H.pairAt (pEmbedAlg p ι x))
      S.P.bC.val ((gl1 (t.pp p ι)).val ^ S.r) (X.pp p ι).valᵀ) :
    IsGood G (r.H.pairAt (pEmbedAlg p ι (x ^ (p : ℕ)))) (r.H.pairAt (pEmbedAlg p ι x))
      (((p : ℕ) : ℂ) ^ S.r) (glDual (X.cr pPhi p ι)).val := by
  obtain ⟨P,rfl⟩ := hu
  have hg := h.map (pPhi p ι).toRingHom
  have hb : S.P.bC.val.map (pPhi p ι).toRingHom = S.P.bC.val := by
    ext i j
    exact map_ratCast (pPhi p ι) (S.P.b.val i j)
  rw [r.H.map_pairAt, he, hb, map_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hx] at hg
  change IsGood _ _ _ _ (glDual (X.pp p ι))⁻¹.val at h
  have hh := (h.gl_inv (inv_mul_cancel₀ (pow_ne_zero _ (gl1 (t.pp p ι)).ne_zero))).mul hg
  rw [← mul_assoc, Units.inv_mul, one_mul, inv_inv, ← inv_pow, ← mul_pow, mult_aux ht] at hh
  rw [RSys.cr, Phi.over_bot, map_mul, Units.val_mul]
  exact hh

theorem Setup.RoutePack.Spots.visible {τ : ℂ} {r : S.Capsule τ} {p₀ : Nat.Primes}
    {g : Setup.RoutePack r p₀} (hs : g.Spots pp t X)
    (ht : ∀ ι, (t.cr pPhi p ι).val () () = (resCard ⊥ ι : ℂ)⁻¹)
    {K : SlopeKit S.base p} {G : Matrix S.indices S.indices (SlopeRing S.base p)}
    (hg : S.IsFrob pp r.e K G) :
    Visible pPhi X r.H.core p := by
  apply Crystal.visible (K := K) (G := G) hg.fixed
  intro ι
  refine ⟨pEmbedAlg p ι, (p : ℕ) ^ S.r, pEmbedAlg_ι p ι, pow_ne_zero _ ?_, ?_⟩
  · exact Nat.cast_ne_zero.mpr p.property.ne_zero
  intro a ha hao
  obtain ⟨x,hxa,hx,hφ⟩ := teich_test_phi ι ha
  have ho : S.On x := by
    rw [← S.on_map_iff (algebraMap _ ℂ_[p]), hx]
    exact (S.base.ordinary_iff_line (algebraMap ℚ _) _).mp
      (hao.map (algebraMap _ ℂ_[p]))
  obtain ⟨b,-,hu,h⟩ := hs p ι x hxa ho
  obtain ⟨G₀,hG₀,he⟩ := hg.teich a ha hao x ho hx
    (g.T.basis (y := S.tracePt x ho) p b)
  refine ⟨x, G₀, hx, hG₀, ?_⟩
  rw [map_pow _ _ S.r, map_natCast]
  exact r.frob_good (ht ι) hφ (he.cloud ι) hu h

theorem Skeleton.measures_coverage {geo : GeoPred} (hs : Skeleton pp geo t)
    (hk : KitClaim) (hf : FrobeniusMatrix pp) (ht : t.CrTate pPhi) :
    Measures geo t (Coverage pPhi) := by
  apply hs.measures
  intro p S r g X _ spot
  have hm : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  unfold Coverage
  filter_upwards [g.layers.good, hm.eventually (hk S.base), hf S.toStage r.e, ht] with q h hk hf ht
  obtain ⟨K⟩ := hk
  obtain ⟨G,hG⟩ := hf K
  exact ⟨h,spot.visible ht hG⟩

end

end OAI.NumberTheory.Transcendence.MumfordTate.M
