module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.LiteralDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr

/-! Reading the comparison on native rational vector spaces. -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Matrix Groups Groups.RSys Arith.Local Deep

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {K L : IntermediateField ℚ ℂ}
variable {X : Sys K n} {Y : Sys K m} {ℓ : Nat.Primes} {M : MHS n}

lemma rho_map (h : X.Etale) (ℓ σ) :
    (X.rhoAdic ℓ σ).val.map (stdEmb ℓ) = (X.rho ℓ σ).val :=
  congrArg Units.val (h.map_rhoAdic ℓ σ)

lemma rat_comp {R : Type} [CommRing R] (i : R →+* ℂ) (j : ℚ →+* R) :
    i.comp j = algebraMap ℚ ℂ := Subsingleton.elim ..

lemma commute (hx : X.Etale) (hy : Y.Etale) (B : Matrix m n ℚ) (σ) :
    B.map (algebraMap ℚ ℚ_[ℓ]) * (X.rhoAdic ℓ σ).val =
        (Y.rhoAdic ℓ σ).val * B.map (algebraMap ℚ ℚ_[ℓ]) ↔
      B.map (algebraMap ℚ ℂ) * (X.rho ℓ σ).val =
        (Y.rho ℓ σ).val * B.map (algebraMap ℚ ℂ) := by
  rw [← (Matrix.map_injective (stdEmb ℓ).injective).eq_iff,
    Matrix.map_mul, Matrix.map_mul, Matrix.map_map, rho_map hx, rho_map hy,
    ← RingHom.coe_comp, rat_comp]

variable [NumberField K]

lemma pad_comp (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    (pEmbed p ι).comp (toBD K ι) = algebraMap K ℂ :=
  RingHom.ext (pEmbed_toBD K ι)

local notation "vc" => vecMap (algebraMap ℚ ℂ)

lemma invariant (hx : X.IsDeRham) (v)
    (hv : M.IsHodge (vc v))
    (hd : IsRationalPoint K (X.P.val *ᵥ vc v))
    (hp : ∀ p ι, (X.pp p ι).val *ᵥ vc v = X.P.val *ᵥ vc v)
    (he : ∀ ℓ σ, (X.rho ℓ σ).val *ᵥ vc v = vc v) :
    LiteralInvariant X M v where
  hodge := hv
  fixed ℓ σ := by
    dsimp only
    apply vecMap_injective (stdEmb ℓ)
    rw [vecMap_mulVec, vecMap_vecMap, rat_comp, rho_map hx.etale, he]
  periods := by
    obtain ⟨w, hw⟩ := isRationalPoint_vec_iff.mp hd
    refine ⟨w, hw.symm, fun p ι => ?_⟩
    apply vecMap_injective (pEmbed p ι)
    rw [vecMap_mulVec, vecMap_vecMap, rat_comp, hx.ppD_val, hp,
      vecMap_vecMap, pad_comp, hw]

lemma sub (ha : AdequacyTheorem) (hx : X.IsDeRham) {B}
    (h : X.IsSub (vecSpan (algebraMap ℚ ℂ) B)) :
    ∃ D, X.RealizationSubspace B D := by
  obtain ⟨B', D, h', e⟩ := (ha.sub hx _).mp h
  exact ⟨D, vecSpan_injective _ e ▸ h'⟩

set_option backward.isDefEq.respectTransparency false in
lemma tests (ha : AdequacyTheorem) (hx : X.IsDeRham)
    (hc : X.ComparisonResults) (hm : X.HasMHS RI.hod M) :
    LiteralTests X M where
  hodge_iff v := by
    rw [(hc.vectors hm _).algebraic (isRationalPoint_vecMap _), isRationalPoint_vec_iff]
    exact exists_congr fun _ => eq_comm
  sub_iff B := by
    rw [(hc.subspaces hm _).algebraic (definedOver_vecSpan _), definedOver_iff_exists_vecSpan]
    exact exists_congr fun _ => eq_comm
  endo_iff B := by
    rw [(hc.endomorphisms hm _).algebraic (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩),
      isRationalPoint_matrix_iff_range]
    exact exists_congr fun _ => eq_comm
  endo_open B ℓ := by
    simp only [commute hx.etale hx.etale]
    exact (hc.endomorphisms hm _).open_subgroup
      (isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩) _
  vector_orbit v ℓ := by
    rw [← Set.finite_image_iff (vecMap_injective (stdEmb ℓ)).injOn, ← Set.range_comp]
    simp only [Function.comp_def, vecMap_mulVec, vecMap_vecMap, rho_map hx.etale]
    rw [rat_comp]
    exact (hc.vectors hm _).finite_orbit (isRationalPoint_vecMap _) _
  subspace_orbit B ℓ := by
    rw [← Set.finite_image_iff (vecSpan_injective (stdEmb ℓ)).injOn, ← Set.range_comp]
    simp only [Function.comp_def, vecSpan_map, vecSpan_vecSpan, rat_comp, rho_map hx.etale]
    exact (hc.subspaces hm _).finite_orbit (definedOver_vecSpan _) _
  stable B ℓ h := sub ha hx ((hc.subspaces hm _).stable (definedOver_vecSpan _) ℓ fun σ => by
    have hs := (matStable_vecSpan_iff (stdEmb ℓ) _ _).mpr (h σ)
    rwa [rho_map hx.etale, vecSpan_vecSpan, rat_comp] at hs)
  stable_complex B h :=
    sub ha hx ((hc.subspaces hm _).stable (definedOver_vecSpan _) ⟨2, Nat.prime_two⟩
      fun σ => h _ (X.rho_mem_group _ σ))
  extension := by
    have := hc.components.numberField
    have hx' := hx.base X.le_componentField
    refine ⟨_, this, X.le_componentField, fun v hv => ?_, fun B hb =>
      sub ha hx' ((hc.subspaces hm _).descends hb)⟩
    have ht := hc.vectors hm (vc v)
    exact invariant hx' v hv (ht.over hv) (ht.pp hv)
      (fun ℓ σ => ht.fixed hv ℓ _ σ.property)
  invariant v hv := by
    have he ℓ σ := hv _ (X.rho_mem_group ℓ σ)
    have hr := isRationalPoint_vecMap v
    have ht := hc.vectors hm (vc v)
    have hh : M.IsHodge (vc v) := by
      rw [ht.finite_orbit hr ⟨2, Nat.prime_two⟩]
      simp only [he, Set.range_const]
      exact Set.finite_singleton _
    have hi := isInvariant_iff_group.mpr ⟨hr, hv⟩
    exact invariant hx v hh hi.rat_dR (ht.pp hh) he

section
variable (p : Nat.Primes) (ι : qbar →+* Qpbar p) (σ : GalC)

lemma pad_lift : ∃ j : qbar →+* BD p,
    (pEmbed p (ι.comp (galCRes σ).toRingHom)).comp j = algebraMap qbar ℂ ∧
    (pEmbed p ι).comp j = σ.toRingHom.comp (algebraMap qbar ℂ) := by
  refine ⟨(algebraMap (Qpbar p) (BD p)).comp (ι.comp (galCRes σ).toRingHom),
    RingHom.ext fun x => pEmbed_alg _ _ _, RingHom.ext fun x =>
      (pEmbed_alg _ ι _).trans (galCRes_coe σ x)⟩

end

section
variable [NumberField L] {σ : GalC} {N : MHS n} {Z : Sys L n}
variable {c : Nat.Primes → GL n ℂ}

lemma transport (ha : X.Absolute σ Z c)
    (hx : X.IsDeRham) (hz : Z.IsDeRham)
    (hcx : X.ComparisonResults) (hcz : Z.ComparisonResults)
    (hm : X.HasMHS RI.hod M) (hn : Z.HasMHS RI.hod N)
    {t : (ℓ : Nat.Primes) → GL n ℚ_[ℓ]}
    (ht : ∀ ℓ : Nat.Primes, (t ℓ).val.map (stdEmb ℓ) = (c ℓ).val) :
    LiteralTransport σ X Z M N t where
  vector v hv := by
    obtain ⟨w, hw, hd, he⟩ := ha.vector hm hn _ hv
    obtain ⟨w, rfl⟩ := isRationalPoint_vec_iff.mp hw.1
    refine ⟨w, hw, hd.symm, fun ℓ => ?_, fun p ι => ?_⟩
    · apply vecMap_injective (stdEmb ℓ)
      rw [vecMap_mulVec, vecMap_vecMap, vecMap_vecMap, rat_comp, ht, he]
    obtain ⟨d, ed⟩ := isRationalPoint_vec_iff.mp
      (((hcx.vectors hm _).algebraic (isRationalPoint_vecMap _)).mp hv)
    obtain ⟨j, hi, hk⟩ := pad_lift p ι σ
    trans vecMap j d
    · apply vecMap_injective (pEmbed p ι)
      rw [vecMap_mulVec, vecMap_vecMap, rat_comp, hz.ppD_val,
        (hcz.vectors hn _).pp hw, vecMap_vecMap, hk, ← vecMap_vecMap, ed]
      exact hd.symm
    · symm
      apply vecMap_injective (pEmbed p (ι.comp (galCRes σ).toRingHom))
      rw [vecMap_mulVec, vecMap_vecMap, rat_comp, hx.ppD_val,
        (hcx.vectors hm _).pp hv, vecMap_vecMap, hi, ed]
  subspace U hv := by
    obtain ⟨V, hw, hd, he⟩ := ha.subspace hm hn _ hv
    have hd' : Z.dRSub V = vecSpan σ.toRingHom (X.dRSub (vecSpan (algebraMap ℚ ℂ) U)) := by
      rw [vecSpan_eq_twistSub]
      exact SetLike.coe_injective hd.symm
    obtain ⟨V, rfl⟩ := definedOver_iff_exists_vecSpan.mp hw.1
    refine ⟨V, hw, hd', fun ℓ => ?_, fun p ι => ?_⟩
    · apply vecSpan_injective (stdEmb ℓ)
      rw [vecSpan_map, vecSpan_vecSpan, vecSpan_vecSpan, rat_comp, ht, he]
    obtain ⟨D, ed⟩ := definedOver_iff_exists_vecSpan.mp
      (((hcx.subspaces hm _).algebraic (definedOver_vecSpan _)).mp hv)
    obtain ⟨j, hi, hk⟩ := pad_lift p ι σ
    trans vecSpan j D
    · apply vecSpan_injective (pEmbed p ι)
      rw [vecSpan_map, vecSpan_vecSpan, rat_comp, hz.ppD_val,
        (hcz.subspaces hn _).pp hw, vecSpan_vecSpan, hk, ← vecSpan_vecSpan, ed, hd']
    · symm
      apply vecSpan_injective (pEmbed p (ι.comp (galCRes σ).toRingHom))
      rw [vecSpan_map, vecSpan_vecSpan, rat_comp, hx.ppD_val,
        (hcx.subspaces hm _).pp hv, vecSpan_vecSpan, hi, ed]

end

lemma map_mulVec' {n m R S : Type} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix m n R) (x : n → R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec A x)

lemma square (hx : X.IsDeRham) (hy : Y.IsDeRham)
    (p : Nat.Primes) (ι)
    (cx : X.InverseCrystalline p ι) (cy : Y.InverseCrystalline p ι)
    (hs : Fixes (pPhi.over K p ι) K)
    {B : Matrix m n ℚ} {D : Matrix m n K}
    (h : X.IsHom Y (B.map (algebraMap ℚ ℂ)))
    (hd : X.RealizationHom Y B D) :
    FrobeniusSquare X Y B D p ι := by
  have hl :
      (D.map (toLocal K ι)).map (localEmb K ι) = X.dR Y (B.map (algebraMap ℚ ℂ)) := by
    have e : localEmb K ι ∘ toLocal K ι = algebraMap K ℂ := funext (localEmb_alg _ _)
    rw [Matrix.map_map, e]
    exact ((dR_eq_iff _ _).mpr hd.arch).symm
  constructor
  · intro hu x
    have eu : crEmbed p ι ∘ BC.scalar hu = localEmb K ι := funext (crEmbed_scalar hu)
    apply (crEmbed_inj p ι).comp_left
    beta_reduce
    rw [map_mulVec', map_mulVec', map_mulVec', cy.pci_emb, cx.pci_emb,
      Matrix.map_map, ← RingHom.coe_comp, rat_comp,
      ← Function.comp_assoc, ← Function.comp_assoc, eu, map_mulVec', hl,
      mulVec_mulVec, mulVec_mulVec, msq_inv (h.pp_comm p ι)]
  · intro x
    let φ : (BC p) →+* (BC p) := BC.φ.toRingHom
    have e : φ.comp (algebraMap ℚ _) = algebraMap ℚ _ := Subsingleton.elim ..
    change φ ∘ _ = _
    rw [map_mulVec', Matrix.map_map, ← RingHom.coe_comp, e]
    rfl
  · apply Matrix.map_injective (localEmb K ι).injective
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, hl, cx.crLocal_emb hx, cy.crLocal_emb hy,
      h.cr_comm pPhi p ι hs]

public theorem literalResults {geo t} (hg : Final geo t) (ha : AdequacyTheorem) :
    LiteralResults geo where
  tests X hx _ hm := tests ha (hg.deRham X hx) (hg.comparison X hx) hm
  transport X Y _ hs _ h _ _ hx hy := by
    obtain ⟨a, b, he⟩ := (hg.absolute hs).spec h
    choose t e using he.adic
    exact ⟨t, e, transport he (hg.deRham _ a) (hg.deRham _ b)
      (hg.comparison _ a) (hg.comparison _ b) hx hy
      (fun ℓ => congrArg Units.val (e ℓ))⟩
  intertwiner {K} _ _ _ _ _ _ _ X Y hx hy B ℓ h := by
    have dx := hg.deRham X hx
    have dy := hg.deRham Y hy
    have hs := hg.comparison (X.sum Y) ((hg.tens _).sum hx hy)
    have hf : X.IsHom Y (B.map (algebraMap ℚ ℂ)) :=
      (hs.isHom_iff_et ℓ).mpr ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩,
        fun σ => (commute dx.etale dy.etale B σ).mp (h σ)⟩
    obtain ⟨B', D, hd, e⟩ := (ha.hom dx dy _).mp hf
    obtain rfl := Matrix.map_injective (algebraMap ℚ ℂ).injective e
    refine ⟨D, hd, ?_⟩
    filter_upwards [hg.crystalline X hx, hg.crystalline Y hy, hg.valid K] with p cx cy hs ι
    exact square dx dy p ι (cx ι).inverse (cy ι).inverse (hs ι) hf hd

end OAI.NumberTheory.Transcendence.MumfordTate.G
