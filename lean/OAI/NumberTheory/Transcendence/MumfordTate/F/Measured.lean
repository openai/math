module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Sensor
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Coverage
import OAI.NumberTheory.Transcendence.MumfordTate.F.Contradiction
import OAI.NumberTheory.Transcendence.MumfordTate.F.Agreement
import OAI.NumberTheory.Transcendence.MumfordTate.F.Unram
import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Base
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Trace agreement via measured spaces

Put together the two-step obstruction and label arithmetic, on actual
systems. We can work over number fields on a subquotient of a system
measured over ℚ. Tate twists are harmless.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Matrix Groups Filter Arith.Local

/-- Two local facts needed. -/
@[expose] public def LocalFacts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p),
    (∃ σ, IsGeoFrobK K ι σ) ∧ resDeg K ι ≤ Module.finrank ℚ K

variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]
variable {K : IntermediateField ℚ ℂ}

private lemma rational_span {m k : Type} [Field k] [Algebra k ℂ] [Fintype m]
    {i : Matrix T m ℂ} {b : Matrix r m ℂ} {c : Matrix r r ℂ}
    (hi : IsRationalPoint k i) (hb : IsRationalPoint k b) (hc : IsRationalPoint k c)
    (hi' : Function.Injective i.mulVec) (hb' : Function.Surjective b.mulVec) :
    ∃ R : Frame T r k, R.arch.c = c ∧ R.arch.Span i b := by
  obtain ⟨i,rfl⟩ := isRationalPoint_matrix_iff_range.mp hi
  obtain ⟨b,rfl⟩ := isRationalPoint_matrix_iff_range.mp hb
  obtain ⟨c,rfl⟩ := isRationalPoint_matrix_iff_range.mp hc
  obtain ⟨R,rfl,h⟩ := Frame.exists_frame ((i.injective_mulVec_map_iff _).mp hi')
    ((b.surjective_mulVec_map_iff _).mp hb') c
  exact ⟨R,rfl,h.base _⟩

variable {X : Sys K r} {C : Matrix r r ℂ} {φ : Phi}

private lemma get_frames {Y : Sys K T}
    (hx : X.Subquotient Y) (hC : X.IsHom X C) (φ : Phi) :
    ∃ (R : Frame T r ℚ) (S : Frame T r K),
      R.arch.c = C ∧ S.arch.c = X.dR X C ∧ R.arch.Passes S.arch Y.P X.P ∧
      (∀ ℓ σ, R.arch.Passes R.arch (Y.rho ℓ σ) (X.rho ℓ σ)) ∧
      (∀ p ι, Fixes (φ.over K p ι) K →
        S.arch.Passes S.arch (Y.cr φ p ι) (X.cr φ p ι)) := by
  obtain ⟨_,Z,i,b,hi,hi',hb,hb'⟩ := hx
  obtain ⟨R,er,hr⟩ := rational_span hi.rat hb.rat hC.rat hi' hb'
  obtain ⟨S,es,hs⟩ := rational_span hi.rat_dR hb.rat_dR hC.rat_dR
    ((Z.minj_dR Y).mpr hi') ((Z.msurj_dR X).mpr hb')
  refine ⟨R,S,er,es,
    hr.passes hs _ (Z.dR_comm Y i).symm (Z.dR_comm X b).symm ?_,
    fun ℓ σ => hr.passes hr _ (hi.rho_comm ℓ σ).symm (hb.rho_comm ℓ σ).symm ?_,
    fun p ι h => hs.passes hs _ (hi.cr_comm _ _ _ h).symm (hb.cr_comm _ _ _ h).symm ?_⟩
  · rw [er, es, X.dR_comm]
  · rw [er, hC.rho_comm]
  · rw [es, hC.cr_comm _ _ _ h]

variable {Y : Sys ⊥ T} {ρ : GQ →* GL T ZHat} {F : Type} [Fintype F] [DecidableEq F]
variable {c : L.Core T F} {p ℓ : Nat.Primes} {ι : qbar →+* PadicAlgCl p}

local notation "gm" => GeneralLinearGroup.map

private lemma local_action (hr : M.Realizes Y c ρ) (σ : GK K) (ℓ) :
    gm (stdEmb ℓ.val) (loc ℓ (ρ σ.val)) = (Y.base bot_le).rho ℓ σ := by
  rw [Y.base_rho, hr.rho]; rfl

private lemma local_action_pow [NumberField K] (hr : M.Realizes Y c ρ) (hu : Y.GoodEtaleAt p)
    (hℓ : ℓ ≠ p) {g : GQp p} (hg : IsGeoFrob g p) {σ} (hσ : IsGeoFrobK K ι σ) :
    gm (stdEmb ℓ.val) (loc ℓ (ρ (resQ ι g) ^ resDeg K ι)) =
      (Y.base bot_le).rho ℓ σ := by
  rw [← map_pow]
  change realize ρ ℓ _ = _
  rw [Y.base_rho, hr.rho]
  change realize ρ ℓ (resQ ι g ^ _) = realize ρ ℓ σ.val
  obtain ⟨a,hg',e⟩ := hσ
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← e, ← map_pow, ← map_inv, ← map_mul]
  have hi := (hg.pow (resDeg K ι)).inv_mul_mem_inertia ((resCard_eq_pow K ι) ▸ hg'.2)
  have h := hu ℓ hℓ ι _ hi ⟨_, by simp⟩ (resQ_apply ι _)
  rw [hr.rho] at h
  exact h

private lemma specialize_compare [NumberField K]
    (hr : M.Realizes Y c ρ) (hu : Y.GoodEtaleAt p) (hx : X.Etale)
    {g : GQp p} (hg : IsGeoFrob g p)
    {R : Frame T r ℚ} {S : Frame T r K} {D s H : ℕ} (h : R.Ready K D s H)
    (hc : R.arch.Passes S.arch Y.P X.P)
    (het : ∀ σ, R.arch.Passes R.arch ((Y.base bot_le).rho ℓ σ) (X.rho ℓ σ))
    {A : GL T (PadicAlgCl p)} {j : PadicAlgCl p →+* ℂ} (hj : ∀ x, j (ι x) = x)
    {U : GL r ℂ} (hA : S.arch.Passes S.arch (gm j A ^ resDeg K ι) U)
    (hd : ∀ α, (S.arch.c * U.val).charpoly.IsRoot α →
      IsIntegral ℚ α ∧ (minpoly ℚ α).natDegree ≤ D)
    (hp : ProtocolBound s (resDeg K ι) H Y.P ρ ((Frame.cp p).comp ι)
      (gm (Frame.cp p) A) (resQ ι g))
    (hℓ : ℓ ≠ p) {σ} (hσ : IsGeoFrobK K ι σ) (τ : GalC) :
    (U.val * S.arch.c).charpoly =
      ((X.rho ℓ σ).val * R.arch.c).charpoly.map τ.toRingHom := by
  have e : (R.pad ℓ).base (stdEmb ℓ.val) = R.arch := by
    rw [Frame.pad, Frame.base_base]
    exact congrArg R.base (Subsingleton.elim ..)
  have pass (W) (a : GK K) (hw : gm (stdEmb ℓ.val) W = (Y.base bot_le).rho ℓ a) :
      (R.pad ℓ).Passes (R.pad ℓ) W (X.rhoAdic ℓ a) := by
    apply Frame.passes_of_base (stdEmb ℓ.val)
    rw [e, hw, hx.map_rhoAdic]
    exact het _
  rewrite [charpoly_mul_comm, Frame.compare h hc hj hA hd hp hℓ
    (fun b hb => ⟨_,pass _ ⟨b,hb⟩ (local_action hr (K := K) ⟨b,hb⟩ _)⟩)
    (pass _ σ (local_action_pow hr hu hℓ hg hσ)) (τ.toRingHom.comp (stdEmb ℓ.val))]
  rewrite [← Polynomial.map_map, ← charpoly_map, Matrix.map_mul]
  rewrite [← hx.map_rhoAdic, ← e, Frame.base_c, charpoly_mul_comm]
  rfl

private lemma agrees_measured (hl : LocalFacts) (sen : Sensor)
    [NumberField K] [Nonempty T]
    (hr : M.Realizes Y c ρ)
    (hv : ∀ᶠ p : Nat.Primes in cofinite, GoodLevels c ρ p ∧ Visible φ Y c p)
    (hφ : φ.Valid) (hfix : Y.CrFixed φ) (hd : Y.CrBoundedDeg φ)
    (hx : X.Subquotient (Y.base bot_le)) (he : X.Etale) :
    Agrees φ X := by
  intro C hC
  obtain ⟨R,S,ec,ecd,hc,het,hcr⟩ := get_frames hx hC φ
  have hu := goodEtale_of_realizes hr (hv.mono fun _ h => h.1)
  obtain ⟨D,hD⟩ := hd
  obtain ⟨s,H,ready⟩ := Frame.exists_ready R K
    (Fintype.card r * (D+1)^Module.finrank ℚ K)
  have protocol :
      ∀ᶠ p : Nat.Primes in cofinite, ∀ f ∈ Finset.Ioc 0 (Module.finrank ℚ K),
        GoodLevels c ρ p → ∀ κ : qbar →+* ℂ_[p],
        ∀ A, CrystalGauge c A → ∀ g, MatchesFrob κ g →
          ProtocolBound s f H Y.P ρ κ A g := by
    rw [hr.period, eventually_all_finset]
    intro f hf
    have hp := sen T F c ρ hr.levels s f H ready.pos (Finset.mem_Ioc.mp hf).1 ready.two
    filter_upwards [tendsto_primes.eventually hp] with p h
    exact h
  filter_upwards [hv, hφ K, hfix, hu, hD, protocol] with p cov val fix un deg hpro ι ℓ hℓ σ hσ τ
  obtain ⟨A,j,hj,hA,hgauge⟩ := cov.2 ι
  obtain ⟨_,g,hg,-⟩ := (hl ⊥ p ι).1
  rw [isGeoFrobAt_bot] at hg
  have hm : MatchesFrob ((Frame.cp p).comp ι) (resQ ι g) :=
    ⟨g,hg,fun x => by simp [Frame.cp]⟩
  have fp := resDeg_pos K ι
  have fd := (hl K p ι).2
  have hp := hpro (resDeg K ι) (Finset.mem_Ioc.mpr ⟨fp,fd⟩) cov.1 _ _ hgauge _ hm
  have ha := hcr p ι (val ι)
  rw [Y.base_cr _ _ _ _ (fix ι), resDeg_bot, Nat.div_one] at ha
  rewrite [← ecd, ← ec]
  refine specialize_compare hr un he hg ready hc (het ℓ) hj ?_ ?_ hp hℓ hσ τ
  · rewrite [hA]; exact ha
  intro α hx
  obtain ⟨hi,hd⟩ := Frame.Passes.degree_root hc fp ha (deg ι) hx
  exact ⟨hi, hd.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ D) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos D) fd)))⟩

variable {geo : GeoPred} {t : Sys ⊥ Unit}

private lemma agrees_twisted (hl : LocalFacts) (sen : Sensor)
    (hg : G.Geometry geo t φ) (hm : M.Measures geo t (Coverage φ))
    [NumberField K] (hx : geo K X) :
    ∀ᶠ d : ℕ in atTop, Agrees φ (X.lineTwist ((t.linePow d).base bot_le)) := by
  obtain ⟨_,Z,hZ,hX⟩ := hg.descend hx
  apply (hm ⟨2,Nat.prime_two⟩ Z hZ).mono
  rintro d ⟨T,F,_,_,_,_,Y,c,ρ,hy,hr,hv,hsub⟩
  have hs : (X.lineTwist ((t.linePow d).base bot_le)).Subquotient (Y.base bot_le) := by
    apply (hX.lineTwist _).trans
    rw [← Z.base_lineTwist]
    exact hsub.base bot_le
  rcases isEmpty_or_nonempty T with he|he
  · have : IsEmpty r := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
      (hs.card_le.trans (Fintype.card_eq_zero_iff.mpr he).le))
    intro C _
    refine Eventually.of_forall fun _ _ _ _ _ _ _ => ?_
    rewrite [← charpoly_map]; exact congrArg Matrix.charpoly (Subsingleton.elim ..)
  exact agrees_measured hl sen hr hv hg.valid (hg.crFixed _ hy) (hg.crBoundedDeg _ hy)
    hs (hg.etale _ ((hg.tens K).subquotient (hg.base hy bot_le) hs))

public theorem Theorem.assemblyStep : LocalFacts → Sensor → Theorem := by
  intro hl sen geo t φ hg hm
  constructor
  · apply goodEtale_of_measures hg.toGeoClosed (t := t)
    exact hm.mono (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.mono fun _ hp => hp.1)
  intro K _ _ _ _ X hx
  obtain ⟨d,ha,ht⟩ := ((agrees_twisted hl sen hg hm hx).and
    (agrees_twisted hl sen hg hm (hg.tens K).unit)).exists
  rw [RSys.unit_lineTwist] at ht
  exact (ha.untwist ht).traceAgreement (fun p ι => (hl K p ι).1)

end OAI.NumberTheory.Transcendence.MumfordTate.F
