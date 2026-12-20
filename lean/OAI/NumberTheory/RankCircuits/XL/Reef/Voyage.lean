module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Strand
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Degree

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

open FieldChart

private lemma closure {x : X} (hx : x ∉ Set.range constX) :
    IsAlgClosure (baseOf x) Ω := by
  have : Algebra.IsAlgebraic (baseOf x) X := by
    refine ⟨fun z => ?_⟩
    obtain ⟨n,hn,hz⟩ := full_cover z
    obtain ⟨_,hd⟩ := degree x hx n hn
    obtain ⟨f,hf,_,he⟩ := hd z hz
    exact ⟨f,hf,he⟩
  exact ⟨inferInstance,Algebra.IsAlgebraic.trans _ X _⟩

private lemma move {x y : X} (hx : x ∉ Set.range constX) (hy : y ∉ Set.range constX) :
    ∃ s : Ω →ₐ[ℂ] Ω, s (liftX x) = liftX y := by
  let f := RatFunc.algEquivOfTranscendental x (fun h => hx (const_of_alg h))
  let g := RatFunc.algEquivOfTranscendental y (fun h => hy (const_of_alg h))
  let e := f.symm.trans g
  have := closure hx
  have := closure hy
  let s := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have h (z : baseOf x) : s (algebraMap (baseOf x) Ω z) = algebraMap (baseOf y) Ω (e z) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv z
  have hc (z) : s (algebraMap ℂ Ω z) = algebraMap ℂ Ω z := by
    rw [IsScalarTower.algebraMap_apply ℂ (baseOf x) Ω z,h,e.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (baseOf y) Ω z).symm.trans
      (IsScalarTower.algebraMap_apply ℂ (baseOf x) Ω z)
  refine ⟨{ s.toRingHom with commutes' := hc }, ?_⟩
  have hv := h (f RatFunc.X)
  rw [show e (f RatFunc.X) = g RatFunc.X from congrArg g (f.symm_apply_apply _)] at hv
  change s (liftX (f RatFunc.X)) = liftX (g RatFunc.X) at hv
  unfold f g at hv
  rw [RatFunc.algEquivOfTranscendental_X, RatFunc.algEquivOfTranscendental_X] at hv
  exact hv

private lemma follows {Q R : Fleet p k (peak P)} (hn : peak P ≠ 0)
    (s : Ω →+* Ω) (hs : s Q.val.x = R.val.x) :
    s (liftX P.x) = liftX P.x := by
  have ne (Z : Fleet p k (peak P)) : Z.val ≠ 0 :=
    fun h => hn (by rw [← Z.prop,h,smul_zero])
  have hx : (Pt.act s Q.val).x = R.val.x := by rw [Pt.x_act,hs]
  suffices he : (Pt.act s (peak P)).x = (peak P).x by simpa only [peak,Pt.x_act] using he
  rw [show Pt.act s (peak P) = _ from ((congrArg _ Q.prop).symm.trans (map_nsmul ..))]
  rcases (Pt.x_eq_iff (by simpa using ne Q) (ne R)).mp hx with h | h
  · rw [h,R.prop]
  · rw [h,smul_neg,R.prop,Pt.x_neg]

private lemma conj (hx : P.x ∉ Set.range constX) (hn : peak P ≠ 0)
    (z : Fleet p k (peak P) → X) (hz : ∀ Q, liftX (z Q) = Q.val.x)
    (Q R : Fleet p k (peak P)) :
    ∃ s : Ω →ₐ[↥(baseOf P.x)] Ω, s Q.val.x = R.val.x := by
  have hz' (S) : z S ∉ Set.range constX := by
    rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := North.of_gal_fixed ℂ (x := liftX P.x) (fun g =>
      follows (Q := S) (R := S) hn (g : Ω →+* Ω) (by
        rw [← hz,← hw]
        exact g.commutes w))
    exact hx ⟨a,liftX.injective ha⟩
  obtain ⟨s,hs⟩ := move (hz' Q) (hz' R)
  rw [hz,hz] at hs
  let i := IsScalarTower.toAlgHom ℂ (baseOf P.x) Ω
  have he : s.comp i = i := IntermediateField.algHom_ext_of_eq_adjoin ℂ rfl (by
    rintro _ rfl
    exact follows (Q := Q) (R := R) hn s.toRingHom hs)
  exact ⟨{ s with commutes' := DFunLike.congr_fun he },hs⟩

variable [E.IsElliptic] [Geometry]

private lemma double_peak (hx : P.x ∉ Set.range constX) :
    2 • peak P ≠ 0 := by
  intro h
  obtain ⟨A,_,ha⟩ := (Geometry.fibrous (spread E ℂ)).reflect (Geometry.fibrous _)
    (NeZero.ne 2) (Pt.act (algebraMap ℂ Ω)) (Pt.act_injective _) (Q := 0) (h.trans (map_zero _).symm)
  exact hx ⟨A.x,liftX.injective (by
    have he := congrArg Pt.x ha
    simp only [peak,Pt.x_act] at he
    exact he)⟩

open Polynomial hiding X

variable {W : GRep p}

lemma strand_nonzero (r : Realization E W) (hx : P.x ∉ Set.range constX) (hp : Home N P)
    (hN : 0 < N)
    (hd : ∀ k x, Horiz (full N) (p.val^k) x → (∃ y, y^(p.val^k) = x) →
      ∃ y ∈ full N, y^(p.val^k) = x) :
    ∃ k v, strand r P k v ≠ 0 := by
  classical
  by_contra! hh
  have h2 := double_peak hx
  have hn : peak P ≠ 0 := fun h => h2 (by rw [h,smul_zero])
  obtain ⟨D,hD⟩ := FieldChart.degree P.x hx N hN
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt D p.prop.one_lt
  choose z hz hz' using strand_capture r hp (hd k) (hh k)
  obtain ⟨Q⟩ := fleet_nonempty p k (peak P)
  obtain ⟨f,hf,hle,he⟩ := hD _ (hz Q)
  have hr (R : Fleet p k (peak P)) : R.val.x ∈ f.rootSet Ω := by
    obtain ⟨s,hs⟩ := conj hx hn z hz' Q R
    refine mem_rootSet.mpr ⟨hf,?_⟩
    rw [← hs,aeval_algHom_apply,← hz',aeval_algebraMap_apply,he,map_zero,map_zero]
  have ne (S : Fleet p k (peak P)) : S.val ≠ 0 :=
    fun h => hn (by rw [← S.prop,h,smul_zero])
  have le : Nat.card (Fleet p k (peak P)) ≤ Nat.card (f.rootSet Ω) := by
    refine Nat.card_le_card_of_injective (fun R => ⟨_,hr R⟩) (fun R S h => ?_)
    rcases (Pt.x_eq_iff (ne R) (ne S)).mp (congrArg Subtype.val h) with ha | hb
    · exact Subtype.ext ha
    · have he : peak P = -peak P :=
        R.prop.symm.trans (by rw [hb,smul_neg,S.prop])
      exact (h2 (by rw [two_smul ℕ]; exact add_eq_zero_iff_eq_neg.mpr he)).elim
  rw [Fleet,Geometry.fibrous _ _ (NeZero.ne _), Nat.card_coe_set_eq] at le
  exact (not_le_of_gt hk) (((Nat.le_self_pow (by decide) _).trans le).trans
    ((f.ncard_rootSet_le Ω).trans hle))
