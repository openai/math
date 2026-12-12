module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalPrincipal
import OAI.NumberTheory.Transcendence.Shared.SpecCycle


@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

open Function

variable {q : Primes} {π σ : Rep.{0} ℂ (GLq q)} {α β γ δ χ : X q}
    {f : π.Hom' (PS α β)}

abbrev cok (f : π.Hom' (PS α β)) := f.range'.quot

theorem cok_sm (f : π.Hom' (PS α β)) : (cok f).IsSmooth :=
  (ps_smooth α β).quot _

theorem cok_zero (f : π.Hom' (PS α β)) (v) : f.range'.mkQ (f v) = 0 :=
  (f.range'.mkQ_eq_zero _).mpr ((f.mem_range' _).mpr ⟨_,rfl⟩)

theorem cok_n (h : Generic π) (hf : f ≠ 0) :
    ∀ x v, (cok f).ρ (n q x) v = v := by
  apply fixed_of_coin (cok_sm f)
  suffices ∀ z : NCoin (cok f) 1, z = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  have := h.nontrivial_coin
  obtain ⟨x,hx⟩ := exists_ne (0 : NCoin π 1)
  obtain ⟨v,rfl⟩ := coin_surj _ _ x
  have hv : coin _ 1 (f v) ≠ 0 :=
    (coinMap_inj h.smooth (ps_smooth _ _) f (h.irred.injective hf) 1).ne hx |>.trans_eq
      (map_zero _)
  intro z
  obtain ⟨w,rfl⟩ := coin_surj _ _ z
  obtain ⟨w,rfl⟩ := f.range'.mkQ_surjective w
  obtain ⟨c,e⟩ := whitt_multiple hv (coin _ 1 w)
  rw [← coinMap_coin, e, map_smul, coinMap_coin, cok_zero, map_zero, smul_zero]

theorem occ_range_le (h : Generic π) (hf : f ≠ 0)
    (h' : Generic σ) (g : σ.Hom' (PS α β)) : g.range' ≤ f.range' := by
  let t : σ.Hom' (cok f) := f.range'.mkQ.comp' g
  have tz : t = 0 := by
    by_contra hn
    obtain ⟨x,v,hv⟩ := h'.nt
    exact hv (h'.irred.injective hn (by rw [t.map_ρ,cok_n h hf]))
  intro w hw
  obtain ⟨v,rfl⟩ := (g.mem_range' _).mp hw
  exact (f.range'.mkQ_eq_zero _).mp (DFunLike.congr_fun tz v)

theorem Occurs.equiv (h : Generic π) (h' : Generic σ) (p : Occurs π α β)
    (p' : Occurs σ α β) : π.IsEquiv σ := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := p'
  have e := (occ_range_le h hf h' g).antisymm (occ_range_le h' hg h f)
  exact (f.equivRange (h.irred.injective hf)).isEquiv.trans
    (e ▸ (g.equivRange (h'.irred.injective hg)).isEquiv.symm)

theorem ps_of_cok (h : Generic π) (hf : f ≠ 0) (hc : Subsingleton (cok f)) :
    IsPS π α β :=
  (f.ofBijective' ⟨h.irred.injective hf, fun w => (f.mem_range' w).mp
    ((f.range'.mkQ_eq_zero _).mp (hc.allEq ..))⟩).isEquiv

theorem cok_open (hf : f ≠ 0) (x : cok f) :
    ∃ w : PS α β, closedEval α β (j _ w) = 0 ∧ f.range'.mkQ w = x := by
  obtain ⟨w,rfl⟩ := f.range'.mkQ_surjective x
  obtain ⟨v,hv⟩ := psEval_nonzero hf
  refine ⟨w - (psEval _ _ 1 w / psEval _ _ 1 (f v)) • f v, ?_, ?_⟩
  · rw [closedEval_j, map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv, sub_self]
  · rw [map_sub,map_smul,cok_zero,smul_zero,sub_zero]

theorem cok_eq (h : Generic π) (hf : f ≠ 0) {v w : PS α β}
    (e : j _ v = j _ w) : f.range'.mkQ v = f.range'.mkQ w :=
  congrArg (jLift _ f.range'.mkQ.toLinearMap (fun x _ =>
    (f.range'.mkQ.map_ρ _ _).trans (cok_n h hf x _))) e

theorem cok_dim (h : Generic π) (hf : f ≠ 0) [Nontrivial (cok f)] :
    Module.finrank ℂ (cok f) = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : cok f)
  refine finrank_eq_one v hv (fun x => ?_)
  obtain ⟨v,hk,rfl⟩ := cok_open hf v
  obtain ⟨w,hk',rfl⟩ := cok_open hf x
  have hne : j _ v ≠ 0 := fun e => hv (by rw [cok_eq h hf (show j _ v = j _ 0 by rw [e,map_zero]), map_zero])
  obtain ⟨c,e⟩ := closed_multiple hk hk' hne
  exact ⟨c, by rw [← map_smul]; exact cok_eq h hf (by rw [map_smul,e])⟩

theorem cok_d (h : Generic π) (hf : f ≠ 0) (u x) :
    (cok f).ρ (d q u) x = α u • x := by
  obtain ⟨w,hw,rfl⟩ := cok_open hf x
  rw [← f.range'.mkQ.map_ρ, ← map_smul]
  apply cok_eq h hf
  rw [(ps_flag ..).j_d, (ps_flag ..).bot _ hw,add_smul,
    add_sub_cancel_right,map_smul]

theorem cok_character (h : Generic π) (hf : f ≠ 0) (g x) :
    (cok f).ρ g x = α g.det • x := by
  rw [← cok_d h hf, ρ_det_of_n (cok_n h hf) g, ρ_det_of_n (cok_n h hf) (d q _), G2.det_d]

theorem of_cok_nonzero (h : Generic π) (hf : f ≠ 0) [Nontrivial (cok f)] :
    α = ν q * β := by
  obtain ⟨x,hx⟩ := exists_ne (0 : cok f)
  obtain ⟨w,hw,rfl⟩ := cok_open hf x
  refine SmChar.ext fun u => smul_left_injective ℂ hx ?_
  have e := cok_character h hf (a q u) (f.range'.mkQ w)
  rw [G2.det_a] at e
  dsimp only
  rw [← e,← f.range'.mkQ.map_ρ, ← map_smul]
  apply cok_eq h hf
  rw [j_a,(ps_flag ..).bot _ hw,map_smul, SmChar.mul_apply, mul_smul]

theorem Occurs.ps (h : Generic π) (p : Occurs π α β) (hr : α ≠ ν q * β) :
    IsPS π α β := by
  obtain ⟨f,hf⟩ := p
  cases subsingleton_or_nontrivial (cok f)
  · exact ps_of_cok h hf inferInstance
  · exact (hr (of_cok_nonzero h hf)).elim

theorem Occurs.param (h : Generic π) (p : Occurs π α β) : HasParam π α β := by
  by_cases he : α = ν q * β
  · have e : β = α / ν q := by simp [he]
    exact .inr ⟨(e ▸ p : Occurs π α (α / ν q)), e⟩
  · exact .inl (p.ps h he)

theorem IsPS.opposite (h : Generic π) (p : IsPS π α β) : β ≠ ν q * α := by
  intro he
  let v : PS α β := ⟨detCh β,(detCh β).lc,fun b g => by
    rw [map_mul,detCh_apply _ b.val,det_B,map_mul,psChar_apply]
    rw [← SmChar.mul_apply, ← he]⟩
  have hz := (h.congr p).eq_zero_of_n (v := v) (fun x => ps_ext fun g => by
    rw [psEval_ρ]
    change detCh β _ = detCh β _
    rw [map_mul, detCh_apply _ (n q x),G2.det_n,map_one,mul_one])
  exact (detCh β).ne_zero 1 (congrArg (psEval α β 1) hz)

theorem IsPS.symm (h : Generic π) (p : IsPS π α β) : IsPS π β α := by
  have h' := h.congr p
  have := h'.nontrivial
  have pr : IsPS (PS α β) α β := Rep.IsEquiv.refl _
  obtain ⟨x,hx,hn,_⟩ := ps_open α β
  have po := (ps_flag α β).reverse pr.occurs h'.smooth hn hx
  exact Rep.IsEquiv.trans p (po.ps h' (p.opposite h))

theorem IsPS.regular (h : Generic π) (p : IsPS π α β) : α ≠ ν q * β :=
  (p.symm h).opposite h

theorem IsPS.not_st (h : Generic π) (p : IsPS π α β) (χ) : ¬ IsSt π χ := by
  intro p'
  obtain ⟨_,hf⟩ := (p.param.occurs h).flag h
  rcases hf.occurs_unique h p'.occurs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact p.regular h (by simp)
  · exact p.opposite h (by simp)

theorem st_cok (h : Generic π) {f : π.Hom' (PS χ (χ / ν q))} (hf : f ≠ 0) :
    Nontrivial (cok f) := by
  cases subsingleton_or_nontrivial (cok f)
  · exact ((ps_of_cok h hf inferInstance).regular h (by simp)).elim
  · infer_instance

theorem ν_twice (q : Primes) : ν q * ν q ≠ 1 := by
  intro he
  have e := DFunLike.congr_fun he (πq q)
  rw [SmChar.mul_apply, ν_πq, SmChar.one_apply, ← mul_inv, inv_eq_one] at e
  have en : q.val * q.val = 1 := by exact_mod_cast e
  exact q.prop.ne_one (Nat.eq_one_of_mul_eq_one_right en)

theorem Occurs.opposite (h : Generic π) (p : Occurs π α β) : β ≠ ν q * α := by
  by_cases he : α = ν q * β
  · rw [he, ← mul_assoc]
    exact fun hh => ν_twice q (mul_right_cancel (hh.symm.trans (one_mul β).symm))
  · exact (p.ps h he).opposite h

theorem IsSt.no_opposite (h : Generic π) (χ : X q) :
    ¬ Occurs π (χ / ν q) χ :=
  fun p => p.opposite h (by simp)

theorem IsSt.unique (h : Generic π) (p : IsSt π α) (p' : IsSt π β) : α = β := by
  obtain ⟨_,hf⟩ := p.occurs.flag h
  rcases hf.occurs_unique h p'.occurs with eh | ⟨e,e'⟩
  · exact eh.1
  · exact (IsSt.no_opposite h α (show Occurs _ _ _ from by rw [e',e]; exact p'.occurs)).elim

theorem Generic.classify (h : Generic π) :
    (∃ α β, HasParam π α β) ∨ Super π := by
  by_cases p : Super π
  · exact .inr p
  obtain ⟨_,_,po⟩ := exists_occurs p
  exact .inl ⟨_,_,po.param h⟩

theorem Classify.assemblyStep : Classify where
  cases := Generic.classify
  hasParam_not_super h _ _ p := (p.occurs h).not_super
  ps_symm h _ _ p := p.symm h
  ps_regular h _ _ p := p.regular h
  hasParam_unique h _ _ _ _ p p' := by
    obtain ⟨_,hf⟩ := (p.occurs h).flag h
    exact hf.occurs_unique h (p'.occurs h)
  st_unique h _ _ p p' := p.unique h p'
  ps_not_st h _ _ p := p.not_st h
  param_equiv h h' _ _ p p' := (p.occurs h).equiv h h' (p'.occurs h')
  central_exists h := GLq.central_exists h.ai
  hasParam_central h _ _ p := (p.occurs h).central h
  st_central h _ p := p.central h
  generic_twist := Generic.twist
  ps_twist := IsPS.twist
  st_twist := IsSt.twist
  super_twist := Super.twist

theorem ProbeDepth.probe_iff {x y : XI q} {m} (hp : ProbeDepth x y m) (h : Generic π) :
    hp.probe π ≠ ⊥ ↔ HasIner π x y := by
  refine ⟨fun hne => ?_, fun ⟨α,β,p,hx,hy⟩ => hp.probe_of_occurs h.smooth (p.occurs h) hx hy⟩
  rcases h.classify with ⟨α,β,p⟩ | p
  · obtain ⟨_,hf⟩ := (p.occurs h).flag h
    obtain ⟨γ,δ,p',hh⟩ := hp.occurs_of_probe hf (p.occurs h) h.smooth hne
    exact ⟨γ,δ,p'.param h,hh⟩
  · obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact (hn (hp.super h.ai p hv)).elim

open ProbeDepth in
theorem IwahoriInputs.assemblyStep : IwahoriInputs where
  detectable h := by rw [← probe_one]; exact probe_iff _ h
  bound h := by rw [← probe_one]; exact dim_le_two _ h
  st_eval h χ f hf v hv he := by
    rw [← probe_one] at hv
    refine (of_eq 1).j_eq_zero h.smooth hv ?_
    by_contra hn
    exact IsSt.no_opposite h χ ((via_flag h hf).reverse ⟨f,hf⟩ h.smooth hn he)

/-! ### Elliptic traces -/

section Coset

variable {R G : Type*} [Field R] [CharZero R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {P Q S : Rep R G} {H : Subgroup G} (hc : H.IsCO)
include hc

theorem cosetEnd_natural (hp : P.IsSmooth) (hq : Q.IsSmooth) (i : P.Hom' Q) (g) :
    i.fixed H ∘ₗ P.cosetEnd g H = Q.cosetEnd g H ∘ₗ i.fixed H := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change i (P.avg H (P.ρ g v)) = _
  rw [i.map_avg hp hq hc.isCompact, i.map_ρ]
  rfl

theorem cosetTrace_exact (hp : P.IsAdm) (hq : Q.IsAdm) (hs : S.IsAdm)
    {i : P.Hom' Q} {p : Q.Hom' S} (hi : Injective i) (he : Exact i p)
    (hu : Surjective p) (g) :
    Q.cosetTrace g H = P.cosetTrace g H + S.cosetTrace g H := by
  have := hp.finite _ hc.isOpen
  have := hq.finite _ hc.isOpen
  have := hs.finite _ hc.isOpen
  refine SpecCycle.trace_exact (i := i.fixed H)
    (fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e)))
    (p.surjective_fixed hq.smooth hc.isCompact hu) ?_
    (cosetEnd_natural hc hp.smooth hq.smooth i g)
    (cosetEnd_natural hc hq.smooth hs.smooth p g)
  rintro ⟨w,hw⟩
  rw [Subtype.ext_iff]
  change p w = 0 ↔ _
  rw [he w]
  refine ⟨?_, fun ⟨v,e⟩ => ⟨v,congrArg Subtype.val e⟩⟩
  rintro ⟨v,rfl⟩
  exact ⟨⟨v,P.mem_Fixed.mpr fun x hx => hi (by rw [i.map_ρ,Q.mem_Fixed.mp hw x hx])⟩,rfl⟩

theorem cosetTrace_scalar (hp : P.IsAdm) (hd : Module.finrank R P = 1)
    (hfix : P.Fixed H = ⊤) (g : G) (c : R) (he : ∀ v, P.ρ g v = c • v) :
    P.cosetTrace g H = c := by
  have := hp.finite _ hc.isOpen
  have e : P.cosetEnd g H = c • 1 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hall : ∀ w : P, w ∈ P.Fixed H := by rw [hfix]; exact fun _ => Submodule.mem_top
    rw [Rep.coe_cosetEnd, hp.smooth.avg_of_mem hc.isCompact
      (hall _), he]
    rfl
  have d : Module.finrank R (P.Fixed H) = 1 := by rw [hfix,finrank_top,hd]
  rw [Rep.cosetTrace_def,e,map_smul,LinearMap.trace_one,d,Nat.cast_one,smul_eq_mul,mul_one]

end Coset

theorem IsSt.elliptic_trace (h : Generic π) (p : IsSt π χ)
    {H : Subgroup (GLq q)} (hc : H.IsCO)
    (hv : ∀ x : GLq q, x ∈ H → χ x.det = 1)
    {g} (hg : EllipticCoset g H) :
    π.cosetTrace g H = -χ g.det := by
  obtain ⟨f,hf⟩ := p
  have := st_cok h hf
  have hq : (cok f).IsAdm := (ps_adm _ _).quot _
  have ep := cosetTrace_exact hc h.adm (ps_adm _ _) hq (h.irred.injective hf)
    (fun w => (f.range'.mkQ_eq_zero w).trans (f.mem_range' w))
    f.range'.mkQ_surjective g
  have fix : (cok f).Fixed H = ⊤ :=
    eq_top_iff.mpr fun _ _ => (cok f).mem_Fixed.mpr fun x hx => by
      rw [cok_character h hf, hv x hx, one_smul]
  rw [ps_cosetTrace _ _ hc hg, cosetTrace_scalar hc hq (cok_dim h hf) fix g _
    (cok_character h hf g)] at ep
  exact eq_neg_of_add_eq_zero_left ep.symm

theorem EllipticTrace.assemblyStep [Spherical] : EllipticTrace where
  ps {q π α β} hp H hc g hg :=
    calc π.cosetTrace g H
      _ = _ := ((Rep.IsEquiv.symm hp).cosetTrace (ps_smooth α β) hc.isCompact g).symm
      _ = 0 := ps_cosetTrace _ _ hc hg
  st h _ p _ hc hv _ hg := p.elliptic_trace h hc hv hg
  k_dim {q π} h hk := by
    by_cases hg : Generic π
    · exact Spherical.k_dim hg hk
    have hd := finrank_one_of_not_generic h hg
    have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℂ π by rw [hd]; decide)
    have := Submodule.nontrivial_iff_ne_bot.mpr hk
    exact le_antisymm ((Submodule.finrank_le _).trans_eq hd) Module.finrank_pos

/-! ### Inputs for Types and Readout -/

open ProbeDepth

theorem param_test (x y : XI q) :
    ∃ (t : Test ℂ (GLq q)), t.H ≤ K q ∧ t.n = 1 ∧
      (∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        (0 < t.mult π ↔ HasIner π x y)) ∧
      ∀ u : ℚ_[q]ˣ, ∃ Z : MonoidAlgebra ℂ (GLq q),
        ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        ∀ α β, HasParam π α β →
        ∀ (f : t.Hom π) v, π.ρ.asAlgebraHom Z (f v) = (α u + β u) • f v := by
  obtain ⟨m,hp⟩ := exists_probeDepth x y
  refine ⟨Project.test hp.char (co_K0 ..), K0_le q m, rfl,
    fun π h => (Project.mult _ _ h.adm).trans (hp.probe_iff h), fun u => ?_⟩
  obtain ⟨Z,hZ⟩ := hp.realize_scalar u
  refine ⟨Z,fun π h α β p g v => ?_⟩
  obtain ⟨f,hf⟩ := (p.occurs h).flag h
  exact hZ π h.adm α β f hf _ (Project.image_mem _ _ g v)

theorem dia_iff (h : Generic π) (hI : (I q).IsCO) (x y : XT q) :
    0 < (Test.ofChar hI (dia q x y) (dia_lc q x y)).mult π ↔
      HasIner π (tame q x) (tame q y) := by
  have := (of_tame x y).finite_probe h.adm
  rw [Test.mult_ofChar, ← char_tame, ← (of_tame x y).probe_iff h]
  exact Module.finrank_pos_iff.trans Submodule.nontrivial_iff_ne_bot

theorem dia_le_two (h : Generic π) (hI : (I q).IsCO) (x y : XT q) :
    (Test.ofChar hI (dia q x y) (dia_lc q x y)).mult π ≤ 2 := by
  rw [Test.mult_ofChar, ← char_tame]
  exact dim_le_two _ h

theorem upInv_spec (h : Generic π) {α β} (hp : IsPS π α β)
    {m : ℕ} {v : π} (hv : v ∈ π.Fixed (Kp q m)) (hne : v ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (he : upInv q m π v = c • v)
    (u : ℚ_[q]ˣ) {b : ℂ} (hb : π.ρ (d q u) v = b • v) :
    (c = α ((πq q)⁻¹) ∧ b = α u) ∨ (c = β ((πq q)⁻¹) ∧ b = β u) := by
  have p := hp.param.occurs h
  obtain ⟨_,hf⟩ := p.flag h
  exact hf.upInv_spec h.smooth p hv hne hc he u hb

end OAI.NumberTheory.Transcendence.Modularity.GLq
