module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Passage
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport.GammaAdj
import OAI.NumberTheory.Langlands.BZ.TransportClassification
import OAI.NumberTheory.Langlands.LocalChar.Iso

/-! Transport through an isomorphism.
For pair gamma, pad the adjacent formula with trivial lines.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport

open Langlands

open Langlands.BZ Langlands.FiniteRS

/-- Abstract padding. -/
private lemma pad {X : Type*} (r : X → ℕ) (s : X → X) (rs : ∀ x, r (s x) = r x + 1)
    (b : X) (rb : r b = 1)
    (c : X → X → MerUnits) (sym : ∀ x y, c x y = c y x)
    (step : ∀ x y, c (s x) y = c x y * c b y) (bb : c b b = 1)
    (adj : ∀ x y, 0 < r y → r x = r y + 1 → c x y = 1) :
    ∀ x y, 0 < r x → 0 < r y → c x y = 1 := by
  have hit (n : ℕ) : ∃ x, r x = n+1 ∧ c x b = 1 := by
    induction n with
    | zero => exact ⟨_,rb,bb⟩
    | succ n ih =>
      obtain ⟨x,h,g⟩ := ih
      exact ⟨s x, by rw [rs,h], by rw [step,g,bb,mul_one]⟩
  have base y (hy : 0 < r y) : c b y = 1 := by
    obtain ⟨x,h,g⟩ := hit (r y)
    have e := adj (s x) (s y) (by rw [rs]; omega) (by rw [rs,rs,h])
    rw [sym, step, sym b, step,g,bb,mul_one,mul_one, sym y,step,adj x y hy h,one_mul] at e
    exact e
  have more x y (hy : 0 < r y) (h : r x ≤ r y + 1) : c x y = 1 := by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction n generalizing x with
    | zero => exact adj x y hy e.symm
    | succ n ih =>
      rw [← mul_one (c x y), ← base y hy, ← step, ih (s x) (by rw [rs]; omega), base y hy]
  intro x y hx hy
  by_cases h : r x ≤ r y + 1
  · exact more x y hy h
  rw [sym,more y x hx (by omega)]

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]
  [Classification K] [Classification L]

section Gamma

variable [Theory] (e : ContinuousRingEquiv K L)
  {ψ : AddCharacter K} (hψ : ψ ≠ 1)

include hψ

omit [Classification K] in
private lemma gamma_add {x y z : Irr K} (h : z.support = x.support + y.support) (t) :
    pairGamma ψ z t = pairGamma ψ x t * pairGamma ψ y t := by
  rw [Factors.support hψ z,Factors.support hψ x,Factors.support hψ y,h,
    Multiset.map_add,Multiset.prod_add]

lemma gamma [LocalTate] (x y : Irr K) (hx : 0 < x.rank) (hy : 0 < y.rank) :
    pairGamma (ψ.transport e) (x.transport e) (y.transport e) = pairGamma ψ x y := by
  let b : Irr K := .ofChar 1
  have hL : ψ.transport e ≠ 1 := by simpa
  refine div_eq_one.mp (pad Irr.rank (fun z => .ofSupport (z.support + b.support))
    ?_ b rfl (fun π τ => pairGamma (ψ.transport e) (π.transport e) (τ.transport e) /
      pairGamma ψ π τ) ?_ ?_ ?_ ?_ _ _ hx hy)
  · intro z
    rw [← Irr.sum_support_rank, Irr.support_ofSupport,Multiset.map_add,Multiset.sum_add,
      Irr.sum_support_rank,Irr.sum_support_rank]; rfl
  · intro π τ
    rw [Factors.symm hL,Factors.symm hψ]
  · intro π τ
    rw [gamma_add hψ (Irr.support_ofSupport _), ← mul_div_mul_comm]
    congr 1
    apply gamma_add hL
    simp [Irr.support_transport,Irr.support_ofSupport]
  · dsimp only [b]
    rw [div_eq_one, Irr.transport_ofChar, LocalChar.transport_one,
      Theory.ofChar hL, Theory.ofChar hψ,mul_one,mul_one]
    symm
    exact LocalTate.gamma_eq_of_iso e.toRingEquiv e.continuous (fun x => rfl)
      (fun x => by change _ = ψ (e.symm (e x)); simp) hψ
  · intro π τ hn h
    have rs (z : Irr K) : (Irr.ofSupport z.support).rank = z.rank := by
      rw [← Irr.sum_support_rank,Irr.support_ofSupport,Irr.sum_support_rank]
    have su (z : Irr K) : ((Irr.ofSupport z.support).transport e).support =
        (z.transport e).support := by simp [Irr.support_transport,Irr.support_ofSupport]
    rw [div_eq_one, ← pairGamma_congr _ (su π) (su τ),
      ← gamma_adj e hn hψ (Irr.generic_ofSupport _) (Irr.generic_ofSupport _)
        ((rs π).trans h) (rs τ)]
    exact pairGamma_congr _ (Irr.support_ofSupport _) (Irr.support_ofSupport _)

variable [PairTheory]

lemma epsilon [LocalTate] (σ τ : UPCusp K) :
    pairEpsilon (ψ.transport e) (σ.toIrr.transport e) (τ.toIrr.transport e) =
    pairEpsilon ψ σ.toIrr τ.toIrr := by
  have q := e.toRingEquiv.resCard_eq_of_continuous_local e.continuous
  have hl (u v : UPCusp K) :
      pairL (u.toIrr.transport e) (v.toIrr.transport e) = pairL u.toIrr v.toIrr := by
    have hz : uscRoots (u.transport e) (v.transport e) = uscRoots u v := by
      ext a
      simp only [Roots.mem,IsUSCRoot,q,UPCusp.toIrr_transport,
        ← Irr.transport_nu, ← Irr.transport_dual, (Irr.transport_bijective e).injective.eq_iff]
    rw [← UPCusp.toIrr_transport,← UPCusp.toIrr_transport,pairL,pairL,
      PairRoots.usc, PairRoots.usc,hz,q]
  have hd := hl σ.dual τ.dual
  rw [UPCusp.toIrr_dual,UPCusp.toIrr_dual,Irr.transport_dual,Irr.transport_dual] at hd
  rw [pairEpsilon,pairEpsilon,gamma e hψ _ _ σ.pos τ.pos,hd,hl]

end Gamma

variable [LocalReciprocity] (p : Passage K L)

private lemma transport_sc (r : ScRec K) :
    ∃ s : ScRec L, ∀ σ, (s.equiv (σ.transport p.e)).toParam = (r.equiv σ).toParam.comp p.w := by
  obtain ⟨d,hd⟩ := p.uEquiv
  have t := UPCusp.transport_bijective p.e
  let a := Equiv.ofBijective _ t
  let u := a.symm.trans (r.equiv.trans d)
  have eu (σ) : (u (σ.transport p.e)).toParam = (r.equiv σ).toParam.comp p.w := by
    change (d (r.equiv (a.symm (a σ)))).toParam = _
    rw [Equiv.symm_apply_apply,hd]
  refine ⟨⟨u,?_,?_,?_,?_⟩,eu⟩
  · rintro σ
    obtain ⟨τ,rfl⟩ := t.2 σ
    rw [← UDual.dim_toParam, eu, Param.dim_comp, UDual.dim_toParam,r.dim]
    rfl
  · intro σ
    obtain ⟨τ,rfl⟩ := t.2 σ
    rw [← UPCusp.transport_dual, eu, eu,r.dual]
    ext; simp
  · intro σ χ hχ
    obtain ⟨τ,rfl⟩ := t.2 σ
    obtain ⟨η,rfl⟩ := (LocalChar.transport_bijective p.e).2 χ
    rw [LocalChar.transport_isUnitary_iff] at hχ
    rw [← UPCusp.transport_twist _ _ hχ,eu,eu,r.twist _ _ hχ,p.toParam]
    simp
  · intro σ w
    obtain ⟨τ,rfl⟩ := t.2 σ
    rw [eu,UPCusp.toIrr_transport,Irr.central_transport]
    simp [r.det,p.classGeom]

public theorem transport [LocalTate] [PairTheory] [Theory]
    (he : ∀ ψ : AddCharacter K, ψ ≠ 1 → IsWeilEpsilon ψ (weilEpsilon ψ))
    (r : ScRec K) (hr : r.Good) :
    ∃ s : ScRec L, s.Good ∧ ∀ π : Irr K,
      s.extend (π.transport p.e) = (r.extend π).comp (p.w.prodMap (.id _)) := by
  obtain ⟨s,e⟩ := transport_sc p r
  refine ⟨s,?_,fun π => ?_⟩
  · intro φ hφ u v
    obtain ⟨σ,rfl⟩ := (UPCusp.transport_bijective p.e).2 u
    obtain ⟨τ,rfl⟩ := (UPCusp.transport_bijective p.e).2 v
    obtain ⟨ψ,rfl⟩ := (AddCharacter.transport_bijective p.e).2 φ
    have hψ : ψ ≠ 1 := by simpa using hφ
    rw [e,e,← Param.comp_mul,p.epsilon hψ (he _ hψ),
      UPCusp.toIrr_transport, UPCusp.toIrr_transport,epsilon _ hψ,hr _ hψ]
  · unfold ScRec.extend
    rw [Irr.blocks_transport, Param.comp_multiset_sum,Multiset.map_map, Multiset.map_map]
    congr 2
    funext b
    simp only [Function.comp_apply,ScRec.block,Param.block,Param.timeBlock,
      Seg.base_transport, Seg.exp_transport,Seg.ht_transport,e,Param.comp_sp,
      Param.comp_twist _ _ _ (Line.time_map p.f p.cont)]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport
