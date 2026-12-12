module

public import OAI.NumberTheory.Transcendence.TensorRate.ExactProfile
public import OAI.NumberTheory.Transcendence.TensorRate.BaseChange
public import OAI.NumberTheory.Transcendence.TensorRate.Placement
public import OAI.NumberTheory.Transcendence.TensorRate.Patch
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import OAI.NumberTheory.Transcendence.TensorRate.Recession

/-!
# Profile correspondence

Builds closely on Tensor.Flat.Profile (sharp direct-sum rule),
TensorPrice (profile associated to a price), etc.
Compare OAI.NumberTheory.Transcendence.Schanuel.Cube.Base.profile (TensorPrice to conic profile,
given plane geometry and minimality). Here also the reverse
direction, and matching all exacts.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor Flat
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

/-- Exponential rates criterion. -/
structure ProfileLaws (f : Obj K Plane → ℝ) (w : Finset Plane → ℝ) : Prop where
  zero : f 0 = 0
  pos {x} : x ≠ 0 → 0 < f x
  mul (x y) : f (x*y) = f x * f y
  res {x y} : x.Res y → f y ≤ f x
  pair (a b) : w {a,b} = dist a b
  scale (s : Finset Plane) : 2 ≤ s.card → 0 < w s
  direct {J X : Type} [Fintype J] [Finite X] [Nonempty X]
    (s : Finset Plane) (hs : 2 ≤ s.card)
    (L : Layout Plane X) (hL : L.supp ⊆ s)
    (t : J → X → K) (ht : ∀ a ∈ s, Reads L t a) :
    SoftEq (w s) (f (Raw.of L (∑ j, t j)).obj) (fun j => f (Raw.of L (t j)).obj)

section

variable {f : Obj K Plane → ℝ} {w : Finset Plane → ℝ}

lemma ProfileLaws.nn (h : ProfileLaws f w) (x) : 0 ≤ f x := by
  by_cases hx : x = 0
  · rw [hx,h.zero]
  exact (h.pos hx).le

lemma ProfileLaws.one (h : ProfileLaws f w) : f 1 = 1 :=
  mul_left_cancel₀ (h.pos one_ne_zero).ne' (by rw [← h.mul,one_mul,mul_one])

lemma ProfileLaws.settings [WidthScale] (h : ProfileLaws f w) (s : Finset Plane) :
    Scaled (fun x => Real.logb 2 (f (Obj.map (Subtype.val : s → Plane) x))) ∧
      (2 ≤ s.card → Real.logb 2 (f (Raw.label K (Subtype.val : s → Plane) (Fin 2)).obj) =
        w s) := by
  let i : s → Plane := Subtype.val
  by_cases hs : 2 ≤ s.card
  · have hz := h.scale s hs
    have : Nontrivial (↥s) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
    let g (x : Obj K s) := f (Obj.map i x) ^ (w s)⁻¹
    have hp : IsPoint g := {
      nonneg := fun x => Real.rpow_nonneg (h.nn _) _
      zero := by simp [g,h.zero,Real.zero_rpow (inv_pos.mpr hz).ne']
      one := by simp [g,h.one]
      mul := fun x y => by simp only [g,map_mul,h.mul, Real.mul_rpow (h.nn _) (h.nn _)]
      res := fun e => Real.rpow_le_rpow (h.nn _) (h.res (e.map i)) (by positivity)
      direct := by
        intro J X _ _ L t hr
        cases isEmpty_or_nonempty X
        · have (u : X → K) : (Raw.of L u).obj = 0 :=
            Raw.obj_zero.mpr (Subsingleton.elim _ _)
          simp [this,g,h.zero,Real.zero_rpow (inv_pos.mpr hz).ne']
        have hsupp : (L.map i).supp ⊆ s := by
          rw [Layout.supp_map]
          rintro _ ⟨a,_,rfl⟩
          exact a.property
        have hr' : ∀ a ∈ s, Reads (L.map i) t a := fun a ha _ _ _ _ hm hn he =>
          hr ⟨a,ha⟩ _ _ _ _ hm hn (he ⟨a,ha⟩ rfl)
        have d := h.direct s hs _ hsupp t hr'
        rw [SoftEq, ite_eq_left hz] at d
        exact d
    }
    have log (x) : Real.logb 2 (f (Obj.map i x)) = w s * Real.logb 2 (g x) := by
      by_cases hx : x = 0
      · simp [hx,h.zero,hp.zero]
      have hp : 0 < f (Obj.map i x) := h.pos (by simpa)
      unfold g
      rw [Real.logb_rpow_eq_mul_logb_of_pos hp, mul_inv_cancel_left₀ hz.ne']
    refine ⟨Or.inr ⟨⟨g,hp⟩, _, hz, log⟩, fun _ => ?_⟩
    have := log (Raw.label K id (Fin 2)).obj
    rw [← Raw.map_obj, Raw.map_label, Function.comp_id] at this
    exact this.trans (WidthScale.of_point ⟨g,hp⟩ hz.le).2
  · refine ⟨Or.inl fun x => ?_, fun e => (hs e).elim⟩
    have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_coe]; omega)
    by_cases hx : x = 0
    · simp [hx,h.zero]
    have e := le_antisymm (h.res ((res_lone one_ne_zero x).map i))
      (h.res ((res_lone hx 1).map i))
    change Real.logb 2 (f (Obj.map i x)) = 0
    rw [e,map_one,h.one,Real.logb_one]

lemma ProfileLaws.rates [WidthScale] [Placements] (h : ProfileLaws f w) :
    ∃ p : Rates K Plane, p.d = dist ∧ ∀ x, p x = Real.logb 2 (f x) := by
  let p : Rates K Plane := ⟨fun x => Real.logb 2 (f x), fun s => (h.settings s).1⟩
  refine ⟨p, ?_, fun _ => rfl⟩
  funext a b
  have hr := Placements.rules p
  by_cases he : a = b
  · rw [he,hr.d_self, dist_self]
  let s : Finset Plane := {a,b}
  rw [← hr.width_pair, ← h.pair]
  have e : Set.range (cond · a b) = Set.range (Subtype.val : s → Plane) := by
    ext x
    simp [s, eq_comm, or_comm]
  refine Eq.trans (le_antisymm (hr.width_mono _ _ e.subset)
    (hr.width_mono _ _ e.symm.subset)) ((h.settings s).2 (by simp [s,he]))

end

lemma width_pos_pair (s : Finset Plane) (hs : 2 ≤ s.card) : 0 < Flat.width s := by
  obtain ⟨a,ha,b,hb,he⟩ := Finset.one_lt_card.mp hs
  have hp : 0 < Flat.width {a,b} := by rw [Flat.Cap.width_pair]; exact dist_pos.mpr he
  exact hp.trans_le (OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.width_mono (Finset.insert_nonempty ..)
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))

lemma Exact.cal {H : Obj K Plane → ℝ} (h : Exact H) :
    ProfileLaws (expPrice H) Flat.width where
  zero := by simp [expPrice]
  pos := fun hx => by simp [expPrice,hx,Real.exp_pos]
  mul x y := by
    by_cases hx : x = 0
    · simp [expPrice,hx]
    by_cases hy : y = 0
    · simp [expPrice,hy]
    simp [expPrice,hx,hy,h.mul hx hy,Real.exp_add]
  res {x y} e := by
    by_cases hy : y = 0
    · simp [expPrice,hy]
      split <;> positivity
    simpa [expPrice,hy,e.ne hy] using h.res e hy
  pair := Flat.Cap.width_pair
  scale := width_pos_pair
  direct s hs := h.direct s (Finset.card_pos.mp (by omega))

public theorem ExactProfile.of_prerequisites [WidthScale] [Placements] (flat : FlatLaw) :
    ExactProfile := by
  intro K _ H
  constructor
  · intro h
    obtain ⟨p, hd, hp⟩ := h.cal.rates
    have hp' (x) : p x = H x / Real.log 2 := by
      by_cases hx : x = 0
      · simp [hp,expPrice,hx,h.zero]
      rw [hp, expPrice, ite_eq_right hx, Real.logb, Real.log_exp]
    refine ⟨p, hd, fun r hr x => ?_, fun x => (eq_div_iff
      (Real.log_pos (by norm_num)).ne').mp (hp' x)⟩
    rw [hp',hp',h.cone r hr x,mul_div_assoc]
  · rintro ⟨p, hd, hc, hm⟩
    obtain ⟨F, _, σ, _, _, q, h⟩ := p.big
    have hc' (x) : expPrice H x = p.ρ x := by
      simp [expPrice, Rates.ρ, ← hm,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]
    constructor
    · rw [← hm, ← h,map_zero]
      simp
    · intro x y e hy
      rw [← hm, ← hm, ← h, ← h]
      exact mul_le_mul_of_nonneg_right (q.res (e.base σ)) (Real.log_nonneg (by norm_num))
    · intro r hr x
      rw [← hm, hc r hr, mul_assoc,hm]
    · intro x y hx hy
      rw [← hm, ← hm, ← hm, ← h, ← h, ← h,map_mul,q.mul (by simpa) (by simpa), add_mul]
    · intro J X _ _ s hs L hL t ht
      have := hs.to_subtype
      have e : p.width (Subtype.val : s → Plane) = W s := by
        simpa [Function.comp_def] using flat p (Set.univ : Set Plane) (convex_univ) Subtype.val
          (fun _ _ => by rw [hd]; rfl) (fun a : s => ⟨a.1,trivial⟩)
      simp only [hc', show Flat.width s = W s from rfl, ← e]
      exact (Placements.rules p).direct Subtype.val L
        (fun a ha => ⟨⟨a,hL ha⟩,rfl⟩) t (fun a => ht a a.property)

namespace Evaluate

-- Compare ThermalPrice.Cold chip_ind.
lemma rep (x : Obj K Plane) :
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X)
      (L : Layout Plane X) (t : X → K), x = (Raw.of L t).obj := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  cases isEmpty_or_nonempty r.X
  · rw [Raw.obj_zero.mpr (Subsingleton.elim _ _)]
    exact ⟨Unit,inferInstance,inferInstance,.subsingle ..,0,(Raw.obj_zero.mpr rfl).symm⟩
  · exact ⟨_,_,‹Nonempty r.X›,r.lay,r.val,rfl⟩

lemma quoted (v : Profile) (hv : v.Tight) :
    ∃ f : Obj ℂ Plane → ℝ, ProfileLaws f v.overhead ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        f (Raw.of L t).obj = v.ρ L t := by
  choose A fin ne M m e using fun (x : Obj ℂ Plane) => rep x
  let f : Obj ℂ Plane → ℝ := fun x => v.ρ (M x) (m x)
  have eq {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
      f (Raw.of L t).obj = v.ρ L t := by
    let x := (Raw.of L t).obj
    have e₁ : (Raw.of L t).obj.Res (Raw.of (M x) (m x)).obj := by
      rw [← e]
    have e₂ : (Raw.of (M x) (m x)).obj.Res (Raw.of L t).obj := by
      rw [← e]
    exact le_antisymm (v.mono (Obj.res_obj.mp e₁)) (v.mono (Obj.res_obj.mp e₂))
  refine ⟨f, { zero := ?_
               pos := ?_
               mul := ?_
               res := ?_
               pair := hv
               scale := fun _ => hv.pos
               direct := ?_ }, eq⟩
  · let L : Layout Plane Unit := .subsingle ..
    simpa [Raw.obj_zero.mpr (show (Raw.of L (0 : Unit → ℂ)).val = 0 from rfl),
      v.zero] using eq L 0
  · intro x hx
    exact zero_lt_one.trans_le (v.one_le _ (Raw.obj_ne.mp ((e x) ▸ hx)))
  · intro x y
    rw [e x,e y,eq,eq]
    exact (eq _ _).trans (v.mul ..)
  · intro x y h
    have g : (Raw.of (M x) (m x)).obj.Res (Raw.of (M y) (m y)).obj := by
      rwa [← e, ← e]
    exact v.mono (Obj.res_obj.mp g)
  · intro J X _ _ _ s hs L hL t ht
    simp only [SoftEq, ite_eq_left (hv.pos hs), eq]
    exact v.direct (fun a ha _ _ _ _ he hi hj => ht a ha _ _ _ _ hi hj he)
      (Finset.card_pos.mp (by omega)) hL (hv.pos hs)

def Tracks (v : Profile) (p : Price ℂ Plane) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
    p.ρ (Raw.of L t).obj = v.ρ L t

lemma priced [WidthScale] [Placements] [PriceCorrespondence] (v : Profile) (hv : v.Tight) :
    ∃ p : Price ℂ Plane, p.d = dist ∧ Tracks v p := by
  obtain ⟨f,h,g⟩ := quoted v hv
  obtain ⟨q,d,hq⟩ := h.rates
  let p : Price ℂ Plane := ⟨_, PriceCorrespondence.price (WidthScale.notNF ℂ) q⟩
  have this (x) : p.ρ x = f x := by
    by_cases hx : x = 0
    · simp [hx,h.zero]
    rw [Price.ρ_of _ hx]
    change (2:ℝ) ^ q x = _
    rw [hq, Real.rpow_logb (by norm_num) (by norm_num) (h.pos hx)]
  exact ⟨p,d,fun L t => (this _).trans (g L t)⟩

variable {p : Price ℂ Plane} {v : Profile}

/- Compare/adapt Cube.Plane. -/
lemma Tracks.log (h : Tracks v p)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
    v.log L t = p (Raw.of L t).obj := by
  rw [Profile.log, ← h, Full.log]

lemma Tracks.nats (h : Tracks v p) (σ : K →+* ℂ)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K) :
    p (Obj.base σ (Raw.of L t).obj) * Real.log 2 = Real.log (v.ρ L (σ ∘ t)) := by
  rw [OAI.NumberTheory.Transcendence.PeriodRelations.Score.logρ_eq, h.log]; rfl

lemma profiled (p : Price ℂ Plane) (hd : p.d = dist) :
    ∃ v : Profile, v.Tight ∧ Tracks v p := by
  obtain ⟨v,g⟩ := TensorPrice.profile p
  have h : Tracks v p := fun L t => (g L t).symm
  refine ⟨v, ?_, h⟩
  intro a b
  rw [← hd]
  have e := h.log (Layout.wire a b (Fin 2)) (wire _ ℂ)
  rw [Profile.log, v.wire_eq, Real.logb_rpow (by norm_num) (by norm_num),
    show bits (Fin 2) = 1 by norm_num [bits], mul_one] at e
  exact e

-- Semitrivial decomposition, as in the comment on Score.Conic.
lemma Tracks.cone (h : Tracks v p) (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) :
    ConeRates (p : Obj ℂ Plane → ℝ) := by
  have le {r : ℝ} (hr : 0 < r) (x) : p (Obj.map (r • ·) x) ≤ r * p x := by
    obtain ⟨X,_,_,L,t,rfl⟩ := rep x
    have a := hc L t id id hr.le (le_refl 0)
    simp only [id_eq, zero_smul, add_zero, Layout.map_id, zero_mul, h.log] at a
    exact a
  intro r hr x
  refine le_antisymm (le hr x) ((le_inv_mul_iff₀ hr).mp ?_)
  have e := le (inv_pos.mpr hr) (Obj.map (r • ·) x)
  simpa [Obj.map_map, show (r⁻¹ • ·) ∘ (r • ·) = (id : Plane → Plane) from
    funext fun _ => inv_smul_smul₀ hr.ne' _, Obj.map_id] using e

lemma Tracks.conic [PriceHull] (h : Tracks v p) (hd : p.d = dist)
    (hc : ConeRates (p : Obj ℂ Plane → ℝ)) :
    OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v := by
  intro S X _ _ L t f g a b ha hb
  rw [h.log,h.log,h.log]
  let x := (Raw.of L t).obj
  have d (j : S → Plane) {r : ℝ} (hr : 0 ≤ r) :
      p (Obj.map (fun i => r • j i) x) = r * p (Obj.map j x) := by
    rcases hr.eq_or_lt with e|hr
    · simp [← e,p.colocate]
    rw [← hc r hr, Obj.map_map]; rfl
  have e := Expand.convex hd x (fun i => a • f i) (fun i => b • g i)
    (t := 1/2) ⟨by norm_num,by norm_num⟩
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,d f ha,d g hb,← mul_add] at e
  simp only [← smul_add] at e
  rw [d _ (by norm_num)] at e
  exact le_of_mul_le_mul_left e (show (0:ℝ) < 1/2 by norm_num)

open Filter Topology

lemma extension [WidthScale] [Recession] (σ : K →+* ℂ)
    (r : Rates K Plane) (hd : r.d = dist)
    (hc : ConeRates (r : Obj K Plane → ℝ)) :
    ∃ q : Price ℂ Plane, q.d = dist ∧ ConeRates (q : Obj ℂ Plane → ℝ) ∧
      ∀ x, q (Obj.base σ x) = r x := by
  obtain ⟨p,ph⟩ := r.2.lift σ (WidthScale.notNF ℂ)
  have pd : p.d = dist := by rw [← hd]; funext a b; exact ph.d a b
  obtain ⟨q,qd,qc,_,lim⟩ := Recession.up p pd
  refine ⟨q,qd,qc,fun x => tendsto_nhds_unique (lim _) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Obj.map_base,ph,hc _ ht,mul_div_cancel_left₀ _ ht.ne']

end Evaluate
open Evaluate

public theorem ProfileSpan.of_prerequisites [WidthScale] [PriceCorrespondence] [Placements]
    [Recession] [PriceHull] (meaning : ExactProfile) : ProfileSpan where
  price := priced
  profile := profiled
  restrict {K} _ σ v hv hc := by
    obtain ⟨p,pd,t⟩ := priced v hv
    let r : Rates K Plane := ⟨_, (PriceCorrespondence.rates p).base σ⟩
    refine ⟨(fun x => r x * Real.log 2),
      (meaning _).mpr ⟨r,?_,?_,fun _ => rfl⟩, fun L u => t.nats σ L u⟩
    · rw [← pd]
      have lift : PriceLift σ (r : Obj K Plane → ℝ) p := fun _ => rfl
      funext a b; exact (lift.d a b).symm
    · intro d hd x
      change p (Obj.base _ _) = _
      rw [← Obj.map_base,t.cone hc d hd]
  extend σ H h := by
    obtain ⟨r,hd,hc,hm⟩ := (meaning H).mp h
    obtain ⟨p,pd,pc,ph⟩ := extension σ r hd hc
    obtain ⟨v,hv,t⟩ := profiled p pd
    refine ⟨v,hv,t.conic pd pc,?_⟩
    intro X _ _ L u
    rw [← hm, ← ph, t.nats]
  nats p hd hc := (meaning _).mpr ⟨⟨_,PriceCorrespondence.rates p⟩,hd,hc,fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.TensorRate
