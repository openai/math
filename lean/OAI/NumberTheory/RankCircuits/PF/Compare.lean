module

public import OAI.NumberTheory.RankCircuits.PF.Characters

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice NumberField Filter Topology

def domestic (S K : Type) [Field K] : Submonoid (Goods S K) where
  carrier := {g | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ ∀ x, IsIntegral ℤ (T x)}
  one_mem' := ⟨Unit, inferInstance, .subsingle .., fun _ => 1,
    Function.ne_iff.mpr ⟨(),one_ne_zero⟩,rfl,fun _ => isIntegral_one⟩
  mul_mem' := by
    rintro _ _ ⟨X,_,L,T,h,rfl,ht⟩ ⟨Y,_,M,U,i,rfl,hu⟩
    exact ⟨_,inferInstance,L.prod M,tmul T U,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero h i,rfl,
      fun x => (ht x.1).mul (hu x.2)⟩

abbrev Domestic (S K : Type) [Field K] := (domestic S K : Type _)

def dpack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) : Domestic S K :=
  ⟨pack L h,_,Fintype.ofFinite _,L,T,h,rfl,ht⟩


lemma domestic_presentation (g : Domestic S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0), ∃ ht,
      g = dpack L h ht := by
  obtain ⟨X,_,L,T,h,e,ht⟩ := g.property
  exact ⟨X,inferInstance,L,T,h,ht,Subtype.ext e⟩

namespace Air
variable (a : Air K)

lemma nz {T : X → K} (h : T ≠ 0) : a.σ ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x,(map_ne_zero a.σ).mpr hx⟩

def embed : Domestic S K →* Goods S a.L :=
  ((Obj.base a.σ).toMonoidHom.comp
    ((goods _ _).subtype.comp (domestic _ _).subtype)).codRestrict (goods ..)
    (fun g => mt (Obj.base_eq_zero _ _).mp g.val.property)

lemma embed_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.embed (dpack L h ht) = pack L (a.nz h) := rfl

end Air

def bulk : Stock (Domestic S K) →ₗ[ℝ] ℝ := bill (fun x => size x.val)

lemma bulk_nn {x : Stock (Domestic S K)} (hx : 0 ≤ x) : 0 ≤ bulk x :=
  bill_nn hx (fun _ => size_nonneg _)

lemma bulk_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    bulk (lot (dpack L h ht)) = fmt X := (bill_lot ..).trans (size_pack L h)


abbrev Temp (P : Market V S) := Set.Icc 0 P.μ

def Market.frozen (P : Market V S) : Temp P := ⟨0,le_rfl,P.μpos.le⟩

def Market.tax (P : Market V S) := 1 + 2*P.m*P.c / (P.μ * log 2)

@[scoped cash_rule rhs] lemma Market.tax_pos (P : Market V S) : 0 < P.tax := by
  cash [P.μpos, P.mpos] unfold [tax]

namespace Air
variable (a : Air K) (k : Temp P)

lemma bulk_eq (x : Stock (Domestic S K)) :
    bill size (ship a.embed x) = bulk x := by
  rw [bill_ship]
  unfold bulk
  congr 2
  funext g
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  exact (size_pack L (a.nz h)).trans (size_pack L h).symm

def session : Session P a.L where
  v := a.v
  na := a.na
  k := k
  knn := k.property.1
  kle := k.property.2
  nat := a.nat
  arch := a.arch
  test := a.test

lemma session_k : (a.session k).k = k := rfl

def Q (x : Stock (Domestic S K)) : ℝ :=
  (a.session k).Q (ship a.embed x)

def height : Stock (Domestic S K) →ₗ[ℝ] ℝ :=
  (bill (a.session k).high).comp (ship a.embed)


lemma height_pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.height k (lot (dpack L h ht)) = (a.session k).ht (a.σ ∘ T) := by
  rw [height,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,Session.high_pack]

def raw (g : Domestic S K) := (a.session k).raw (a.embed g)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (ht) :
    a.raw k (dpack L h ht) = (a.session k).q L (a.σ ∘ T) :=
  (a.session k).raw_pack L (a.nz h)

lemma limit {g : ℕ → Domestic S K} {x} (hg : Rate P g x) :
    Tendsto (fun n => P.ρ n * a.raw k (g n)) P.ultra (𝓝 (a.Q k x)) :=
  (a.session k).limit (hg.map a.embed)

lemma Q_inc {x y : Stock (Domestic S K)} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k.val * a.height k y ≤ a.Q k (x+y) - a.Q k x ∧
      a.Q k (x+y) - a.Q k x ≤ k.val * a.height k y + P.spread * bulk y := by
  unfold Q
  rw [map_add, ← a.bulk_eq]
  exact (a.session k).Q_inc (ship_nn _ hx) (ship_nn _ hy)


variable [NumberField K]

/-- Each warm query inherits a cold answer by character extension.
Interpolate with direct for large precision. -/
lemma raw_upper (g : Domestic S K) :
    a.raw k g ≤ (cold K).raw P.frozen g + k.val *
      ((a.session k).high (a.embed g) + P.tax * size (a.embed g) + 3 * log 2) := by
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  rw [raw_pack,raw_pack,embed_pack,size_pack,Session.high_pack]
  let a₀ := cold K
  let s₀ := a₀.session P.frozen
  let q := s₀.q L (a₀.σ ∘ T)
  have zero : s₀.k = 0 := rfl
  have low : -(P.μ * 3 * log 2) ≤ q := by
    have := (s₀.good L (a₀.nz h)).lower (a₀.nz h)
    cash
  let H := (a.session k).ht (a.σ ∘ T)
  change _ ≤ q + k.val * (H + _ + _)
  refine (a.session k).upper (a.nz h) ?_
  intro A M f hf χ β hχ τ
  by_cases tiny : Tiny (reply f χ (a.σ ∘ T)) τ
  · exact .inl tiny
  have fee : 0 ≤ H + β + τ*log 2 + fmt X := Session.fee (a.nz h) hf hχ tiny

  obtain ⟨ψ,hψ⟩ := extend_character a₀.σ.toAddMonoidHom (χ.comp a.σ.toAddMonoidHom)
    (fun x hx => by rw [(map_eq_zero a₀.σ).mp hx, map_zero])

  rw [session_k]
  let cap := (P.tax - 1) * fmt X + 3 * log 2
  have pos : 0 ≤ k.val := k.property.1
  rcases le_total (τ * log 2) cap with short|long
  · change ∀ x, ψ (a₀.σ x) = χ (a.σ x) at hψ
    have hc := s₀.ask (a₀.nz h) hf (admits_trivial ψ) τ
    rw [show reply f χ (a.σ ∘ T) = reply f ψ (a₀.σ ∘ T) by
      funext; simp [reply,hψ]]
    apply hc.mono
    cash [k.val * (τ * log 2)]
  · have hh : P.m * P.c * bits X ≤ P.μ * (cap - 3*log 2) := by
      apply (mul_le_mul_of_nonneg_left (show (bits X : ℝ) ≤ 2*fmt X/log 2 from
        by cash [bits_le X]) (show 0 ≤ P.m * P.c from by cash [P.mpos])).trans
      cash [P.μpos] unfold [Market.tax]
    apply (Session.direct hf χ _ τ).mono
    cash [k.property.2,P.μ - k.val, τ * log 2 - cap]


lemma Q_upper {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    a.Q k x ≤ (cold K).Q P.frozen x + k.val * (a.height k x + P.tax * bulk x) := by
  obtain ⟨g,hg⟩ := P.realize hx
  have hfmt := ((hg.map a.embed).cost _ size_mul).const_mul P.tax
  rw [a.bulk_eq] at hfmt
  have h := (((hg.map a.embed).cost _ (a.session k).high_mul).add hfmt).add
    (P.ρsmall.mul_const (3*log 2))
  rw [zero_mul, add_zero] at h
  apply le_of_tendsto_of_tendsto' (a.limit k hg)
    (((cold K).limit _ hg).add (h.const_mul k.val))
  intro n
  cash [a.raw_upper k (g n),P.ρpos n]


/-- Raw product inequality. Decompose cold characters with place budgets
chosen to level all the answer costs just below the cold one. -/
lemma raw_product (hk : 0 < k.val) (s : Finset (FinPlace K)) (g : Domestic S K) :
    ∑ _ ∈ spots s, (cold K).raw P.frozen g ≤
      ∑ w ∈ spots s, ((warm w).raw k g +
        (P.fee * bits (spots s) + 1 + k.val * log (gap K))) := by
  let a₀ := cold K
  obtain ⟨X,_,L,T,h,ht,rfl⟩ := domestic_presentation g
  let q (w : Place K) := (warm w).raw k (dpack L h ht)
  let q₀ := (a₀.session P.frozen).q L (a₀.σ ∘ T)
  let d := P.fee * bits (spots s)
  rw [raw_pack]
  change ∑ _ ∈ _, q₀ ≤ ∑ w ∈ _, (q w + (d + 1 + _))
  let β w := (q₀ - d - 1 - q w) / k.val
  have eq w : q w + k.val * β w = q₀ - d - 1 := by cash

  suffices lo : ∑ w ∈ spots s, β w < ∑ _ ∈ spots s, log (gap K) by
    have better : ∑ w ∈ spots s, k.val * β w ≤ ∑ _ ∈ spots s, k.val * log (gap K) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_le_mul_iff_right₀ hk]
      exact lo.le
    simp_rw [← add_assoc]
    rw [Finset.sum_add_distrib]
    apply (add_le_add (le_refl _) better).trans'
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ => by cash [eq w]


  by_contra! hi
  suffices q₀ ≤ q₀ - 1 from by cash
  apply (a₀.session P.frozen).upper (a₀.nz h)
  intro A M f hf χ b _
  obtain ⟨ψ,hψ,sum⟩ := decompose s β hi
    ((χ.comp a₀.σ.toAddMonoidHom).comp (algebraMap (𝓞 K) K).toAddMonoidHom)
  have warm_q (w : spots s) : P.Quote M (reply f (ψ w) ((warm w.val).σ ∘ T)) (q₀ - d - 1) := by
    rw [← eq w.val]; dsimp only [q]; rw [raw_pack]
    exact ((warm w.val).session k).ask ((warm w.val).nz h) hf (hψ w w.property)
  apply (Market.quote_sum (card_le_bits _) warm_q).adjust
  · intro y
    simp only [reply,Function.comp_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.smul_sum]
    have hh := sum ⟨_,ht x⟩
    rw [← Finset.sum_attach] at hh
    exact congrArg _ hh.symm
  · rw [show (a₀.session P.frozen).k = 0 from rfl]
    cash


lemma Q_product (hk : 0 < k.val) (s : Finset (FinPlace K))
    {x : Stock (Domestic S K)} (hx : 0 ≤ x) :
    ∑ _ ∈ spots s, (cold K).Q P.frozen x ≤ ∑ w ∈ spots s, (warm w).Q k x := by
  obtain ⟨g,hg⟩ := P.realize hx
  let C := P.fee * bits (spots s) + 1 + k.val * log (gap K)
  have h (w : Place K) :
      Tendsto (fun n => P.ρ n * ((warm w).raw k (g n) + C))
        P.ultra (𝓝 ((warm w).Q k x)) := by
    simpa only [zero_mul, add_zero, mul_add] using
      ((warm w).limit k hg).add (P.ρsmall.mul_const C)
  apply le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun _ _ => (cold K).limit _ hg))
    (tendsto_finsetSum _ (fun w _ => h w))
  intro n
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (raw_product k hk s _) (P.ρpos n).le

end Air
end OAI.NumberTheory.RankCircuits.PF
