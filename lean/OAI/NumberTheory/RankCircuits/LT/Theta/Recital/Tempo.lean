module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Core
public import OAI.NumberTheory.RankCircuits.LT.Holo.Halo
public import OAI.NumberTheory.RankCircuits.LT.Base.Tight
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)


/-- Norm matches δ up to a principal idèle. -/
def Hit (δ : (Ade K)ˣ) (h : (Ade L)ˣ) :=
  t.NAU h / δ ∈ Ade.diagU.range

lemma hit_prin (a : Kˣ) : t.Hit (Ade.diagU a) 1 := by
  rw [Hit,map_one,one_div]
  exact ⟨a⁻¹,map_inv ..⟩

lemma hit_norm (h : (Ade L)ˣ) : t.Hit (t.NAU h) h := by
  rw [Hit,div_self']
  exact Subgroup.one_mem _

def circle : Subgroup (Ade L)ˣ := Ade.diagU.range.comap t.NAU

lemma diag_circle (b : Lˣ) : Ade.diagU b ∈ t.circle :=
  ⟨t.NU b, Units.ext (Ade.normMap_diag t.i b).symm⟩

abbrev host : Lˣ →* t.circle := Ade.diagU.codRestrict t.circle (t.diag_circle)

lemma hit_circle (u : t.circle) : t.Hit 1 u := by
  rw [Hit,div_one]
  exact u.property

lemma closed_circle : IsClosed (t.circle : Set (Ade L)ˣ) := by
  have hc : IsClosed (Set.range (Ade.diagU (K:=K))) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨s,k,n⟩ := exists_compact_mem_nhds x
    have fin := (Ade.finite_diagU k).image Ade.diagU
    rw [Set.image_preimage_eq_inter_range] at fin
    filter_upwards [n,fin.isClosed.isOpen_compl.mem_nhds (x:=x) (fun e => hx e.2)]
      with y hy h using fun m => h ⟨hy,m⟩
  exact hc.preimage (Units.continuous_map (Ade.continuous_normMap t.i))

instance : LocallyCompactSpace t.circle := (t.closed_circle).locallyCompactSpace

def Round (f : t.circle → ℂ) : Prop :=
  ∀ x b, f (x * t.host b) = f x

@[no_expose] def beat : Amp t.circle := Classical.epsilon fun A => A.Halo t.Round

variable {t} {δ ε : (Ade K)ˣ} {h k : (Ade L)ˣ}

lemma Hit.mul (a : t.Hit δ h) (b : t.Hit ε k) : t.Hit (δ * ε) (h * k) := by
  rw [Hit,map_mul,← div_mul_div_comm]
  exact Subgroup.mul_mem _ a b

lemma Hit.inv (a : t.Hit δ h) : t.Hit δ⁻¹ h⁻¹ := by
  rw [Hit,map_inv,show (t.NAU h)⁻¹ / δ⁻¹ = (t.NAU h / δ)⁻¹ by simp [div_eq_mul_inv,mul_comm]]
  exact Subgroup.inv_mem _ a

lemma Hit.mass (a : t.Hit δ h) : Ade.mass h = Ade.mass δ := by
  obtain ⟨x,hx⟩ := a
  have e := Ade.mass_diag x
  rw [hx,Ade.mass_div] at e
  rw [← Ade.normMap_mass t.i]
  exact (div_eq_one_iff_eq (Ade.mass_pos δ).ne').mp e

lemma Hit.right (a : t.Hit δ h) (u : t.circle) : t.Hit δ (h*u.val) := by
  simpa only [mul_one] using a.mul (t.hit_circle u)

lemma Hit.together (a : t.Hit δ h) (b : t.Hit δ k) : ∃ u : t.circle, k = h*u.val := by
  have := a.inv.mul b
  rw [inv_mul_cancel, Hit, div_one] at this
  exact ⟨⟨_,this⟩,(mul_inv_cancel_left h k).symm⟩

lemma Hit.exists_mul_iff (a : t.Hit ε k) (δ : (Ade K)ˣ) :
    (∃ h, t.Hit (δ * ε) h) ↔ (∃ h, t.Hit δ h) := by
  constructor
  · rintro ⟨h,b⟩
    have := b.mul a.inv
    rw [mul_inv_cancel_right] at this
    exact ⟨_,this⟩
  rintro ⟨h,b⟩
  exact ⟨_,b.mul a⟩

variable (t)

lemma halo : t.beat.Halo t.Round := by
  apply Classical.epsilon_spec (p:=fun A : Amp t.circle => A.Halo t.Round)
  obtain ⟨s,c,e⟩ := Ade.cocompactU L one_pos 1
  have k := t.closed_circle.isClosedEmbedding_subtypeVal.isCompact_preimage c
  refine Amp.exists_halo _ k fun x => ?_
  obtain ⟨b,p⟩ := e x ((t.hit_circle x).mass.symm ▸ (by simp))
  refine ⟨x * t.host b,p, fun f h z => ?_⟩
  rw [← mul_assoc,h]

lemma lift_hits {S : Set (Ade K)ˣ} (kS : IsCompact S) :
    ∃ T : Set (Ade L)ˣ, IsCompact T ∧
      ∀ δ ∈ S, (∃ h, t.Hit δ h) → ∃ h ∈ T, t.Hit δ h := by
  have k := kS.insert (1 : (Ade K)ˣ)
  have n : (insert 1 S).Nonempty := Set.insert_nonempty _ _
  obtain ⟨a,-,l⟩ := k.exists_isMinOn n Ade.continuous_mass.continuousOn
  obtain ⟨b,-,u⟩ := k.exists_isMaxOn n Ade.continuous_mass.continuousOn
  obtain ⟨T,kT,e⟩ := Ade.cocompactU L (Ade.mass_pos a) (Ade.mass b)
  refine ⟨_,kT,?_⟩
  rintro δ d ⟨h,m⟩
  obtain ⟨c,g⟩ := e h (by rw [m.mass]; exact ⟨l (Or.inr d),u (Or.inr d)⟩)
  exact ⟨_,g,m.right (t.host c)⟩

@[no_expose] def pickup (δ : (Ade K)ˣ) (f : (Ade L)ˣ → ℂ) : ℂ :=
  if m : ∃ h, t.Hit δ h then
    t.beat (fun u => f (m.choose * u.val))
  else 0

lemma pickup_miss (ne : ¬ ∃ h, t.Hit δ h) (f : (Ade L)ˣ → ℂ) :
    t.pickup δ f = 0 := dite_eq_right ne

lemma pickup_hit {f : (Ade L)ˣ → ℂ} (c : Continuous f)
    (inv : ∀ h b, f (h * Ade.diagU b) = f h) (m : t.Hit δ h) :
    t.pickup δ f = t.beat (fun u => f (h * u.val)) := by
  have e : ∃ h, t.Hit δ h := ⟨_,m⟩
  obtain ⟨v,hv⟩ := m.together e.choose_spec
  rw [pickup,dite_eq_left e,hv]
  simp only [mul_assoc]
  apply t.halo.shift (f:=fun u => f (h * u.val))
  · exact c.comp (continuous_const.mul continuous_subtype_val)
  intro u b
  change f (h * (u.val * Ade.diagU b)) = _
  rw [← mul_assoc,inv]

lemma continuous_pickup [CFT.Global] {X : Type} [TopologicalSpace X]
    {f : X → (Ade L)ˣ → ℂ} {vol : X → (Ade K)ˣ}
    (cf : Continuous (Function.uncurry f))
    (inv : ∀ x h b, f x (h * Ade.diagU b) = f x h)
    (cv : Continuous vol) :
    Continuous (fun x => t.pickup (vol x) (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have localLift (U : Set (Ade L)ˣ) (n : U ∈ 𝓝 1) :
      ∀ᶠ y in 𝓝 x, ∃ v ∈ U, vol y = vol x * t.NAU v := by
    have h : Tendsto (fun y => (vol x)⁻¹ * vol y) (𝓝 x) (𝓝 (t.NAU 1)) := by
      simpa using (show Continuous (fun y => (vol x)⁻¹ * vol y) from continuous_const.mul cv).tendsto x
    filter_upwards [h ((CFT.Global.isOpenMap t.toFlight).image_mem_nhds n)]
    rintro y ⟨v,hv,e⟩
    exact ⟨v,hv,by rw [e,mul_inv_cancel_left]⟩
  intro S hS
  change S ∈ 𝓝 (t.pickup (vol x) (f x)) at hS
  change ∀ᶠ y in 𝓝 x, t.pickup (vol y) (f y) ∈ S
  by_cases m : ∃ h, t.Hit (vol x) h
  swap
  · rw [t.pickup_miss m] at hS
    filter_upwards [localLift _ univ_mem]
    rintro y ⟨v,-,e⟩
    rw [e, t.pickup_miss (mt ((t.hit_norm v).exists_mul_iff (vol x)).mp m)]
    exact mem_of_mem_nhds hS
  obtain ⟨h,m⟩ := m
  have form y v (e : vol y = vol x * t.NAU v) :
      t.pickup (vol y) (f y) = t.beat (fun u => f y (h * v * u.val)) :=
    t.pickup_hit (cf.comp (continuous_const.prodMk continuous_id')) (inv y)
      (e.symm ▸ m.mul (t.hit_norm v))
  have c : Continuous (fun p : X × (Ade L)ˣ => t.beat (fun u => f p.1 (h * p.2 * u.val))) :=
    t.beat.continuous (cf.comp
      (show Continuous (fun q : (X × (Ade L)ˣ) × t.circle =>
        (q.1.1, h * q.1.2 * q.2.val)) by fun_prop))
  rw [form x 1 (by simp)] at hS
  have n := (c.tendsto (x,1)) hS
  rw [nhds_prod_eq] at n
  obtain ⟨_,n₁,_,n₂,p⟩ := mem_prod_iff.mp n
  filter_upwards [n₁,localLift _ n₂]
  rintro y hy ⟨v,hv,e⟩
  rw [form y v e]
  exact @p (y,v) ⟨hy,hv⟩

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
