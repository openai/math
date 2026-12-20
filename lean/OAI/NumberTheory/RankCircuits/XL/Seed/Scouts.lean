module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette
import OAI.NumberTheory.RankCircuits.XL.Seed.Block
import OAI.NumberTheory.RankCircuits.XL.Seed.Amplifier
import OAI.NumberTheory.RankCircuits.XL.Seed.Split
import OAI.NumberTheory.RankCircuits.XL.North.Eddy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter
variable {K : Type} [Field K] [NumberField K]

lemma Hum.signal [Ells] [IsTotallyComplex K] (χ : Hum K) {z} (m : z ∈ χ.tones) :
    Score (fun p ↦ (χ.order : ℂ) * ∑ b : Emb K,
      if fr p ∈ b.den then (if χ.val b (fr p) = z then 1 else 0) else 0) 1 := by
  obtain ⟨S,h⟩ := off_finset χ.usual
  let t : Nat.Primes := ⟨2,by decide⟩
  have q := Ells.law (χ := χ) (Finset.insert_nonempty t S)
    (fun _ e ↦ h _ (fun k ↦ e (Finset.mem_insert_of_mem k)))
  have d := Score.mul (q.density ⟨z,m⟩) (χ.order : ℂ)
  rw [Complex.ofReal_inv,Complex.ofReal_natCast,← Hum.order,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr χ.order_pos.ne')] at d
  refine d.congr ((glassy K).mono fun p g ↦ ?_)
  beta_reduce
  rw [← g.sum_fixed]
  congr 1
  refine Finset.sum_congr rfl (fun b _ ↦ if_ctx_congr Iff.rfl ?_ (fun _ ↦ rfl))
  intro e
  rw [Subtype.ext_iff,χ.palette_val,χ.atom,χ.ping_eq g _ rfl,(g.fixed _).mp e,pow_one]
  rfl

theorem fillScout [Ells] : Scout where
  score {G} _ _ _ π lc surj g dark := by
    let H := Subgroup.zpowers g
    have gm : g ∈ H := Subgroup.mem_zpowers _
    obtain ⟨K,f,n,a,h⟩ := room π lc H 1
    have := h.night dark
    obtain ⟨ν,inj,-⟩ := Cant.spin g _ (twine_order (orderOf_pos g))
    obtain ⟨χ,e⟩ := h.hum lc ν
    have fix (x) : x ∈ a.den ↔ π x ∈ H := by simpa using h x
    have tone (x) (m : x ∈ H) : ν.val x ∈ χ.tones := by
      obtain ⟨t,rfl⟩ := surj x
      have d := (fix _).mpr m
      simpa [e t d] using χ.tone d
    let P (x : H) : χ.tones := ⟨_,tone x.val x.prop⟩
    have bij : Function.Bijective P := by
      refine ⟨fun x y t ↦ Subtype.ext (inj x.prop y.prop (congrArg Subtype.val t)), fun z ↦ ?_⟩
      obtain ⟨x,m,r⟩ := χ.hits a z
      refine ⟨⟨_,(fix x).mp m⟩, Subtype.ext ?_⟩
      change ν.val (π x) = z.val
      simpa [e x m] using r
    have ord : Nat.card H = χ.order := Nat.card_congr (Equiv.ofBijective P bij)
    refine (χ.signal (tone g gm)).congr (Eventually.of_forall (fun p ↦ ?_))
    let u (z) : ℂ := if z = ν.val g then 1 else 0
    have s := h.sum ν u e (fr p)
    rw [block_all surj,ord,nsmul_eq_mul] at s
    have pulse (x) : ν.pulse u x = if x = g then 1 else 0 := by
      by_cases m : x ∈ H
      · rw [Cant.pulse,ite_eq_left m]
        exact if_congr ⟨inj m gm,congrArg _⟩ rfl rfl
      · rw [Cant.pulse,ite_eq_right m,ite_eq_right (ne_of_mem_of_not_mem gm m).symm]
    simp_rw [pulse] at s
    exact s.symm

lemma Scout.locate [Scout] (H : Subgroup GQ) [H.Normal] (o : IsOpen (H : Set GQ))
    (x : GQ) (dark : ∀ (u : GQ) (n : ℤ), (x^n)⁻¹ * (u⁻¹*conjInf*u) ∉ H) :
    ∃ᶠ p in cofinite, ∃ u : GQ, x⁻¹ * (u⁻¹ * fr p * u) ∈ H := by
  have := H.quotient_finite_of_isOpen o
  let := Fintype.ofFinite (GQ ⧸ H)
  let π := QuotientGroup.mk' H
  have surj := QuotientGroup.mk'_surjective H
  have iff (g h) : π g = π h ↔ g⁻¹ * h ∈ H := QuotientGroup.eq
  have lc : IsLocallyConstant π := by
    intro S
    refine isOpen_iff_mem_nhds.mpr (fun g m ↦ ?_)
    filter_upwards [((continuous_const (y := g⁻¹)).mul continuous_id).continuousAt
      (o.mem_nhds (show g⁻¹*g ∈ H by simp))] with h mh
    change π h ∈ S
    exact (iff g h).mpr mh ▸ m
  have sc := Scout.score π lc surj (π x) (fun y ↦ by
    obtain ⟨u,rfl⟩ := surj y
    rintro ⟨n, e⟩
    exact dark u n ((iff ..).mp (by rw [map_mul,map_mul,map_inv,map_zpow]; exact e)))
  refine (sc.freq (by simp)).mono fun p m ↦ ?_
  by_contra! h
  refine m (Finset.sum_eq_zero (fun y _ ↦ ite_eq_right (fun e ↦ ?_)))
  obtain ⟨u,rfl⟩ := surj y
  exact h u ((iff ..).mp (by rw [map_mul,map_mul,map_inv,e]))

lemma prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage (f := fun p : Nat.Primes ↦ p.val) (fun _ _ _ _ ↦ Subtype.ext)
    |>.subset (fun p h ↦ show p.val ≤ n from not_lt.mp h)

open Topology in
theorem fillChebot [Scout] : Chebot where
  often g S hs n := by
    obtain ⟨K,f,j,a,m,normal⟩ :=
      Emb.surround {x | g*x ∈ S} ((continuous_const.mul continuous_id).continuousAt
        (by simpa using hs))
    obtain ⟨r,gl,gt⟩ := ((glassy K).and (prime_gt 2)).exists
    obtain ⟨u,hu,eu⟩ := cycl₁_onto_inertia r (cycl₁ r g)⁻¹
    let x := g*loc r u
    have ex : cycl₁ r x = 1 := by unfold x; rw [map_mul,eu,mul_inv_cancel]
    obtain ⟨p,⟨v,hv⟩,big⟩ := ((Scout.locate (a.den ⊓ (cycl₁ r).ker)
      (a.den_open.inter ((isOpen_discrete ({1} : Set (ZMod r)ˣ)).preimage (continuous_cycl₁ r)))
      x (fun z k h ↦ by
        have e : cycl₁ r _ = 1 := h.2
        rw [map_mul,map_mul,map_mul,map_inv,map_inv,map_zpow,
          ex,one_zpow,inv_one,one_mul,mul_comm _ (cycl₁ r conjInf),mul_assoc,inv_mul_cancel,
          mul_one,cycl₁_conjInf] at e
        have u : (-1 : ZMod r) = 1 := by simpa using congrArg Units.val e
        exact (Nat.not_dvd_of_pos_of_lt (by decide) gt)
          ((CharP.cast_eq_zero_iff (ZMod r) r 2).mp (by push_cast; linear_combination -u)))).and_eventually
          (prime_gt n)).exists
    have t := m (a.den.mul_mem (gl u hu a) hv.1)
    change g*_ ∈ S at t
    rw [← mul_assoc, show g * loc r u = x from rfl, mul_inv_cancel_left] at t
    exact ⟨p,big,v⁻¹,by rw [inv_inv]; exact t⟩
