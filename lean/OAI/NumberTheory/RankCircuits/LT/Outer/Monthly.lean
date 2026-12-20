module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Stereo
public import OAI.NumberTheory.RankCircuits.LT.Outer.Tympanum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Gal Auto Filter Module
open scoped Topology

open Sys Tympanum

structure Monthly (p : Primes) (t : Primes → ℤ_[p]) (n : ℕ)
    (d : GQ → Divs p) : Prop where
  smooth (g) : ∀ᶠ f in 𝓝 g, d f = d g
  agrees : ∀ᶠ q in cofinite, ∀ s, d (conjFr q s) = t q • Divs.coin p n
  product (g h) (a b : ℤ_[p]) (da : d g = a • Divs.coin p n)
      (db : d h = b • Divs.coin p n) :
    (a*b) • Divs.coin p n = d (g*h) + chi p h • d (g*h⁻¹)

variable {p : Primes} {t : Primes → ℤ_[p]} {n : ℕ}

open Analytic

lemma Stereo.month [Chebot] [Germs] [Sparks] [Cofree] [Width] [Fiber.Spec]
    (audio : Stereo p t n) (r : Ready t) :
    ∃ d, Monthly p t n d := by
  obtain ⟨ι,_,x,d,recQ⟩ := audio
  let D (g) := ∑ i : ι, d i (drum t g (x i))
  have large : ∀ᶠ q in cofinite, q ≠ p ∧ ∀ i, Sph q (x i) :=
    (eventually_cofinite_ne p).and (eventually_all.mpr fun i => eventually_sph (x i))

  have sm (g) : ∀ᶠ f in 𝓝 g, ∀ i, drum t f (x i) = drum t g (x i) :=
    eventually_all.mpr fun i => r.smooth (x i) g
  refine ⟨D, fun g => (sm g).mono (fun f e => by simp [D,e]), ?_, ?_⟩
  · filter_upwards [recQ,large] with q eq hq s
    unfold D
    simp_rw [fun i => r.conj hq.1 s (hq.2 i)]
    exact eq.1
  intro g h a b da db
  obtain ⟨q,s,replace,eh,ne,sph⟩ := choose_conjFr h (sm h) (recQ.and large)
  have rh i := (replace i).symm.trans (r.conj ne s (sph i))
  have sb : b • Divs.coin p n = t q • Divs.coin p n := by
    rw [← db]; simpa [D,rh] using eh.1
  let y i := Hec q (x i)
  obtain ⟨l,u,⟨rx,ry⟩,⟨el,elq⟩,⟨nl,sx⟩,sy⟩ :=
    choose_conjFr g ((sm g).and (eventually_all.mpr fun i => r.smooth (y i) g))
      ((recQ.and eh.2).and (large.and (eventually_all.mpr fun i => eventually_sph (y i))))
  have rg i := (rx i).symm.trans (r.conj nl u (sx i))
  have sa : a • Divs.coin p n = t l • Divs.coin p n := by
    rw [← da]; simpa [D,rg] using el.1

  rw [mul_smul,sb,smul_comm,sa,smul_comm,← mul_smul,← elq]
  unfold D
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul,← map_add, ← r.law,rh]
  exact congrArg (d i) ((ry i).symm.trans (r.conj nl u (sy i))).symm

lemma coin_sep (a b : ℤ_[p]) :
    ∀ᶠ n in atTop, a • Divs.coin p n = b • Divs.coin p n → a = b := by
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have lim : Tendsto (fun n : ℕ => (p.val : ℝ) ^ (-(n:ℤ))) atTop (𝓝 0) := by
    simp only [zpow_neg,zpow_natCast]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)).inv_tendsto_atTop
  filter_upwards [lim.eventually (gt_mem_nhds pos)] with n small e
  rw [Divs.smul_coin_eq,residue_eq_iff_norm] at e
  exact (small.not_ge e).elim

structure Glean (p : Primes) (y : Primes → ℤ_[p]) (β : GQ → ℤ_[p]) : Prop where
  smooth (g) : ∀ᶠ f in 𝓝 g, β f = β g
  agrees : ∀ᶠ q in cofinite, ∀ s, β (conjFr q s) = y q

/-- For a finite-alphabet trace y twisted by w to give t:
coin separation at just one precision gives an exact match; then
all precisions give the exact product law. -/
lemma harvest [Chebot] (months : ∀ n, ∃ d, Monthly p t n d)
    (w : GQ →* ℤ_[p]) (cont : Continuous w)
    (y : Primes → ℤ_[p]) (fin : (Set.range y).Finite)
    (twist : ∀ᶠ q in cofinite, t q = w (Fr q) * y q)
    (δ : GQ → ℤ_[p]) (det : ∀ g, chi p g = w g ^ 2 * δ g) :
    ∃ β : GQ → ℤ_[p], Glean p y β ∧
      ∀ g h, β g * β h = β (g*h) + δ h * β (g*h⁻¹) := by
  choose d m using months
  let e (n : ℕ) (g : GQ) := w g⁻¹ • d n g
  have es n g : ∀ᶠ f in 𝓝 g, e n f = e n g := by
    filter_upwards [(m n).smooth g, ((cont.comp continuous_inv).tendsto g).eventually
      (Floats.smooth (p := p) (Divs.torsion _ (d n g)) _)] with f ef wi
    unfold e; rw [ef]; exact wi

  have ey n : ∀ᶠ q in cofinite, ∀ s, e n (conjFr q s) = y q • Divs.coin p n := by
    filter_upwards [(m n).agrees,twist] with q a h s
    rw [← conj_kill w q s] at h
    unfold e
    rw [a,h,mul_smul,← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  have : Finite (Set.range y) := fin
  obtain ⟨k,sep⟩ : ∃ k, Set.InjOn (fun a : ℤ_[p] => a • Divs.coin p k) (Set.range y) :=
    ((eventually_all.mpr fun a : Set.range y =>
      eventually_all.mpr fun b : Set.range y => coin_sep a.val b.val).mono
        (fun _ h _ ha _ hb => h ⟨_,ha⟩ ⟨_,hb⟩)).exists
  have get g : ∃ a ∈ Set.range y, a • Divs.coin p k = e k g :=
    let ⟨q,s,h,u⟩ := choose_conjFr g (es k g) (ey k)
    ⟨y q,⟨_,rfl⟩,(u s).symm.trans h⟩
  choose β ok read using get
  have glean : Glean p y β := by
    constructor
    · intro g
      filter_upwards [es k g] with f eq
      exact sep (ok f) (ok g) ((read f).trans (eq.trans (read g).symm))
    filter_upwards [ey k] with q eq s
    exact sep (ok _) ⟨_,rfl⟩ ((read _).trans (eq s))

  let B (g) := w g * β g
  have D n g : d n g = B g • Divs.coin p n := by
    obtain ⟨q,s,⟨f,h⟩,a,b⟩ := choose_conjFr g ((es n g).and (glean.smooth g))
      ((ey n).and glean.agrees)
    unfold B
    rw [mul_smul,← h,b,← a s,f]
    unfold e
    rw [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
  refine ⟨β,glean,fun g h => ?_⟩
  have eq : B g * B h = B (g*h) + chi p h * B (g*h⁻¹) := by
    obtain ⟨n,s⟩ := (coin_sep (B g * B h) (B (g*h) + chi p h * B (g*h⁻¹))).exists
    apply s
    rw [(m n).product _ _ _ _ (D n g) (D n h), D,D,add_smul,
      mul_smul (chi p h)]
  apply ((Group.isUnit (g*h)).map w).mul_right_cancel
  have c : w h * w h⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  unfold B at eq
  rw [map_mul,map_mul,det] at eq
  rw [map_mul]
  linear_combination eq + w g * w h * δ h * β (g*h⁻¹) * c

end OAI.NumberTheory.RankCircuits.LT.Outer
