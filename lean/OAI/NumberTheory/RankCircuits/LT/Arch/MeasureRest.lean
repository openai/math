module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Law
public import OAI.NumberTheory.RankCircuits.LT.Finite.Upper
public import OAI.NumberTheory.RankCircuits.LT.Base.Product

/-!
# The joint left-period subgroup provided by prescribed levels

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

variable (S : Set Nat.Primes) (w : Windows K)

/-- Inputs with parabolic and level symmetries. -/
structure Level (f : GL2 (Ade K) → ℂ) : Prop where
  continuous : Continuous f
  up : ∀ u g, f (upper u * g) = f g
  diag : ∀ x : Kˣ, ∀ g, f (diagA (Ade.diagU x) * g) = f g
  good : ∀ q ∈ S, ∀ y : Spot K (some q), ∀ k ∈ y.iw, ∀ g, f (g * y.place.postG k) = f g
  bad : ∀ q ∉ S, ∀ y : Spot K (some q), ∀ k ∈ w.atPlace q y, ∀ g, f (g * y.place.postG k) = f g

/-- Norm-one periods valid for all such inputs. -/
def rest : Subgroup (Ade K)ˣ where
  carrier := {x | Ade.mass x = 1 ∧ ∀ f, Level S w f → ∀ g, f (diagA x * g) = f g}
  one_mem' := by simp
  mul_mem' {x y} hx hy :=
    ⟨by rw [Ade.mass_mul,hx.1,hy.1,mul_one],
      fun f L g => by rw [map_mul,mul_assoc,hx.2 _ L,hy.2 _ L]⟩
  inv_mem' {x} hx :=
    ⟨by rw [Ade.mass_inv,hx.1,inv_one],
      fun f L g => by rw [← hx.2 _ L, map_inv, mul_inv_cancel_left]⟩

lemma rest_closed : IsClosed (rest S w : Set (Ade K)ˣ) := by
  change IsClosed {x | Ade.mass x = 1 ∧ ∀ f, Level S w f → ∀ g, f (diagA x * g) = f g}
  simp only [Set.ofPred_and, ofPred_forall]
  exact (isClosed_eq Ade.continuous_mass continuous_const).inter (isClosed_iInter fun f =>
    isClosed_iInter fun hf => isClosed_iInter fun g => isClosed_eq
      (hf.continuous.comp (by fun_prop)) continuous_const)

lemma rest_diag (x : Kˣ) : Ade.diagU x ∈ rest S w :=
  ⟨Ade.mass_diag x, fun _ L => L.diag _⟩

lemma rest_good (hp : p ∈ S) (v : Spot K (some p)) (x : v.Fˣ) (hx : ‖(x:v.F)‖ = 1) :
    v.place.postU x ∈ rest S w := by
  refine ⟨by rw [Ade.mass_spot,Spot.mass,hx,one_pow], fun f L g => ?_⟩
  rw [← Place.postG_diagA]
  exact v.iw_upper_diagA L.up (fun g k hk => L.good p hp v k hk g) x hx g

/-- Commutation with posted elements recorded locally. -/
lemma commute_post {v : Place K} {x y : GL2 v.F} {g : GL2 (Ade K)}
    (e : v.readG g * x = y * v.readG g) :
    g * v.postG x = v.postG y * g := by
  refine Ade.ext_readG fun w => ?_
  rcases eq_or_ne w v with rfl|ne
  · simpa
  · simp [Place.readG_postG_of_ne ne]

lemma rest_bad (hp : p ∉ S) (v : Spot K (some p)) :
    ∀ᶠ x : v.Fˣ in 𝓝 1, v.place.postU x ∈ rest S w := by
  obtain ⟨s,cs,iwa⟩ := Ade.weak_iwasawa K
  let k (x : v.Fˣ) a := v.place.readG a * diagA x * (v.place.readG a)⁻¹
  have n : ∀ᶠ x in 𝓝 1, ∀ a ∈ s, k x a ∈ w.atPlace p v := by
    apply cs.eventually_forall_of_forall_eventually
    intro a _
    have h : Continuous (fun z => k z.1 z.2 : v.Fˣ × _ → _) := by unfold k; fun_prop
    exact (h.tendsto (1,a)) (by simpa [k] using w.nhds p v)
  filter_upwards [n, v.intU_open.mem_nhds v.intU.one_mem] with x hx hu
  refine ⟨by rw [Ade.mass_spot, Spot.mass, Spot.intU_iff.mp hu, one_pow], fun f L g => ?_⟩
  obtain ⟨a,ha,c⟩ := iwa g
  let d := diagA (v.place.postU x)
  obtain ⟨t,e⟩ := same_row_upper (x := d * (g * a)) (y := g * a * d)
    (by rw [map_mul,map_mul _ (g*a),mul_comm])
    (by rw [mul_c,mul_c (g*a),c]; simp [d])
    (by rw [mul_d,mul_d]; simp [d])
  have m : a * d = v.place.postG (k x a) * a := by
    unfold d
    rw [← Place.postG_diagA]
    exact commute_post (by simp [k])
  rw [mul_assoc g,m, ← mul_assoc g, ← mul_assoc (upper _), ← mul_assoc d] at e
  rw [mul_right_cancel e,L.up,L.bad _ hp v _ (hx a ha)]
end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
