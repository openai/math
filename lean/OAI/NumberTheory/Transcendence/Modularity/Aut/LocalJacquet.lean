module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalFourier
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jacquet module

With normalized top diagonal action. Elementary Frobenius reciprocity
and vanishing in supercuspidal case. Positive operators on Kp invariants.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

variable {q : Primes} (π : Rep.{0} ℂ (GLq q))

abbrev Jac := NCoin π 0

/-- Jacquet projection. -/
def j : π →ₗ[ℂ] Jac π := coin π 0

theorem j_surj : Function.Surjective (j π) := coin_surj π 0

theorem j_n (x v) : j π (π.ρ (n q x) v) = j π v := by
  simp [j, coin_n]

def jLift {V : Type*} [AddCommGroup V] [Module ℂ V] (f : π →ₗ[ℂ] V)
    (hf : ∀ x v, f (π.ρ (n q x) v) = f v) :
    Jac π →ₗ[ℂ] V :=
  coinLift f (by simp [hf])

def jOp (u : ℚ_[q]ˣ) : Module.End ℂ (Jac π) :=
  (ν q u)⁻¹ • jLift π (j π ∘ₗ π.ρ (a q u)) (fun x v => by
    rw [LinearMap.comp_apply, ← act_mul,G2.a_n,act_mul,j_n]; rfl)

theorem jOp_j (u v) :
    jOp π u (j π v) = (ν q u)⁻¹ • j π (π.ρ (a q u) v) := rfl

/-- Normalized top action. -/
def A : Representation ℂ ℚ_[q]ˣ (Jac π) where
  toFun := jOp π
  map_one' := by
    apply LinearMap.ext; intro x; obtain ⟨v,rfl⟩ := j_surj π x
    simp [jOp_j]
  map_mul' u y := by
    apply LinearMap.ext; intro x; obtain ⟨v,rfl⟩ := j_surj π x
    simp [jOp_j,mul_smul]

theorem A_j (u v) :
    A π u (j π v) = (ν q u)⁻¹ • j π (π.ρ (a q u) v) := rfl

theorem j_a (u v) :
    j π (π.ρ (a q u) v) = ν q u • A π u (j π v) := by
  rw [A_j, smul_inv_smul₀ ((ν q).ne_zero u)]

variable {π} {σ : Rep.{0} ℂ (GLq q)} {α β χ : X q}

theorem IsCentral.j_d (hc : IsCentral π χ) (u v) :
    j π (π.ρ (d q u) v) = (χ / ν q) u • A π u⁻¹ (j π v) := by
  have : d q u = a q u⁻¹ * z q u := by rw [← G2.a_d,map_inv,inv_mul_cancel_left]
  rw [this, act_mul,hc,map_smul,map_smul,j_a,map_inv,SmChar.div_apply,
    div_eq_mul_inv, mul_smul]

theorem smooth_A (h : π.IsSmooth) : (Rep.of (A π)).IsSmooth := by
  intro x
  obtain ⟨v,rfl⟩ := j_surj π x
  have t := (G2.continuous_a ℚ_[q]).tendsto 1
  rw [map_one] at t
  filter_upwards [t.eventually (h v), (ν q).lc.eventually_eq 1] with u hu e
  change A π u (j π v) = _
  rw [A_j,hu,e,map_one,inv_one,one_smul]

def jMap (f : π.Hom' σ) : Jac π →ₗ[ℂ] Jac σ := coinMap f 0

theorem jMap_j (f : π.Hom' σ) (v) : jMap f (j π v) = j σ (f v) := rfl

theorem jMap_A (f : π.Hom' σ) (u x) : jMap f (A π u x) = A σ u (jMap f x) := by
  obtain ⟨v,rfl⟩ := j_surj π x
  rw [A_j, map_smul, jMap_j, f.map_ρ, jMap_j, A_j]

theorem jMap_inj (h : π.IsSmooth) (h' : σ.IsSmooth)
    (f : π.Hom' σ) (hf : Function.Injective f) : Function.Injective (jMap f) :=
  coinMap_inj h h' f hf 0

theorem j_U (π : Rep.{0} ℂ (GLq q)) (v) : j π (U π v) = A π (πq q) (j π v) := by
  simp only [U_apply, map_sum, act_mul, j_n, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [A_j,ν_πq,inv_inv]

/-- Positive normalized top operator. -/
def R (π : Rep.{0} ℂ (GLq q)) (s : ℤ) : Module.End ℂ π :=
  (q:ℂ) • pushOp π (a q (πq q)) s

theorem j_R (h : π.IsSmooth) (s v) : j π (R π s v) = A π (πq q) (j π v) := by
  rw [R,LinearMap.smul_apply,map_smul,pushOp,LinearMap.comp_apply,A_j,ν_πq,inv_inv,j,coin_nav h]

theorem a_a_comm (s t : ℚ_[q]ˣ) : a q s * a q t = a q t * a q s := by
  rw [← map_mul, mul_comm, map_mul]

theorem push_Kp (h : π.IsSmooth) {m : ℕ} (hm : 0 < m) {v}
    (hv : v ∈ π.Fixed (Kp q m)) {t} (ht : 0 ≤ ordq q t) :
    pushOp π (a q t) m v ∈ π.Fixed (Kp q m) := by
  let w := π.ρ (a q t) v
  have mem := π.avg_mem (Kp q m) w
  rw [← (nfix_Kp mem).nav_eq h] at mem
  change nav π 0 ↑m w ∈ _
  refine (apply_avg_of_const h (co_Kp q m).isCompact (nav π 0 m)
    (v := w) (w := nav π 0 m w) ?_) ▸ mem
  intro g hg
  obtain ⟨x,y,r,s,hx,hy,hr,hs,hr',hs',rfl⟩ := gauss_Kp q g hm hg
  have hx' : x ∈ disk q m := (mem_disk ..).mpr (by simpa)
  have hy' : y ∈ disk q m := (mem_disk ..).mpr (by simpa)
  unfold w
  rw [act_mul, (lfix_Kp hv).a t (by omega) y hy', act_mul, ← act_mul π (d q s),
    ← G2.a_d_comm, act_mul π (a q t), π.mem_Fixed.mp hv _ ((d_mem_Kp ..).mpr ⟨hs,hs'⟩),
    act_mul, nav_n π _ hx', ← act_mul, a_a_comm, act_mul,
    π.mem_Fixed.mp hv _ ((a_mem_Kp ..).mpr ⟨hr,hr'⟩)]
  simp

theorem R_mem (h : π.IsSmooth) {m : ℕ} (hm : 0 < m) {v}
    (hv : v ∈ π.Fixed (Kp q m)) :
    R π m v ∈ π.Fixed (Kp q m) :=
  (π.Fixed _).smul_mem _ (push_Kp h hm hv (by rw [ordq_πq]; decide))

theorem inverse_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) [Module.Finite ℂ P] (S T : Module.End ℂ V)
    (h : ∀ x ∈ P, S x ∈ P) (he : ∀ x ∈ P, T (S x) = x) {x} (hx : x ∈ P) :
    T x ∈ P ∧ S (T x) = x := by
  have surj : Function.Surjective (S.restrict h) :=
    LinearMap.surjective_of_injective fun ⟨x,hx⟩ ⟨y,hy⟩ e => Subtype.ext <|
      show x = y from (he x hx).symm.trans
        ((congrArg T (congrArg Subtype.val e)).trans (he y hy))
  obtain ⟨⟨y,hy⟩,hyx⟩ := surj ⟨x,hx⟩
  obtain rfl : S y = x := congrArg Subtype.val hyx
  exact ⟨(he y hy).symm ▸ hy, congrArg S (he y hy)⟩

theorem finite_jac (h : π.IsAI) : Module.Finite ℂ (Jac π) := by
  have := h.nontrivial
  obtain ⟨χ,hc,-⟩ := central_exists h
  obtain ⟨v,hv⟩ := exists_ne (0 : π)
  obtain ⟨m,hm,hvm⟩ := exists_Kp_level h.smooth v
  let P := (π.Fixed (Kp q m)).map (j π)
  have := h.adm.finite _ (isOpen_Kp q m)
  have fin : Module.Finite ℂ P := Module.Finite.map ..
  have stable (t : ℚ_[q]ˣ) : ∀ x ∈ P, A π t x ∈ P := by
    have pos t (ht : 0 ≤ ordq q t) : ∀ x ∈ P, A π t x ∈ P := by
      rintro _ ⟨x,hx,rfl⟩
      rw [A_j]
      exact P.smul_mem _ ⟨_,push_Kp h.smooth hm hx ht, coin_nav h.smooth 0 m _⟩
    rcases le_total 0 (ordq q t) with ht | ht
    · exact pos _ ht
    · exact fun x hx => (inverse_mem P (A π t⁻¹) _ (pos _ (by simpa))
        (fun y _ => by rw [← Module.End.mul_apply, ← map_mul]; simp) hx).1
  have full : (⊤ : Submodule ℂ π) ≤ P.comap (j π) := by
    rw [← h.irred.cyclic_span hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change j π (π.ρ g v) ∈ P
    obtain ⟨b,hb,k,hk,rfl⟩ := iwasawa q g
    obtain ⟨x,s,t,rfl⟩ := G2.upper b hb
    rw [act_mul,act_mul,act_mul,j_n,j_a,hc.j_d]
    exact P.smul_mem _ (stable _ _ (P.smul_mem _ (stable _ _
      ⟨_, act_normal (Kp_normal q m hk) hvm, rfl⟩)))
  exact Module.Finite.of_surjective P.subtype (fun x => by
    obtain ⟨x,rfl⟩ := j_surj π x
    exact ⟨⟨_, full (Submodule.mem_top (x := x))⟩,rfl⟩)

theorem eigenfunctional {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (τ : Rep ℂ G) [Nontrivial τ] [Module.Finite ℂ τ]
    (h : τ.IsSmooth) :
    ∃ (χ : SmChar G) (f : τ →ₗ[ℂ] ℂ), f ≠ 0 ∧
      ∀ g v, f (τ.ρ g v) = χ g * f v := by
  induction hn : Module.finrank ℂ τ using Nat.strong_induction_on generalizing τ with
  | h n ih =>
    by_cases hir : ∀ W : τ.Sub, W = ⊥ ∨ W = ⊤
    · have ai : τ.IsAI := ⟨⟨h,fun _ _ => inferInstance⟩,.mk hir⟩
      obtain ⟨χ,hl,hχ⟩ := ai.character_of_center (i := .id G) continuous_id
        (fun _ => Subgroup.mem_center_iff.mpr (fun _ => mul_comm ..))
      obtain ⟨f,hf⟩ := exists_ne (0 : Module.Dual ℂ τ)
      simp only [MonoidHom.id_apply] at hχ
      exact ⟨⟨χ,hl⟩, f, hf, fun g v => by rw [hχ g, map_smul]; rfl⟩
    push Not at hir
    obtain ⟨W,hb,ht⟩ := hir
    have : Nontrivial W.quot :=
      Submodule.Quotient.nontrivial_iff.mpr (Subrepresentation.toSubmodule_eq_top.not.mpr ht)
    have lt : Module.finrank ℂ W.quot < n := by
      rw [← hn, ← W.toSubmodule.finrank_quotient_add_finrank]
      have := Submodule.nontrivial_iff_ne_bot.mpr
        (Subrepresentation.toSubmodule_eq_bot.not.mpr hb)
      exact Nat.lt_add_of_pos_right Module.finrank_pos
    obtain ⟨χ,f,hf,hχ⟩ := ih _ lt W.quot (h.quot W) rfl
    refine ⟨χ,f ∘ₗ W.mkQ.toLinearMap,fun e => hf ?_,fun g v => hχ g (W.mkQ v)⟩
    apply LinearMap.ext
    rintro y
    obtain ⟨v,rfl⟩ := W.mkQ_surjective y
    exact DFunLike.congr_fun e v

def closedEval (α β : X q) : Jac (PS α β) →ₗ[ℂ] ℂ :=
  jLift _ (psEval α β 1) fun x v => by
    rw [psEval_ρ, one_mul, ← mul_one (n q x), psEval_n]

theorem closedEval_j (v) : closedEval α β (j (PS α β) v) = psEval α β 1 v := rfl

theorem closedEval_A (u x) :
    closedEval α β (A (PS α β) u x) = α u * closedEval α β x := by
  obtain ⟨v,rfl⟩ := j_surj _ x
  rw [A_j, map_smul, closedEval_j, closedEval_j, psEval_ρ,one_mul,
    ← mul_one (a q u),psEval_a,mul_assoc,smul_eq_mul, inv_mul_cancel_left₀ ((ν q).ne_zero _)]

theorem Occurs.functional (p : Occurs π α β) :
    ∃ f : Jac π →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ u x, f (A π u x) = α u * f x := by
  obtain ⟨g,hg⟩ := p
  obtain ⟨v,hv⟩ := psEval_nonzero hg
  exact ⟨closedEval _ _ ∘ₗ jMap g,fun e => hv (DFunLike.congr_fun e (j π v)),
    by simp [jMap_A,closedEval_A]⟩

private theorem occurs_of_eval (h : π.IsSmooth) (f : π →ₗ[ℂ] ℂ) (hf : f ≠ 0)
    (he : ∀ b : B q, ∀ v, f (π.ρ b v) = psChar α β b * f v) : Occurs π α β := by
  let t : π →ₗ[ℂ] (GLq q → ℂ) := LinearMap.pi fun g => f ∘ₗ π.ρ g
  let g : π.Hom' (PS α β) := π.hom _
    (t.codRestrict (psSpace α β) fun v => ⟨(h.lc v).comp f, fun b k => by
      change f (π.ρ _ v) = _
      rw [act_mul, he]
      rfl⟩)
    (fun k v => ps_ext fun x => congrArg f (act_mul π x k v).symm)
  refine ⟨g,fun e => hf (LinearMap.ext fun v => ?_)⟩
  calc f v
    _ = f (π.ρ 1 v) := by rw [act_one]
    _ = psEval α β 1 (g v) := rfl
    _ = 0 := by simp [e]

theorem occurs_of_functional (h : π.IsSmooth) (hc : IsCentral π (ν q * α * β))
    (f : Jac π →ₗ[ℂ] ℂ) (hf : f ≠ 0)
    (he : ∀ u x, f (A π u x) = α u * f x) : Occurs π α β := by
  refine occurs_of_eval h (f ∘ₗ j π) (fun e => hf (LinearMap.ext fun x => ?_)) ?_
  · obtain ⟨v,rfl⟩ := j_surj π x
    exact DFunLike.congr_fun e v
  · intro b v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,psChar_apply,G2.upper_decomp b,
      act_mul,act_mul,j_n,j_a,map_smul,he,hc.j_d,map_smul,he,
      show ν q * α * β / ν q = α * β by simp [mul_assoc],SmChar.mul_apply,map_inv]
    simp only [smul_eq_mul]
    field_simp

theorem Super.jac (p : Super π) (h : π.IsAI) : Subsingleton (Jac π) := by
  cases subsingleton_or_nontrivial (Jac π)
  · infer_instance
  have := finite_jac h
  obtain ⟨χ,hc,-⟩ := central_exists h
  obtain ⟨α,f,hf,he⟩ := eigenfunctional _ (smooth_A h.smooth)
  have occ : Occurs π α (χ / (ν q * α)) :=
    occurs_of_functional h.smooth (by simpa) f hf he
  exact (occ.not_super p).elim

/-! ### A two-step Jacquet flag -/

/-- The two characters, in indicated superspace/subspace order.
Doesn't insist on their actual occurrence or bounds on multiplicities.
For PS (and its subrepresentations) use evaluation at 1. -/
structure JacFlag (π : Rep.{0} ℂ (GLq q)) (α β : X q) (f : Jac π →ₗ[ℂ] ℂ) : Prop where
  central : IsCentral π (ν q * α * β)
  top (u x) : f (A π u x) = α u * f x
  bot (u) {x} (hx : f x = 0) : A π u x = β u • x

namespace JacFlag

variable {f : Jac π →ₗ[ℂ] ℂ}

theorem pull (hf : JacFlag π α β f) (h : σ.IsSmooth) (h' : π.IsSmooth)
    (g : σ.Hom' π) (hg : Function.Injective g) : JacFlag σ α β (f ∘ₗ jMap g) where
  central := hf.central.of_injective g hg
  top u x := by rw [LinearMap.comp_apply, jMap_A,hf.top]; rfl
  bot u x hx := jMap_inj h h' g hg (by rw [jMap_A, map_smul]; exact hf.bot u hx)

theorem diff (hf : JacFlag π α β f) (u x) : f (A π u x - α u • x) = 0 := by
  simp [hf.top]

theorem poly (hf : JacFlag π α β f) (u x) :
    A π u (A π u x) - (α u + β u) • A π u x + (α u * β u) • x = 0 := by
  have e := hf.bot u (hf.diff u x)
  rw [map_sub,map_smul, smul_sub, ← mul_smul,mul_comm (β u)] at e
  rw [add_smul, ← sub_sub, e]
  abel

theorem scalar (hf : JacFlag π α β f) (u x) :
    A π u x + (α u * β u) • A π u⁻¹ x = (α u + β u) • x := by
  have e := hf.poly u (A π u⁻¹ x)
  rw [show A π u (A π u⁻¹ x) = x by rw [← Module.End.mul_apply, ← map_mul]; simp] at e
  rwa [← sub_eq_zero,add_sub_right_comm]

theorem j_d (hf : JacFlag π α β f) (u v) :
    j π (π.ρ (d q u) v) = (α u + β u) • j π v - A π u (j π v) := by
  rw [hf.central.j_d, show ν q * α * β / ν q = α * β by simp [mul_assoc],
    SmChar.mul_apply, ← hf.scalar, add_sub_cancel_left]

theorem reverse (hf : JacFlag π α β f) (p : Occurs π α β) (h : π.IsSmooth)
    {x} (hx : x ≠ 0) (hker : f x = 0) : Occurs π β α := by
  by_cases he : α = β
  · subst β; exact p
  obtain ⟨u,hu⟩ := not_forall.mp (mt SmChar.ext he)
  let g : Module.End ℂ (Jac π) := A π u - α u • LinearMap.id
  have gx : g x ≠ 0 := by
    change A π u x - α u • x ≠ 0
    rw [hf.bot u hker, ← sub_smul]
    exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ gx
  refine occurs_of_functional h (mul_right_comm (ν q) α β ▸ hf.central)
    (l ∘ₗ g) (fun e => one_ne_zero (hl.symm.trans (DFunLike.congr_fun e x))) ?_
  intro t y
  have eq : g (A π t y) = A π t (g y) := by
    simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [map_sub,map_smul, ← Module.End.mul_apply, ← map_mul,mul_comm u t,map_mul]
    rfl
  rw [LinearMap.comp_apply,eq,hf.bot (x := g y) t (hf.diff u y),map_smul]
  rfl

theorem occurs_unique (hf : JacFlag π α β f) (h : Generic π)
    {γ δ} (p : Occurs π γ δ) : (α = γ ∧ β = δ) ∨ (α = δ ∧ β = γ) := by
  have := h.nontrivial
  have prod : ν q * α * β = ν q * γ * δ := hf.central.unique (p.central h)
  obtain ⟨l,hne,hl⟩ := p.functional
  by_cases hz : ∃ x, f x = 0 ∧ l x ≠ 0
  · obtain ⟨x,hx,hn⟩ := hz
    have : β = γ := SmChar.ext fun u => mul_right_cancel₀ hn (by
      rw [← hl, hf.bot u hx, map_smul]; rfl)
    subst γ
    rw [mul_right_comm _ α] at prod
    exact .inr ⟨mul_left_cancel prod,rfl⟩
  · push Not at hz
    obtain ⟨x,hx⟩ := not_forall.mp (mt LinearMap.ext hne)
    have : α = γ := SmChar.ext fun u => by
      have e := hz _ (hf.diff u x)
      rw [map_sub,hl,map_smul,smul_eq_mul] at e
      exact mul_right_cancel₀ hx (sub_eq_zero.mp e).symm
    subst γ
    exact .inl ⟨rfl,mul_left_cancel prod⟩

theorem detect (hf : JacFlag π α β f) (p : Occurs π α β) (h : π.IsSmooth)
    {v} (hv : j π v ≠ 0) :
    ∃ γ δ, ((γ = α ∧ δ = β) ∨ (γ = β ∧ δ = α)) ∧ Occurs π γ δ ∧
      (∀ (u) (c : ℂ), A π u (j π v) = c • j π v → c = γ u) ∧
      (∀ (u) (c : ℂ), j π (π.ρ (d q u) v) = c • j π v → c = δ u) := by
  by_cases he : f (j π v) = 0
  · refine ⟨β,α, .inr ⟨rfl,rfl⟩, hf.reverse p h hv he,
      fun u c e => smul_left_injective ℂ hv (e.symm.trans (hf.bot u he)),fun u c e => ?_⟩
    rw [hf.j_d, hf.bot u he, add_smul, add_sub_cancel_right] at e
    exact smul_left_injective ℂ hv e.symm
  · refine ⟨α,β,.inl ⟨rfl,rfl⟩,p,fun u c e => ?_,fun u c e => ?_⟩
    · apply_fun f at e
      rw [hf.top,map_smul] at e
      exact mul_right_cancel₀ he e.symm
    · apply_fun f at e
      rw [hf.j_d,map_sub,map_smul,hf.top,smul_eq_mul,add_mul,add_sub_cancel_left,map_smul] at e
      exact mul_right_cancel₀ he e.symm

end JacFlag

theorem upInv_eq_push (h : π.IsSmooth) {m : ℕ} {v} (hv : NFix π m v) :
    upInv q m π v = pushOp π (d q ((πq q)⁻¹)) m v := by
  rw [upInv, LinearMap.smul_apply,
    inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero),
    ← (raises_d q).sum h hv (x := -((q:ℚ_[q])^m))
      (by rw [norm_neg,norm_pow,norm_q,zpow_natCast]),
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [nsmul_eq_mul,mul_neg,mul_comm _ (↑i : ℚ_[q])]

theorem Raises.not_nil (h : π.IsSmooth) {g} (hg : Raises g)
    {v} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {s} (he : pushOp π g s v = c • v) : j π v ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := hg.nil h hz s
  induction k with
  | zero => exact hv hk
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,he,map_smul] at hk
    exact ih ((smul_eq_zero.mp hk).resolve_left hc)

theorem JacFlag.upInv_spec {f} (hf : JacFlag π α β f) (h : π.IsSmooth)
    (p : Occurs π α β) {m : ℕ} {v} (hv : v ∈ π.Fixed (Kp q m)) (hne : v ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (he : upInv q m π v = c • v)
    (u : ℚ_[q]ˣ) {b : ℂ} (hb : π.ρ (d q u) v = b • v) :
    (c = α ((πq q)⁻¹) ∧ b = α u) ∨ (c = β ((πq q)⁻¹) ∧ b = β u) := by
  rw [upInv_eq_push h (nfix_Kp hv)] at he
  obtain ⟨γ,δ,e,-,-,hδ⟩ := hf.detect p h ((raises_d q).not_nil h hne hc he)
  have hc' := hδ ((πq q)⁻¹) c (by
    rw [← map_smul,← he]
    exact (coin_nav h 0 m _).symm)
  have hb' := hδ u b (by rw [hb,map_smul])
  rcases e with ⟨-,rfl⟩ | ⟨-,rfl⟩
  · exact .inr ⟨hc',hb'⟩
  · exact .inl ⟨hc',hb'⟩

theorem R_nil (h : π.IsSmooth) {v} (hv : j π v = 0) (s) :
    ∃ k : ℕ, (R π s ^ k) v = 0 := by
  obtain ⟨k,hk⟩ := (raises_a q).nil h hv s
  exact ⟨k,by rw [R,smul_pow,LinearMap.smul_apply,hk,smul_zero]⟩

theorem R_nil_bound (h : π.IsAdm) {m : ℕ} (hm : 0 < m) {v}
    (hv : v ∈ π.Fixed (Kp q m)) (hj : j π v = 0) :
    (R π m ^ Module.finrank ℂ (π.Fixed (Kp q m))) v = 0 := by
  have stab : ∀ x ∈ π.Fixed (Kp q m), R π m x ∈ π.Fixed (Kp q m) :=
    fun _ => R_mem h.smooth hm
  have := h.finite _ (isOpen_Kp q m)
  obtain ⟨k,hk⟩ := R_nil h.smooth hj m
  have ker := Module.End.ker_pow_le_ker_pow_finrank ((R π m).restrict stab) k
  rw [Module.End.pow_restrict _ stab,Module.End.pow_restrict _ stab] at ker
  exact congrArg Subtype.val (@ker ⟨v,hv⟩ (Subtype.ext hk))

theorem j_inj_of_U (h : π.IsSmooth) (P : Submodule ℂ π)
    (hn : ∀ v ∈ P, NFix π 0 v) (hU : ∀ v ∈ P, U π v ∈ P)
    (hk : ∀ v ∈ P, U π v = 0 → v = 0) {v} (hv : v ∈ P) (hj : j π v = 0) : v = 0 := by
  obtain ⟨k,e⟩ := R_nil h hj 0
  clear hj
  induction k generalizing v with
  | zero => exact e
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at e
    exact hk v hv (ih (hU v hv) (by rw [U_eq_push h (hn v hv)]; exact e))

end OAI.NumberTheory.Transcendence.Modularity.GLq
