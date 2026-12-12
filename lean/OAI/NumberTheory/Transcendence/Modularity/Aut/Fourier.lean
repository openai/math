module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalWhittaker

/-!
# The Euler product for Whittaker functions

`Entry.fourier`: prescribing local vectors, spherical and normalized almost
everywhere, we get a pure global vector with Whittaker function exactly the product.
Here purity implies that any local **linear** constraint on a vector (e.g. an
eigen-equation, belonging to the image of an intertwiner) passes to the
global vector. See also `Entry.exists_spherical`, `Entry.L_spherical`.

Uses only the packets/bridge/product theory/local Whittaker assembly nodes.
Arithmetic normalization.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Filter Topology
open Nat (Primes)

namespace GLAd

/-- Separation of variables. -/
theorem euler_product (F : GLAd → ℂ) (w : (q : Primes) → GLq q → ℂ)
    (hf : ∀ g : GLAd, Function.HasFiniteMulSupport (fun q => w q (g q)))
    (hc : IsLocallyConstant F)
    (hq : ∀ g q, ∃ c : ℂ, ∀ x,
      F (single q x * g) = w q (x * g q) * c)
    (g : GLAd) (hg : F g ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ h : GLAd, z * F h = ∏ᶠ q, w q (h q) := by
  classical
  refine ⟨(∏ᶠ q, w q (g q)) / F g, div_ne_zero (finprod_ne_zero ?_) hg, ?_⟩
  · intro q
    obtain ⟨c,hc'⟩ := hq g q
    have e := hc' 1
    rw [map_one,one_mul,one_mul] at e
    exact left_ne_zero_of_mul (e ▸ hg)
  intro h
  let k (s : Finset Primes) := R.mask GLq.K s (h * g⁻¹) * g
  have finite (s : Finset Primes) :
      (∏ q ∈ s, w q (g q)) * F (k s) = (∏ q ∈ s, w q (h q)) * F g := by
    induction s using Finset.induction_on with
    | empty =>
      have : k ∅ = g := RestrictedProduct.ext _ _ (fun q => by simp [k,R.mask_apply])
      simp [this]
    | @insert q s hs ih =>
      obtain ⟨c,hc'⟩ := hq (k s) q
      have e : k s q = g q := by simp [k,R.mask_apply,hs]
      have e' : k (insert q s) = single q (h q * (g q)⁻¹) * k s := by
        dsimp only [k]
        rw [R.mask_insert _ _ _ _ hs,mul_assoc]; rfl
      have e0 := hc' 1
      rw [map_one,one_mul,one_mul,e] at e0
      rw [Finset.prod_insert hs, Finset.prod_insert hs, e', hc', e, inv_mul_cancel_right,
        mul_assoc (w q (h q)), ← ih, e0]
      ring
  have ht : Tendsto k atTop (𝓝 h) := by
    simpa only [inv_mul_cancel_right] using (R.tendsto_mask GLq.K (h*g⁻¹)).mul_const g
  have huge (x : GLAd) :
      ∀ᶠ s : Finset Primes in atTop, (∏ᶠ q, w q (x q)) = ∏ q ∈ s, w q (x q) := by
    have hx : (Function.mulSupport (fun q => w q (x q))).Finite := hf x
    filter_upwards [eventually_ge_atTop hx.toFinset] with s hs
    exact finprod_eq_prod_of_mulSupport_subset _ fun _ hv => hs (hx.mem_toFinset.mpr hv)
  have hf' : ∀ᶠ s in atTop, F (k s) = F h :=
    ht.eventually ((IsLocallyConstant.iff_eventually_eq _).mp hc h)
  obtain ⟨s,he,he',he''⟩ := (hf'.and ((huge g).and (huge h))).exists
  rw [he',he'',← he,div_mul_eq_mul_div, finite, mul_div_cancel_right₀ _ hg]

end GLAd

namespace Entry

variable (e : Entry)

@[expose] def IsPure (u : (q : Primes) → e.loc q) (v : e.gl) : Prop :=
  ∀ q, ∃ f : (e.loc q).Hom' (e.gl.pull (GLAd.single q)), f (u q) = v

@[expose] def W : e.gl →ₗ[ℂ] ℂ :=
  (A.W (e.m+2)).comp e.incl.toLinearMap

theorem W_apply (x) : e.W x = A.W (e.m+2) (e.incl x) := by rfl

def L (q : Primes) : e.loc q →ₗ[ℂ] ℂ :=
  Classical.epsilon (fun L => GLq.IsWhitt (e.loc q) L ∧ L ≠ 0)

theorem W_ρ (g v) :
    e.W (e.gl.ρ g v) = GLAd.detNegPow e.i g *
      A.W (e.m+2) ((A.rep (e.m+2)).ρ g (e.incl v)) := by
  rw [W_apply,e.incl.isIntertwining,A.twisted_ρ,LinearMap.smul_apply,map_smul,smul_eq_mul]

theorem W_detect [Bridge] (v : e.gl)
    (hv : ∀ g, e.W (e.gl.ρ g v) = 0) : v = 0 := by
  apply e.incl_injective
  rw [map_zero]
  refine Bridge.W_detect (e.incl v) (fun g => ?_)
  have h := hv g
  rw [W_ρ] at h
  exact (mul_eq_zero.mp h).resolve_left (((Group.isUnit g).map (GLAd.detNegPow e.i)).ne_zero)

theorem W_n [Bridge] (v : e.gl) (x : Af) :
    e.W (e.gl.ρ (GLAd.n x) v) = Af.ψ x * e.W v := by
  rw [W_ρ, Bridge.W_n _ Af.ψ Af.lc_ψ.continuous
    (fun r => by rw [Af.ψ_rat]; simp)]
  rw [W_apply]
  simp [GLAd.detNegPow_apply, GLAd.detAbs_eq]

variable {e} {u : (q : Primes) → e.loc q} {v : e.gl}

theorem IsPure.smul (hv : e.IsPure u v) (c : ℂ) : e.IsPure u (c • v) := by
  intro q
  obtain ⟨f,hf⟩ := hv q
  exact ⟨c • f, by rw [← hf]; rfl⟩

theorem isPure_zero : e.IsPure u 0 := fun _ => ⟨0,rfl⟩

theorem IsPure.fixed [Packets] (hv : e.IsPure u v)
    {H : (q : Primes) → Subgroup (GLq q)}
    (hu : ∀ q, u q ∈ (e.loc q).Fixed (H q)) :
    v ∈ e.gl.Fixed (R.box GLq.K H) := by
  rw [Rep.mem_Fixed]
  intro g hg
  refine R.single_closed_induction _ g (fun x => e.gl.ρ x v = v)
    ((e.gl_ai.smooth.lc v).isClosed_fiber v) (by simp) ?_
  intro q y hy
  obtain ⟨f,hf⟩ := hv q
  have act := f.isIntertwining _ _ (g q) (u q)
  rw [(e.loc q).mem_Fixed.mp (hu q) _ ((R.mem_box ..).mp hg q),hf] at act
  rw [map_mul,Module.End.mul_apply,hy]
  exact act.symm

theorem finprod_support
    (hu : ∀ᶠ q in cofinite, u q ∈ (e.loc q).Fixed (GLq.K q) ∧ e.L q (u q) = 1)
    (g : GLAd) :
    Function.HasFiniteMulSupport (fun q => e.L q ((e.loc q).ρ (g q) (u q))) := by
  change ∀ᶠ q in cofinite, e.L q ((e.loc q).ρ (g q) (u q)) = 1
  filter_upwards [hu,g.2] with q h hg
  exact (congrArg (e.L q) ((e.loc q).mem_Fixed.mp h.1 _ hg)).trans h.2

variable (e) [Packets] [GLq.Whittaker] (q : Primes)

private theorem L_spec : GLq.IsWhitt (e.loc q) (e.L q) ∧ e.L q ≠ 0 :=
  Classical.epsilon_spec (GLq.Whittaker.exists_functional (e.generic q))

theorem L_whitt : GLq.IsWhitt (e.loc q) (e.L q) := (L_spec ..).1
theorem L_ne : e.L q ≠ 0 := (L_spec ..).2

theorem L_unique (f : e.loc q →ₗ[ℂ] ℂ) (hf : GLq.IsWhitt (e.loc q) f) :
    ∃ c : ℂ, f = c • e.L q :=
  GLq.Whittaker.unique (e.generic q) (e.L_whitt q) (e.L_ne q) hf

theorem L_kirillov (x : e.loc q) (hx : x ≠ 0) :
    ∃ y, e.L q ((e.loc q).ρ (GLq.a q y) x) ≠ 0 :=
  GLq.Whittaker.kirillov (e.generic q) (e.L_whitt q) (e.L_ne q) hx

variable {q}

theorem L_spherical (hg : e.Good q)
    {x} (hx : x ∈ (e.loc q).Fixed (GLq.K q)) (he : e.L q x = 1)
    (y) :
    e.L q ((e.loc q).ρ (GLq.a q y) x) =
      GLq.sphW q (e.T q) (q.val * e.S q) y := by
  rw [GLq.Whittaker.spherical (e.L_whitt q) hx (e.T_loc hx) (e.S_loc hg x), he, one_mul]

theorem exists_spherical (hg : e.Good q) :
    ∃ x ∈ (e.loc q).Fixed (GLq.K q), e.L q x = 1 := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((e.good_iff q).mp hg)
  have h := GLq.Whittaker.spherical_ne (e.generic q) (e.L_whitt q) (e.L_ne q) hx hn
  exact ⟨_,Submodule.smul_mem _ (e.L q x)⁻¹ hx,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

theorem isWhitt_image {π : Rep ℂ (GLq q)} (he : (e.loc q).IsEquiv π)
    {J} (hJ : GLq.IsWhitt π J)
    {H} {x} (hx : x ∈ π.Fixed H) :
    ∃ y ∈ (e.loc q).Fixed H, ∀ g, e.L q ((e.loc q).ρ g y) = J (π.ρ g x) := by
  let f := he.equiv
  obtain ⟨y,rfl⟩ := f.surjective x
  obtain ⟨c,hc⟩ := e.L_unique q (J.comp f.toLinearMap) (by
    intro z y
    change J (f _) = _ * J (f y)
    rw [f.map_ρ,hJ])
  have hy : y ∈ (e.loc q).Fixed H := (e.loc q).mem_Fixed.mpr fun g hg =>
    f.injective ((f.map_ρ g y).trans (π.mem_Fixed.mp hx g hg))
  refine ⟨_,Submodule.smul_mem _ c hy,fun g => ?_⟩
  rw [map_smul,map_smul,← f.map_ρ]
  exact DFunLike.congr_fun hc.symm _

variable {e} [Bridge]

open GLAd (single)

/-- Varying one local component. -/
theorem IsPure.single_factor (hv : e.IsPure u v) (g : GLAd) (q : Primes) :
    ∃ c : ℂ, ∀ x, e.W (e.gl.ρ (single q x * g) v) =
      e.L q ((e.loc q).ρ (x * g q) (u q)) * c := by
  obtain ⟨f,hf⟩ := hv q
  let h := (single q (g q))⁻¹ * g
  have hh : h q = 1 := by simp [h]
  let J := e.W ∘ₗ e.gl.ρ h ∘ₗ f.toLinearMap
  have key (x) (y) :
      J ((e.loc q).ρ x y) = e.W (e.gl.ρ (single q x * h) (f y)) := by
    have sw : single q x * h = h * single q x := by
      apply RestrictedProduct.ext
      intro p
      rcases eq_or_ne p q with rfl|hp
      · simp [hh]
      · simp [hp]
    change e.W (e.gl.ρ h (f _)) = _
    rw [f.map_ρ, sw, map_mul _ h]
    rfl
  obtain ⟨c,hc⟩ := e.L_unique q J (by
    intro x y
    rw [key,← GLAd.n_single,map_mul,Module.End.mul_apply,e.W_n,GLq.ψ_single]
    rfl)
  refine ⟨c,fun x => ?_⟩
  have k := key (x * g q) (u q)
  have mul : single q (x * g q) * h = single q x * g := by simp [h,mul_assoc]
  rw [mul,hf,hc,LinearMap.smul_apply,smul_eq_mul,mul_comm] at k
  exact k.symm

variable (e u) [ProductTheory]

theorem fourier_nonzero
    (hne : ∀ q, u q ≠ 0)
    (hu : ∀ᶠ q in cofinite, u q ∈ (e.loc q).Fixed (GLq.K q) ∧ e.L q (u q) = 1) :
    ∃ v : e.gl, v ≠ 0 ∧ e.IsPure u v ∧
      ∀ g, e.W (e.gl.ρ g v) = ∏ᶠ q, e.L q ((e.loc q).ρ (g q) (u q)) := by
  obtain ⟨v,hv,h⟩ := e.gl_ai.exists_pure GLq.co_K e.hasFactor hne (hu.mono (fun _ => And.left))
  change e.IsPure u v at h
  obtain ⟨g,hg⟩ := not_forall.mp (mt (e.W_detect v) hv)
  obtain ⟨c,hc,eq⟩ := GLAd.euler_product (fun g => e.W (e.gl.ρ g v))
    (fun q x => e.L q ((e.loc q).ρ x (u q))) (finprod_support hu)
    ((e.gl_ai.smooth.lc v).comp e.W) h.single_factor g hg
  refine ⟨_,smul_ne_zero hc hv,h.smul c,fun g => ?_⟩
  rw [map_smul,map_smul,smul_eq_mul]
  exact eq g

/-- Factorizable vector with prescribed Whittaker function. -/
theorem fourier
    (hu : ∀ᶠ q in cofinite, u q ∈ (e.loc q).Fixed (GLq.K q) ∧ e.L q (u q) = 1) :
    ∃ v : e.gl, e.IsPure u v ∧
      ∀ g, e.W (e.gl.ρ g v) = ∏ᶠ q, e.L q ((e.loc q).ρ (g q) (u q)) := by
  by_cases h : ∀ q, u q ≠ 0
  · obtain ⟨v,_,hv⟩ := e.fourier_nonzero u h hu
    exact ⟨v,hv⟩
  · push Not at h
    obtain ⟨q,hq⟩ := h
    refine ⟨0,isPure_zero,fun g => ?_⟩
    rw [map_zero,map_zero]
    exact (finprod_eq_zero _ q (by rw [hq,map_zero,map_zero]) (finprod_support hu g)).symm

end Entry
