module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Boundary
public import OAI.NumberTheory.RankCircuits.XL.Auto.Extend
public import OAI.NumberTheory.RankCircuits.XL.Auto.Deepen

/-!
# Completing partially visible symbols

Symbols built using disjoint-endpoint colors are only visible on some
pairs of endpoints. At infinite level we can extend to an honest symbol;
the ambiguity is Eisenstein.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint

/-- A choice of visible endpoints. -/
structure Palette (ok : GA → P → Prop) : Prop where
  exists_ok : ∀ g, ∃ x, ok g x
  rat : ∀ γ g x, ok (irat γ * g) (γ • x) ↔ ok g x
  smooth : ∀ᶠ u in 𝓝 1, ∀ g x, ok (g * u) x ↔ ok g x

/-- Laws for a partial symbol on the visible endpoints. -/
structure Visible (ok : GA → P → Prop)
    {W : Type*} [AddCommGroup W] (f : GA → P → P → W) : Prop where
  chain : ∀ g x y z, ok g x → ok g y → ok g z → f g x y + f g y z = f g x z
  rat : ∀ γ g x y, ok g x → ok g y → f (irat γ * g) (γ • x) (γ • y) = f g x y
  smooth : ∀ᶠ u in 𝓝 1, ∀ g x y, ok g x → ok g y → f (g * u) x y = f g x y
  bound : ∃ B : ℕ, B ≠ 0 ∧ ∀ g x y, ok g x → ok g y → B • f g x y = 0

namespace Palette

variable {ok : GA → P → Prop} (c : Palette ok)
include c

lemma germ (g : GA) :
    ∀ᶠ γ in congrFilter, ∀ x, ok g (γ • x) ↔ ok g x := by
  have t : Tendsto (fun γ => g⁻¹ * irat γ * g) congrFilter (𝓝 1) := by
    simpa using (tendsto_irat.const_mul g⁻¹).mul_const g
  filter_upwards [t.eventually c.smooth] with γ h
  intro x
  rw [← h g, ← mul_assoc, mul_inv_cancel_left, c.rat]

lemma proj_zero {p : Primes} {t : Primes → ℤ_[p]}
    (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ g x y, ok g x → ok g y → s g x y = 0) :
    proj p t s = 0 := by
  apply Symb.proj_zero_loop d
  intro k
  obtain ⟨x,hx⟩ := c.exists_ok (ig k)
  filter_upwards [s.germ_stab (ig k), c.germ (ig k)] with γ f e
  exact (Paths.loop_eq f x).trans (h _ _ _ hx ((e x).mpr hx))

lemma proj_unique {p : Primes} {t : Primes → ℤ_[p]}
    (d : Diagnostic p t) (s s' : Symb (Divs p))
    (h : ∀ g x y, ok g x → ok g y → s g x y = s' g x y) :
    proj p t s = proj p t s' := by
  rw [← sub_eq_zero, ← map_sub]
  exact c.proj_zero d _ (fun _ _ _ hx hy => sub_eq_zero.mpr (h _ _ _ hx hy))

variable {W : Type*} [AddCommGroup W] {f : GA → P → P → W}

private lemma paths (h : Visible ok f)
    {N B : ℕ} (big : 2 < B * N) (g : GA)
    (inv : ∀ γ ∈ GammaQ N, ∀ x, ok g (γ • x) ↔ ok g x)
    (act : ∀ γ ∈ GammaQ N, ∀ x y, ok g x → ok g y → f g (γ • x) (γ • y) = f g x y)
    (bound : ∀ x y, ok g x → ok g y → B • f g x y = 0) :
    ∃ F : Paths W, (∀ γ ∈ GammaQ (B * N), γ • F = F) ∧
      ∀ x y, ok g x → ok g y → F x y = f g x y := by
  obtain ⟨a,ha⟩ := c.exists_ok g
  let u := f g a
  let t (γ : QG) := u (γ • a)
  have mv {γ} (m : γ ∈ GammaQ N) {x} (hx : ok g x) :=
    (inv γ m x).mpr hx
  have law (γ) (m : γ ∈ GammaQ N) (x) (hx : ok g x) : u (γ • x) = t γ + u x := by
    simpa only [act γ m a x ha hx] using (h.chain _ _ _ _ ha (mv m ha) (mv m hx)).symm
  have p : Par (B * N) t := by
    refine par_deepen big t ?_ (fun _ m => bound _ _ ha (mv m ha))
    intro γ m δ n
    change u ((γ * δ) • a) = _
    rw [mul_smul]
    exact law γ m _ (mv n ha)
  have i : GammaQ (B * N) ≤ GammaQ N := GammaQ_anti (by omega) (dvd_mul_left ..)
  obtain ⟨F,e,r⟩ := p.extend (ok g) u (fun _ m => inv _ (i m)) (fun _ m => law _ (i m))
  refine ⟨F,e,fun x y hx hy => ?_⟩
  rw [r x y hx hy, sub_eq_iff_eq_add']
  exact (h.chain _ _ _ _ ha hx hy).symm

theorem extend (h : Visible ok f) :
    ∃ s : Symb W, ∀ g x y, ok g x → ok g y → s g x y = f g x y := by
  obtain ⟨N,hN,i⟩ := Level.full_basis_ga.eventually_iff.mp (c.smooth.and h.smooth)
  obtain ⟨b,hb,bound⟩ := h.bound
  let B := 3*b
  let M := B*N
  have big : 2 < B*N := by
    have r : 0 < b*N := Nat.pos_of_ne_zero (mul_ne_zero hb hN)
    unfold B
    rw [mul_assoc]
    omega
  have pos : M ≠ 0 := by unfold M; omega
  have : NeZero M := ⟨pos⟩
  have at_k (k : KA) : ∃ F : Paths W, (∀ γ ∈ GammaQ M, γ • F = F) ∧
      ∀ x y, ok (ig k) x → ok (ig k) y → F x y = f (ig k) x y := by
    have fix (γ) (m : γ ∈ GammaQ N) :=
      i ((mem_GammaQ_iff_conj N k γ).mp m)
    have inv (γ) (m : γ ∈ GammaQ N) (x) : ok (ig k) (γ • x) ↔ ok (ig k) x := by
      rw [← (fix γ m).1, ← mul_assoc, mul_inv_cancel_left, c.rat]
    apply c.paths h big _ inv
    · intro γ m x y hx hy
      rw [← (fix γ m).2 _ _ _ ((inv γ m x).mpr hx) ((inv γ m y).mpr hy),
        ← mul_assoc, mul_inv_cancel_left, h.rat _ _ _ _ hx hy]
    · intro x y hx hy
      rw [show B = 3*b from rfl,mul_smul,bound _ _ _ hx hy,smul_zero]
  choose F fix law using fun j => at_k (compRep M j)
  obtain ⟨s,fs,hs⟩ := exists_sect_comp M F fix
  refine ⟨s,fun g x y hx hy => ?_⟩
  obtain ⟨j,γ,u,m,rfl⟩ := cover_comp M g
  obtain ⟨x,rfl⟩ : ∃ w, γ • w = x := ⟨_,smul_inv_smul γ x⟩
  obtain ⟨y,rfl⟩ : ∃ w, γ • w = y := ⟨_,smul_inv_smul γ y⟩
  have z := i (Level.ga_mono (Level.full_anti pos (dvd_mul_left ..)) m)
  rw [z.1] at hx hy
  rw [fs.sect m,Symb.eqv,z.2 _ _ _ hx hy,hs]
  rw [c.rat] at hx hy
  rw [law j x y hx hy,h.rat _ _ _ _ hx hy]

end Palette

end OAI.NumberTheory.RankCircuits.XL.Auto
