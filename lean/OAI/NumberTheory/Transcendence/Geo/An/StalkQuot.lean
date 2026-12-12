module

public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.An.HolDiff

/-!
# Analytic stalks along a closed immersion

Quotienting a holomorphic ring by a proper ideal yields a holomorphic
ring. Consequently if `Y ⟶ X` is surjective at a stalk (e.g. a closed
immersion), the naturality square for analytification here on local
rings is a pushout: the analytic local ring of `Y` is the quotient by
the extended ideal. No finiteness assumptions.
-/

@[expose] public section

noncomputable section

open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing

variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  (I : Ideal A) (hI : I ≠ ⊤)
  {ι : Type} [Fintype ι]

local notation "B" => A ⧸ I
local notation "q" => Ideal.Quotient.mkₐ ℂ I

include hI in
theorem quotient : ∃ _ : HolRing B, ∃ φ : Hom A B, ∀ a, φ a = q a := by
  let v := Ideal.Quotient.liftₐ I value (fun _ ha ↦ value_mem hI ha)
  let h := (Ideal.Quotient.mkₐ_surjective ℂ I)
  let o {τ : Type} [Fintype τ] (f : (τ → ℂ) → ℂ) (x : τ → B) : B :=
    q (op f (h.comp_left x).choose)
  have e {τ : Type} [Fintype τ] (f : (τ → ℂ) → ℂ) (x : τ → A) :
      o f (q ∘ x) = q (op f x) :=
    Ideal.Quotient.eq.mpr (op_sub_mem
      (fun i ↦ Ideal.Quotient.eq.mp (congrFun (h.comp_left (q ∘ x)).choose_spec i)) f)
  let inst : HolRing B := {
    value := v
    op := o
    op_undefined := by
      intro _ _ f x hf
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, op_undefined (v := x) hf, map_zero]
    value_op := by
      intro _ _ f x hf
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e]
      exact value_op (v := x) hf
    op_congr := by
      intro _ _ f g x hfg
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, e, op_congr (v := x) hfg]
    op_const c x := by
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, op_const, AlgHom.commutes]
    op_coord i x := by
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, op_coord]
      rfl
    op_add := by
      intro _ _ f g x hf hg
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, e, e, op_add (v := x) hf hg, map_add]
    op_mul := by
      intro _ _ f g x hf hg
      obtain ⟨x, rfl⟩ := h.comp_left x
      rw [e, e, e, op_mul (v := x) hf hg, map_mul]
    op_comp := by
      intro _ _ _ _ f g x hf hg
      obtain ⟨x, rfl⟩ := h.comp_left x
      simp only [e]
      rw [op_comp (g := g) (v := x) hf hg]
      exact (e f _).symm
  }
  exact ⟨inst, ⟨q, fun _ ↦ rfl, fun f x ↦ (e f x).symm⟩, fun _ ↦ rfl⟩

end OAI.NumberTheory.Transcendence.Analytic.HolRing

universe u

open CommRingCat in
theorem CommRingCat.isPushout_of_surjective_of_ker
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (g : R →+* B) (i : A →+* C) (j : B →+* C)
    (w : ∀ x, i (f x) = j (g x))
    (hf : Surjective f) (hj : Surjective j)
    (h : RingHom.ker j ≤ (RingHom.ker f).map g) :
    IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j) := by
  refine .mk' (by ext; exact w _) ?_ ?_
  · intro _ φ ψ _ e
    ext x
    obtain ⟨x, rfl⟩ := hj x
    exact ConcreteCategory.congr_hom e x
  · intro D a b e
    have e' (x : R) : a (f x) = b (g x) := ConcreteCategory.congr_hom e x
    have hh : RingHom.ker j ≤ RingHom.ker b.hom := h.trans <| Ideal.map_le_iff_le_comap.mpr <| by
      intro x hx
      change f x = 0 at hx
      change b (g x) = 0
      rw [← e', hx]
      exact map_zero a.hom
    let k := j.liftOfSurjective hj ⟨_, hh⟩
    have kj (y) : k (j y) = b y := j.liftOfSurjective_comp_apply hj ⟨_, hh⟩ _
    refine ⟨ofHom k, ?_, by ext; exact kj _⟩
    ext x
    obtain ⟨x, rfl⟩ := hf x
    change k (i (f x)) = a (f x)
    rw [w, kj, ← e']

namespace AlgebraicGeometry.Scheme.Hom
open OAI.NumberTheory.Transcendence.Analytic
open CommRingCat (ofHom)

variable {X Y S : Scheme.{0}} (f : X ⟶ Y)
  {π : X ⟶ S} {ρ : Y ⟶ S} (e : f ≫ ρ = π) {s : S.pt ℂ}
  (x : π.An s)

/-- Triangular stalk map, as morphism of holomorphic rings. -/
def anMapOs : HolRing.Hom (ρ.AOs (f.an e x)) (π.AOs x) :=
  f.mapAOs (𝟙 _) (by rw [e, Category.comp_id]) _ _ rfl

theorem anMapOs_stalk :
    (f.mapASheaf e).stalk x = (f.anMapOs e x).toRingHom := rfl

local notation "y₀" => f.an e x
local notation "σ" => f.mapOs x.val.support
local notation "τ" => f.anMapOs e x

theorem anMapOs_anOs (r : Y.Os (y₀).val.support) :
    τ (ρ.anOs y₀ r) = π.anOs x (σ r) := by
  exact f.mapAOs_anOs _ _ _ _ _ r

theorem anMapOs_surjective (h : Function.Surjective σ) : Function.Surjective τ :=
  f.mapAOs_surjective_of _ _ _ _ _ h

theorem mapOs_baseOs : (σ).comp (ρ.baseOs y₀) = π.baseOs x := by
  subst π
  exact (f.comp_mapOs' ρ x.val.support _ _ rfl _).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem anMapOs_ker (h : Function.Surjective σ) :
    RingHom.ker (τ).toRingHom = (RingHom.ker σ).map (ρ.anOs y₀) := by
  let I := (RingHom.ker σ).map (ρ.anOs y₀)
  have le : I ≤ RingHom.ker (τ).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change σ r = 0 at hr
    change τ (ρ.anOs y₀ r) = 0
    erw [anMapOs_anOs, hr, map_zero]
  refine le_antisymm ?_ le
  obtain ⟨inst, q, hq⟩ := HolRing.quotient I (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  have hk : RingHom.ker σ ≤ RingHom.ker (q.toRingHom.comp (ρ.anOs y₀)) := by
    intro r hr
    change q (ρ.anOs y₀ r) = 0
    rw [hq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let u := (σ).liftOfSurjective h ⟨_, hk⟩
  have hu (r) : u (σ r) = q (ρ.anOs y₀ r) :=
    (σ).liftOfSurjective_comp_apply h ⟨_, hk⟩ r
  have hv (r) : HolRing.value (u r) = x.val.evalOs r := by
    obtain ⟨r, rfl⟩ := h r
    erw [hu, q.value_apply, value_anOs]
    exact DFunLike.congr_fun (pt.evalOs_pt f x.val) r
  have hb (b) : u (π.baseOs x b) = algebraMap ℂ _ (s.evalOs b) := by
    erw [← f.mapOs_baseOs e, RingHom.comp_apply, hu]
    exact (congrArg q (ρ.anOs_base y₀ b)).trans (q.commutes _)
  have eq : (π.liftAOs x u hv hb).comp τ = q := by
    apply AOs_ext
    intro r
    let l := π.liftAOs x u hv hb
    change l (τ (ρ.anOs y₀ r)) = q (ρ.anOs y₀ r)
    calc
      _ = l (π.anOs x (σ r)) := congrArg l (f.anMapOs_anOs e x r)
      _ = u (σ r) := π.liftAOs_anOs x u hv hb (σ r)
      _ = _ := hu r
  intro a ha
  change τ a = 0 at ha
  suffices q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mp ((hq a).symm.trans this)
  rw [← eq, HolRing.Hom.comp_apply, ha, map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem isPushout_anMapOs (h : Function.Surjective σ) :
    IsPushout (ofHom σ) (ofHom (ρ.anOs y₀)) (ofHom (π.anOs x)) (ofHom (τ).toRingHom) :=
  CommRingCat.isPushout_of_surjective_of_ker _ _ _ _ (fun r ↦ (f.anMapOs_anOs e x r).symm)
    h (f.anMapOs_surjective e x h) (f.anMapOs_ker e x h).le

/-- Reformulation avoiding a definally transported implicit source. -/
theorem isPushout_anOs (h : Function.Surjective σ) :
    IsPushout (ofHom (ρ.anOs y₀))
      (ofHom (f.mapOs' x.val.support _ (show f x.val.support = (y₀).val.support from rfl)))
      (ofHom (τ).toRingHom) (ofHom (π.anOs x)) :=
  (f.isPushout_anMapOs e x h).flip

end AlgebraicGeometry.Scheme.Hom
