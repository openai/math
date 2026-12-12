module

public import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-! # Cocycles for a free procyclic quotient

Continuous cocycles with finite coefficients (action through a
profinite degree, cocycle trivial on inertia) are in bijection with
the coefficient group, via evaluation on Frobenius. For abelian coefficients,
the number of cohomology classes is the number of Galois-fixed elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Density

open Filter Multiplicative

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
variable {F : Γ} {I : Subgroup Γ} {Z : Set A} {ρ : Γ → A →* A}

/-- Marked free procyclic quotient of a topological group. -/
structure IsFrob (F : Γ) (I : Subgroup Γ) : Prop where
  dense : Dense {g | ∃ n : ℕ, ∃ i ∈ I, F ^ n * i = g}
  degree : ∃ f : Γ →* Multiplicative ZHat, Continuous f ∧ f F = ofAdd 1 ∧ I ≤ f.ker

/-- Action on a finite subgroup. -/
structure Coeff (I : Subgroup Γ) (Z : Set A) (ρ : Γ → A →* A) : Prop where
  one : (1 : A) ∈ Z
  mul {x y} : x ∈ Z → y ∈ Z → x * y ∈ Z
  inv {x} : x ∈ Z → x⁻¹ ∈ Z
  commute {x y} : x ∈ Z → y ∈ Z → Commute x y
  finite : Z.Finite
  stable (g) {x} : x ∈ Z → ρ g x ∈ Z
  inertia {g x} : g ∈ I → x ∈ Z → ρ g x = x
  smul (g h x) : ρ (g * h) x = ρ g (ρ h x)
  lc (x) : IsLocallyConstant fun g => ρ g x

/-- Continuous unramified cocycle with coefficients in `Z`. -/
structure Cycle (I : Subgroup Γ) (Z : Set A) (ρ : Γ → A →* A) (a : Γ → A) : Prop where
  lc : IsLocallyConstant a
  mem (g) : a g ∈ Z
  cocycle (g h) : a (g * h) = a g * ρ g (a h)
  unram {g} : g ∈ I → a g = 1

lemma IsFrob.induction (h : IsFrob F I) {P : Γ → Prop} (hc : IsClosed {g | P g})
    (hi : ∀ i ∈ I, P i) (hs : ∀ g, P g → P (F * g)) (g) : P g := by
  apply closure_minimal _ hc (h.dense g)
  rintro _ ⟨n, i, hi', rfl⟩
  change P _
  induction n with
  | zero => simpa using hi i hi'
  | succ n ih => simpa [pow_succ', mul_assoc] using hs _ ih

omit [Group Γ] in
private lemma closed_eq {X : Type*} {a b : Γ → X}
    (ha : IsLocallyConstant a) (hb : IsLocallyConstant b) :
    IsClosed {g | a g = b g} :=
  ⟨ha.prodMk hb {p | p.1 ≠ p.2}⟩

theorem Cycle.unique {a b : Γ → A}
    (ha : Cycle I Z ρ a) (hb : Cycle I Z ρ b) (h : IsFrob F I) (he : a F = b F) :
    a = b := by
  refine funext (h.induction (closed_eq ha.lc hb.lc)
    (fun i hi => (ha.unram hi).trans (hb.unram hi).symm) ?_)
  intro g h
  rw [ha.cocycle, hb.cocycle, h, he]

private theorem IsFrob.lift {B : Type*} [Group B] [Finite B] (h : IsFrob F I) (x : B) :
    ∃ f : Γ →* B, IsLocallyConstant f ∧ f F = x ∧ ∀ i ∈ I, f i = 1 := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨d, hc, hd, hi⟩ := h.degree
  refine ⟨(ZHat.powHom x).comp d, (IsLocallyConstant.iff_continuous _).mpr
    ((ZHat.continuous_powHom _).comp hc), ?_, ?_⟩
  · simp only [MonoidHom.comp_apply, hd, ZHat.powHom_ofAdd, ZHat.pow_one]
  · intro i hi'
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hi hi'), map_one]

theorem Coeff.exists_cycle (c : Coeff I Z ρ) (h : IsFrob F I) {z} (hz : z ∈ Z) :
    ∃ a, Cycle I Z ρ a ∧ a F = z := by
  have := c.finite.to_subtype
  let x (y : Z) : Z := ⟨z * ρ F y, c.mul hz (c.stable F y.property)⟩
  have hx : Function.Injective x := by
    intro y y' he
    have := congrArg (ρ F⁻¹) (mul_left_cancel (congrArg Subtype.val he))
    rw [← c.smul, ← c.smul, inv_mul_cancel, c.inertia I.one_mem y.property,
      c.inertia I.one_mem y'.property] at this
    exact Subtype.ext this
  let σ : Equiv.Perm Z := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hx)
  obtain ⟨f, hc, he, hi⟩ := h.lift σ
  have hlc y : IsLocallyConstant (fun g => (f g y).val) := hc.comp (fun u => (u y).val)
  let e : Z := ⟨1, c.one⟩
  have key (y : Z) g : (f g y).val = (f g e).val * ρ g y := by
    refine h.induction (P := fun g => (f g y).val = (f g e).val * ρ g y)
      (closed_eq (hlc y) ((hlc e).mul (c.lc y))) ?_ ?_ g
    · intro i hi'
      rw [hi i hi', Equiv.Perm.one_apply, Equiv.Perm.one_apply, c.inertia hi' y.property, one_mul]
    · intro g ih
      rw [map_mul, he]
      change z * ρ F (f g y) = z * ρ F (f g e) * _
      rw [ih, map_mul, c.smul, mul_assoc]
  refine ⟨_, ⟨hlc e, fun _ => (f _ _).property, ?_, ?_⟩, ?_⟩
  · intro g g'
    rw [map_mul, Equiv.Perm.mul_apply]
    exact key _ _
  · intro i hi'
    rw [hi i hi']
    rfl
  · rw [he]
    change z * ρ F 1 = z
    rw [map_one, mul_one]

def cycles (I : Subgroup Γ) (Z : Set A) (ρ : Γ → A →* A) :=
  {a | Cycle I Z ρ a}

/-- Evaluation is bijective. -/
theorem Coeff.eval (c : Coeff I Z ρ) (h : IsFrob F I) :
    Set.BijOn (fun a => a F) (cycles I Z ρ) Z :=
  ⟨fun _ ha => Cycle.mem ha F, fun _ ha _ hb => Cycle.unique ha hb h,
    fun _ hz => c.exists_cycle h hz⟩

omit [Group Γ] [TopologicalSpace Γ] in section

def twist (ρ : Γ → A →* A) (a : Γ → A) (x : A) (g : Γ) :=
  x⁻¹ * a g * ρ g x

lemma twist_one (ρ : Γ → A →* A) (a : Γ → A) : twist ρ a 1 = a := by
  ext; simp [twist]

lemma twist_mul (ρ : Γ → A →* A) (a : Γ → A) (x y : A) :
    twist ρ a (x * y) = twist ρ (twist ρ a x) y := by
  ext; simp [twist, mul_assoc]

def twisted (Z : Set A) (ρ : Γ → A →* A) (a : Γ → A) :=
  twist ρ a '' Z

end

lemma Cycle.twistBy {a} (ha : Cycle I Z ρ a) (c : Coeff I Z ρ) {x} (hx : x ∈ Z) :
    Cycle I Z ρ (twist ρ a x) where
  mem g := c.mul (c.mul (c.inv hx) (ha.mem g)) (c.stable g hx)
  lc := (ha.lc.comp (x⁻¹ * ·)).mul (c.lc x)
  cocycle := by intro g g'; simp [twist, ha.cocycle, c.smul, mul_assoc]
  unram := by intro g hg; simp [twist, ha.unram hg, c.inertia hg hx]

def classes (I : Subgroup Γ) (Z : Set A) (ρ : Γ → A →* A) :=
  twisted Z ρ '' cycles I Z ρ

namespace Coeff

variable (c : Coeff I Z ρ)
include c

lemma self_twisted (a) : a ∈ twisted Z ρ a :=
  ⟨_, c.one, twist_one ρ a⟩

lemma twisted_eq {a b} : twisted Z ρ a = twisted Z ρ b ↔ b ∈ twisted Z ρ a := by
  refine ⟨fun e => e ▸ c.self_twisted b, ?_⟩
  rintro ⟨x, hx, rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, c.mul (c.inv hx) hy, by rw [← twist_mul, mul_inv_cancel_left]⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, c.mul hx hy, twist_mul ..⟩

lemma twisted_eq_frob {a b} (h : IsFrob F I) (ha : Cycle I Z ρ a) (hb : Cycle I Z ρ b) :
    twisted Z ρ a = twisted Z ρ b ↔ ∃ x ∈ Z, twist ρ a x F = b F := by
  rw [c.twisted_eq]
  refine exists_congr fun x => and_congr_right fun hx =>
    ⟨(congrFun · F), (ha.twistBy c hx).unique hb h⟩

lemma twist_eq_self {a} (h : IsFrob F I) (ha : Cycle I Z ρ a) {x} (hx : x ∈ Z) :
    twist ρ a x = a ↔ ρ F x = x := by
  rw [show twist ρ a x = a ↔ twist ρ a x F = a F from
      ⟨(congrFun · F), (ha.twistBy c hx).unique ha h⟩]
  rw [twist, (c.commute (c.inv hx) (ha.mem _)).eq,
    mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]

/-- Number of classes = number of Frobenius-fixed elements. -/
theorem ncard_classes (h : IsFrob F I) :
    (classes I Z ρ).ncard = {x ∈ Z | ρ F x = x}.ncard := by
  classical
  let C := twisted Z ρ
  have repr s (hs : s ∈ classes I Z ρ) :
      ∃ a, Cycle I Z ρ a ∧ C a = s := hs
  choose! r hr using repr
  have hr' a (ha : Cycle I Z ρ a) : C (r (C a)) = C a := (hr _ ⟨a, ha, rfl⟩).2
  have send a (ha : Cycle I Z ρ a) :
      ∃ x ∈ Z, twist ρ (r (C a)) x = a := c.twisted_eq.mp (hr' a ha)
  choose! f hf using send

  have bij : Set.BijOn (fun p => (f p.1 * p.2, C p.1))
      (cycles I Z ρ ×ˢ {x ∈ Z | ρ F x = x}) (Z ×ˢ classes I Z ρ) := by
    have back a (ha : Cycle I Z ρ a) x (hx : x ∈ Z) (hfx : ρ F x = x) :
        twist ρ (r (C a)) (f a * x) = a := by
      rw [twist_mul, (hf a ha).2, (c.twist_eq_self h ha hx).mpr hfx]
    refine ⟨fun p hp => ⟨c.mul (hf _ hp.1).1 hp.2.1, ⟨_, hp.1, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨ha,hx,hfx⟩ ⟨b,y⟩ ⟨hb,hy,hfy⟩ he
      obtain ⟨em, ec⟩ := Prod.mk.inj he
      have hab := back a ha x hx hfx
      rw [em, ec, back b hb y hy hfy] at hab
      subst b
      exact congrArg _ (mul_left_cancel em)
    · rintro ⟨y,s⟩ ⟨hy,hs⟩
      let a := twist ρ (r s) y
      have ha : Cycle I Z ρ a := (hr s hs).1.twistBy c hy
      have ec : C a = s := (c.twisted_eq.mpr ⟨y,hy,rfl⟩).symm.trans (hr s hs).2
      have hx := c.mul (c.inv (hf a ha).1) hy
      refine ⟨(a,_), ⟨ha, hx, (c.twist_eq_self h ha hx).mp ?_⟩,
        Prod.ext (mul_inv_cancel_left _ _) ec⟩
      nth_rw 1 [← (hf a ha).2]
      rw [← twist_mul, mul_inv_cancel_left, ec]
  have eq := bij.ncard_eq.symm
  rw [Set.ncard_prod, Set.ncard_prod, (c.eval h).ncard_eq] at eq
  exact Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos c.finite).mpr ⟨_, c.one⟩) eq

end Coeff

/-! ## Instances of free procyclic quotients -/

open Arith.Local

lemma IsFrob.local_geo {p : ℕ} [Fact p.Prime] {g : GQp p} (hg : IsGeoFrob g p) :
    IsFrob g (inertia p) where
  dense := unram_factor_dense hg
  degree := by
    refine ⟨(absDegree p)⁻¹, (continuous_absDegree p).inv, ?_, ?_⟩
    · simp [isGeoFrob_abs_iff.mp hg]
    · intro i hi; simp [absDegree_eq_one.mpr hi]

lemma IsFrob.finite_arith (k L : Type*) [Field k] [Finite k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Algebra.IsAlgebraic k L] :
    IsFrob (FiniteFrob.arith k L) ⊥ where
  degree := by
    refine ⟨(FiniteFrob.equiv k L).symm.toMulEquiv.toMonoidHom,
      (FiniteFrob.equiv k L).symm.continuous, ?_, bot_le⟩
    rw [← FiniteFrob.equiv_ofAdd_one]
    exact ContinuousMulEquiv.symm_apply_apply ..
  dense := by
    intro g
    obtain ⟨x,rfl⟩ := (FiniteFrob.equiv k L).surjective g
    obtain ⟨x,rfl⟩ := ofAdd.surjective x
    refine ZHat.denseRange_natCast.induction_on x
      (isClosed_closure.preimage ((FiniteFrob.equiv k L).continuous.comp continuous_ofAdd)) ?_
    intro n
    refine subset_closure ⟨n,1,one_mem _,?_⟩
    simp [FiniteFrob.equiv_ofAdd]

end OAI.NumberTheory.Transcendence.MumfordTate.J.Density
