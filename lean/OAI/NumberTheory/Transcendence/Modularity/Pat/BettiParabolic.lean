module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiSymbols
public import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # Finiteness and parabolic restriction

* At open level, symbols determined by finitely many evaluations, uniformly in coefficients.
* Parabolic classes lift to scalar symbols.
* Consequently parabolic classes at open level over a Noetherian
  ring form a finite module and commute with flat base change.

We prove the lifting by choosing representatives for orbits,
then adjusting by a boundary. For flat base change, parabolic data have
range in a finite module, via the lifting and finite evaluation facts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open GLQr

variable {R S V : Type} [CommRing R] [CommRing S] [AddCommGroup V]
variable {H : Subgroup GLAd}

/-- Universal finite detection, independent of coefficients. -/
def Detects (H : Subgroup GLAd) (B : Finset Ind) : Prop :=
  ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {ρ : Representation R H V} {f}, f ∈ Symbols ρ →
    ∀ A : AddSubgroup V, (∀ k, ∀ v ∈ A, ρ k v ∈ A) →
      (∀ x ∈ B, f x ∈ A) → ∀ x, f x ∈ A

open GLAd
open scoped MatrixGroups

/-- Determination by S-values. -/
private theorem determine {f : Ind → V} (hf : IsSymbol f) (A : AddSubgroup V)
    (h : ∀ g ∈ K, f (sl ModularGroup.S, g) ∈ A) (a : GLQr) (g) :
    f (a, g) ∈ A := by
  have hsl (x : SL(2, ℤ)) : ∀ g ∈ K, f (sl x, g) ∈ A := by
    have hx : x ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact h
      · intro g _
        rw [hf.upper]
        · exact A.zero_mem
        · rw [sl_entry]; simp [ModularGroup.T]
    | one => simp [hf.one]
    | mul x y _ _ ix iy =>
      intro g hg
      rw [map_mul, hf.mul]
      exact A.add_mem (ix _ (K.mul_mem (ad_sl_mem _) hg)) (iy _ hg)
    | inv x _ ix =>
      intro g hg
      rw [map_inv, hf.inv]
      exact A.neg_mem (ix _ (K.mul_mem (K.inv_mem (ad_sl_mem _)) hg))
  obtain ⟨b, hb, gb⟩ := exists_upper g
  obtain ⟨c, hc, gc⟩ := exists_upper (ad a * g)

  obtain ⟨x, hx⟩ := (ad_mem_K (c * a * b⁻¹)).mp (by
    simpa [mul_assoc] using K.mul_mem gc (K.inv_mem gb))
  have e := hf.mul (sl x) b g
  rw [show sl x * b = c * a by rw [hx, inv_mul_cancel_right],
    hf.mul, hf.upper _ _ hc, hf.upper _ _ hb, zero_add, add_zero] at e
  rw [e]
  exact hsl x _ gb

open scoped Topology in
theorem exists_detects (h : IsOpen (H : Set GLAd)) :
    ∃ B, Detects H B := by
  classical
  obtain ⟨T, -, hT⟩ := co_K.isCompact.elim_nhds_subcover (fun t => {g | t⁻¹ * g ∈ H})
    (fun t _ => (h.preimage (continuous_const.mul continuous_id')).mem_nhds (by simp))
  refine ⟨T.image (fun t => (sl ModularGroup.S, t)), ?_⟩
  intro R V _ _ _ ρ f hf A hA hfA
  rintro ⟨a, g⟩
  refine determine hf.1 A (fun y hy => ?_) a g
  obtain ⟨t, ht, he⟩ := Set.mem_iUnion₂.mp (hT hy)
  let k : H := ⟨t⁻¹ * y, he⟩
  rw [show y = t * k.val by simp [k], hf.2]
  exact hA _ _ (hfA _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))

variable [Module R V]

namespace Detects

variable {B : Finset Ind} {ρ : Representation R H V} {f : Ind → V}

theorem zero (h : Detects H B) (hf : f ∈ Symbols ρ) (hz : ∀ x ∈ B, f x = 0) :
    f = 0 :=
  funext (h hf ⊥ (by simp) hz)

theorem eq (h : Detects H B) (hf : f ∈ Symbols ρ) {g} (hg : g ∈ Symbols ρ)
    (e : ∀ x ∈ B, f x = g x) : f = g :=
  sub_eq_zero.mp <| h.zero ((Symbols ρ).sub_mem hf hg) fun x hx => sub_eq_zero.mpr (e x hx)

theorem injective (h : Detects H B) (τ : Representation R H V) :
    Function.Injective ((LinearMap.funLeft R V (Subtype.val : B → Ind)).comp (Symbols τ).subtype) :=
  fun f g e => Subtype.ext <| h.eq f.prop g.prop fun x hx => congrFun e ⟨x, hx⟩

end Detects

theorem symbols_finite [IsNoetherianRing R] [Module.Finite R V]
    (h : IsOpen (H : Set GLAd)) (ρ : Representation R H V) :
    Module.Finite R (Symbols ρ) := by
  obtain ⟨B, hB⟩ := exists_detects h
  exact Module.Finite.of_injective _ (hB.injective ρ)

theorem Detects.descend {B : Finset Ind} (h : Detects H B)
    {W : Type} [AddCommGroup W] [Module S W]
    (ρ : Representation R H V) {τ : Representation S H W}
    {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) (hi : ∀ k v, i (ρ k v) = τ k (i v)) (inj : Function.Injective i)
    {f} (hf : f ∈ Symbols τ)
    (hl : ∀ x ∈ B, f x ∈ Set.range i) :
    ∃ g ∈ Symbols ρ, i ∘ g = f := by
  have hr : ∀ x, f x ∈ Set.range i :=
    h hf (AddMonoidHomClass.toAddMonoidHom i).range
      (fun k _ ⟨v, e⟩ => ⟨_, (hi k v).trans (congrArg _ e)⟩) hl
  choose g hg using hr
  have e : i ∘ g = f := funext hg
  exact ⟨g, (map_mem_symbols_iff _ hi inj).mp (e.symm ▸ hf), e⟩

/-! ## Twisted loop/path decomposition

A concrete two-sided variant of the Shapiro idea (cf.
`Arith.FunctionCocycle` for permutation coefficients). Here we need
twisted coefficients, the right-level action, formulas for
actual cocycles, and boundaries relative to subgroups with control
of values in a submodule.
-/

variable {A : Subgroup GLQr} {D : Set GLAd}

def Meets (A : Subgroup GLQr) (H : Subgroup GLAd) (D : Set GLAd) : Prop :=
  ∀ g, ∃ r ∈ D, ∃ p ∈ A, g⁻¹ * ad p * r ∈ H

theorem meets_univ (A H) : Meets A H Set.univ :=
  fun g => ⟨g, trivial, 1, A.one_mem, by simp⟩

/-- Anchors and paths. -/
structure Route (A : Subgroup GLQr) (H : Subgroup GLAd) (D : Set GLAd) where
  r : GLAd → GLAd
  mem (g) : r g ∈ D
  left {a} (ha : a ∈ A) (g) : r (ad a * g) = r g
  right (g) (h : H) : r (g * h) = r g
  p : GLAd → GLQr
  inside (g) : p g ∈ A
  here (g) : g⁻¹ * ad (p g) * r g ∈ H
  rel (g) (h : H) : p (g * h) = p g

theorem Meets.route (h : Meets A H D) : Nonempty (Route A H D) := by
  let P (g : GLAd) r (p : GLQr) := p ∈ A ∧ g⁻¹ * ad p * r ∈ H
  let r g := Classical.epsilon (fun r => r ∈ D ∧ ∃ p, P g r p)
  have spec (g) : r g ∈ D ∧ ∃ p, P g (r g) p := Classical.epsilon_spec (h g)
  have right (g) (l : H) : P (g * l) = P g := by
    funext x p; simp [P, mul_assoc, H.mul_mem_cancel_left (H.inv_mem l.prop)]
  have rr (g) (l : H) : r (g * l) = r g := by unfold r; rw [right]
  let p g := Classical.epsilon (P g (r g))
  have ps (g) : P g (r g) (p g) := Classical.epsilon_spec (spec g).2
  refine ⟨⟨r, fun g => (spec g).1, ?_, rr, p,
    fun g => (ps g).1, fun g => (ps g).2, fun g l => by unfold p; rw [rr, right]⟩⟩
  intro a ha g
  apply congrArg Classical.epsilon
  funext x
  congr 1
  apply propext
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨a⁻¹ * z, A.mul_mem (A.inv_mem ha) hz, by simpa [mul_assoc] using e⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨a * z, A.mul_mem ha hz, by simpa [mul_assoc] using e⟩

variable {ρ : Representation R H V} {c : Ind → V}

omit [Module R V] in
def diff (b : GLAd → V) : Ind → V :=
  fun y => b (ad y.1 * y.2) - b y.2

omit [Module R V] in
theorem diff_cocycle (b : GLAd → V) : IsCocycle (diff b) :=
  ⟨by simp [diff, mul_assoc]⟩

def Potential (ρ : Representation R H V) (b : GLAd → V) : Prop :=
  ∀ g (k : H), b (g * k) = ρ k⁻¹ (b g)

theorem Potential.level {b} (hb : Potential ρ b) : IsLevel ρ (diff b) :=
  fun _ _ _ => by simp [diff, ←mul_assoc, hb _ _]

def LoopLaw (ρ : Representation R H V) (g : GLAd) (d : GLQr → V) : Prop :=
  ∀ a ∈ loop H g, ∀ b, ∀ hb : b ∈ loop H g,
    d (a * b) = ρ (turn H g ⟨b, hb⟩)⁻¹ (d a) + d b

theorem IsCocycle.loopLaw (hc : IsCocycle c) (hl : IsLevel ρ c) (g) :
    LoopLaw ρ g (fun a => c (a, g)) := by
  intro a _ b hb
  dsimp only
  rw [hc.mul, show ad b * g = _ from arr_turn ⟨_, hb⟩, hl]

namespace Route

variable (t : Route A H D)

def k (g : GLAd) : H := ⟨_, t.here g⟩

theorem k_val (g) : (t.k g).val = g⁻¹ * ad (t.p g) * t.r g := rfl

theorem arrive (g) : ad (t.p g) * t.r g = g * t.k g := by
  simp [k_val, mul_assoc]

theorem k_right (g) (l : H) : t.k (g * l) = l⁻¹ * t.k g :=
  Subtype.ext (by simp [k_val, t.right, t.rel, mul_assoc])

def wind (a : GLQr) (g : GLAd) : GLQr :=
  (t.p (ad a * g))⁻¹ * a * t.p g

theorem wind_mul (a b g) :
    t.wind (a * b) g = t.wind a (ad b * g) * t.wind b g := by
  simp [wind, mul_assoc]

variable {a : GLQr}

theorem wind_inside (ha : a ∈ A) (g) : t.wind a g ∈ A :=
  A.mul_mem (A.mul_mem (A.inv_mem (t.inside _)) ha) (t.inside _)

theorem wind_arrive (ha : a ∈ A) (g) :
    ad (t.wind a g) * t.r g = t.r g * ((t.k (ad a * g))⁻¹ * t.k g).val := by
  simp [wind, k_val, t.left ha, mul_assoc]

theorem wind_loop (ha : a ∈ A) (g) : t.wind a g ∈ loop H (t.r g) := by
  rw [mem_loop, mul_assoc, t.wind_arrive ha, inv_mul_cancel_left]
  exact Subtype.property _

theorem wind_turn (ha : a ∈ A) (g) :
    turn H (t.r g) ⟨_, t.wind_loop ha g⟩ = (t.k (ad a * g))⁻¹ * t.k g :=
  Subtype.ext (by rw [turn_val, mul_assoc, t.wind_arrive ha, inv_mul_cancel_left])

def path (ρ : Representation R H V) (d : Ind → V) (g : GLAd) : V :=
  ρ (t.k g) (d (t.p g, t.r g))

theorem potential_path (d : Ind → V) : Potential ρ (t.path ρ d) :=
  fun _ _ => by simp [path, k_right, t.rel, t.right]

/-- Induction along paths from arbitrary loop data at the anchors. -/
def extend (ρ : Representation R H V) (d : Ind → V) : Ind → V :=
  fun y => ρ (t.k y.2) (d (t.wind y.1 y.2, t.r y.2))

theorem extend_level (d : Ind → V) : IsLevel ρ (t.extend ρ d) :=
  fun _ _ _ => by simp [extend, k_right, t.right, wind, ←mul_assoc, t.rel]

/-- The key formula: anchor loop plus path boundary. -/
theorem decompose (hc : IsCocycle c) (hl : IsLevel ρ c)
    (ha : a ∈ A) (g) :
    c (a, g) = t.extend ρ c (a, g) + diff (t.path ρ c) (a, g) := by
  have e := congrArg (ρ (t.k g)) (hc.mul (t.p (ad a * g)) (t.wind a g) (t.r g))
  rw [show t.p (ad a * g) * t.wind a g = a * t.p g by simp [wind, mul_assoc],
    hc.mul, t.arrive, t.wind_arrive ha, hl, hl, map_add, map_add,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  conv_rhs at e =>
    enter [1]; rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left, inv_inv]
  simp only [extend, diff, path, t.left ha]
  rw [←add_sub_assoc, eq_sub_iff_add_eq, e, add_comm]

theorem extend_cocycle (u : Route ⊤ H D)
    (laws : ∀ x ∈ D, LoopLaw ρ x (fun a => c (a, x))) :
    IsCocycle (u.extend ρ c) := by
  constructor
  intro a b g
  have ha := u.wind_loop (a := a) trivial (ad b * g)
  rw [u.left trivial] at ha
  have e := laws _ (u.mem g) _ ha _ (u.wind_loop (a := b) trivial g)
  dsimp only at e
  simp only [extend, wind_mul, u.left trivial]
  rw [e, u.wind_turn trivial, map_add, ← Module.End.mul_apply, ←map_mul, mul_inv_rev,
    mul_inv_cancel_left, inv_inv]

end Route

/-- Boundary criterion by loop restriction. Includes value control. -/
theorem exists_potential
    (hd : Meets A H D)
    (hc : IsCocycle c) (hl : IsLevel ρ c)
    (U : Submodule R V) (stable : ∀ k, ∀ v ∈ U, ρ k v ∈ U)
    (inside : ∀ a ∈ A, ∀ g, c (a, g) ∈ U)
    (hloop : ∀ g ∈ D, ∃ v ∈ U, ∀ a ∈ A, ∀ ha : a ∈ loop H g,
      c (a, g) = ρ (turn H g ⟨a, ha⟩)⁻¹ v - v) :
    ∃ b, Potential ρ b ∧ (∀ g, b g ∈ U) ∧
      ∀ a ∈ A, ∀ g, c (a, g) = diff b (a, g) := by
  obtain ⟨t⟩ := hd.route
  choose! v hv e using hloop
  let d (y : Ind) := v y.2 + c y
  refine ⟨_, t.potential_path d, fun g => stable _ _ (U.add_mem
    (hv _ (t.mem g)) (inside _ (t.inside _) _)), ?_⟩

  intro a ha g
  rw [t.decompose hc hl ha]
  simp only [Route.extend, diff, Route.path, d, t.left ha, map_add]
  rw [e _ (t.mem g) _ (t.wind_inside ha g) (t.wind_loop ha g), t.wind_turn ha,
    map_sub, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left, inv_inv]
  exact sub_add_sub_comm ..

theorem potential_of_zero_loops
    (hc : IsCocycle c) (hl : IsLevel ρ c)
    (hloop : ∀ a ∈ A, ∀ g, a ∈ loop H g → c (a, g) = 0) :
    ∃ b, Potential ρ b ∧ ∀ a ∈ A, ∀ g, c (a, g) = diff b (a, g) := by
  obtain ⟨b, hb, -, e⟩ := exists_potential (meets_univ A H) hc hl ⊤
    (by simp) (by simp) (fun _ _ => ⟨0, trivial, fun a ha hlo => by simp [hloop a ha _ hlo]⟩)
  exact ⟨_, hb, e⟩

/-- Lift actual cocycles if able to lift loop data. -/
theorem lift_of_loop
    {W : Type} [AddCommGroup W] [Module S W]
    {τ : Representation S H W} (i : V →+ W)
    (hi : ∀ k v, i (ρ k v) = τ k (i v)) (surj : Function.Surjective i)
    {d} (hd : IsCocycle d) (hl : IsLevel τ d)
    (hD : Meets ⊤ H D)
    (lift : ∀ g ∈ D, ∃ x, LoopLaw ρ g x ∧ ∀ a ∈ loop H g, i (x a) = d (a, g)) :
    ∃ c, IsCocycle c ∧ IsLevel ρ c ∧ i ∘ c = d := by
  obtain ⟨t⟩ := hD.route
  choose! x law ex using lift
  let y (j : Ind) := x j.2 j.1
  choose z ez using fun j => surj (d j)
  refine ⟨_, (t.extend_cocycle (c := y) law).add (diff_cocycle (t.path ρ z)),
    (t.extend_level _).add (t.potential_path _).level, ?_⟩
  funext ⟨a, g⟩
  rw [t.decompose hd hl trivial]
  simp [Route.extend, diff, Route.path, hi, ez, y,
    ex _ (t.mem g) _ (t.wind_loop (a := a) trivial g)]

/-- Upper triangular subgroup. -/
def upper : Subgroup GLQr :=
  (G2.B ℚ).comap GL(2, ℚ)⁺.subtype

theorem mem_upper {a : GLQr} : a ∈ upper ↔ a.val 1 0 = 0 := G2.mem_B ℚ _

theorem symbol_of_potential
    (hc : IsCocycle c) (hl : IsLevel ρ c)
    {b} (hb : Potential ρ b)
    (e : ∀ a ∈ upper, ∀ g, c (a, g) = diff b (a, g)) :
    c - diff b ∈ Symbols ρ :=
  ⟨⟨(cocycles R V).toSubmodule.sub_mem hc (diff_cocycle b),
    fun _ _ ha => sub_eq_zero.mpr (e _ (mem_upper.mpr ha) _)⟩, (level ρ).sub_mem hl hb.level⟩

/-! ## Scalar restriction -/

theorem Scalar.kernel
    (z : Scalar H R) (hz : Scalar.restrict z = 0) :
    ∃ b, (∀ g, ∀ k ∈ H, b (g * k) = b g) ∧
      (∀ a ∈ upper, ∀ g, b (ad a * g) = b g) ∧ z.val = diff b := by
  obtain ⟨b, hb, e⟩ := potential_of_zero_loops (A := ⊤) z.prop.1.toIsCocycle z.prop.2
    (fun a _ g ha => by rw [← Scalar.restrict_apply _ ha, hz]; rfl)
  refine ⟨b, fun g _ hk => hb g ⟨_, hk⟩, fun a ha g => sub_eq_zero.mp ?_,
    funext fun ⟨a, g⟩ => e a trivial g⟩
  exact (e a trivial g).symm.trans (IsSymbol.upper z.prop.1 _ _ (mem_upper.mp ha))

theorem Scalar.restrict_surjective :
    Function.Surjective (Scalar.restrict (K := H) (R := R)) := by
  obtain ⟨t⟩ := (meets_univ ⊤ H).route
  intro z
  let τ := Representation.trivial R H R
  let c := t.extend τ z.val
  have hc : IsCocycle c := t.extend_cocycle
    (fun _ _ _ ha _ hb => z.prop.mul ha hb)
  have hl : IsLevel τ c := t.extend_level _
  have loop_eq (a g) (ha : a ∈ loop H g) :
      c (a, g) = z.val (a, g) := by
    change z.val (t.wind a g, t.r g) = _
    rw [← z.prop.conj (t.wind_loop trivial g) (t.p g),
      t.arrive, Route.wind, show ad a * g = _ from arr_turn ⟨_, ha⟩, t.rel]

    simpa [mul_assoc] using z.prop.level ha _ (t.k g).prop
  obtain ⟨b, hb, e⟩ := potential_of_zero_loops (A := upper) hc hl (fun a ha g hlo =>
    (loop_eq _ _ hlo).trans (z.prop.toParData.upper hlo (mem_upper.mp ha)))
  refine ⟨⟨_, symbol_of_potential hc hl hb e⟩, Par.ext fun g a ha => ?_⟩
  rw [restrict_apply _ ha]
  change c (a, g) - (b (ad a * g) - b g) = _
  rw [loop_eq _ _ ha, show ad a * g = _ from arr_turn ⟨_, ha⟩,
    show b (g * _) = b g from hb g _, sub_self, sub_zero]

/-! ## Base change -/

open TensorProduct
namespace Par

theorem finite [IsNoetherianRing R] (h : IsOpen (H : Set GLAd)) :
    Module.Finite R (Par H R) := by
  have : Module.Finite R (Scalar H R) := symbols_finite h _
  exact Module.Finite.of_surjective _ Scalar.restrict_surjective

variable [Algebra R S]

private theorem values (h : IsOpen (H : Set GLAd)) (z : Par H S) :
    ∃ P : Submodule R S, Module.Finite R P ∧ ∀ x, z.val x ∈ P := by
  obtain ⟨c, rfl⟩ := Scalar.restrict_surjective z
  obtain ⟨B, hB⟩ := exists_detects h
  let P := Submodule.span R (c.val '' (B : Set Ind))
  have hr : ∀ x, c.val x ∈ P := hB c.prop P.toAddSubgroup (fun _ _ hz => hz)
    (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩)
  refine ⟨P, Module.Finite.span_of_finite R (B.finite_toSet.image _), ?_⟩
  rintro ⟨a, g⟩
  by_cases ha : a ∈ loop H g
  · rw [Scalar.restrict_apply _ ha]
    exact hr _
  rw [(Scalar.restrict c).prop.support ha]
  exact P.zero_mem

variable (H R S) in
def baseChange : S ⊗[R] Par H R →ₗ[S] Par H S :=
  LinearMap.liftBaseChange S
    { toFun := Par.map (algebraMap R S)
      map_add' := map_add _
      map_smul' := fun r z => by simp }

theorem baseChange_tmul (s : S) (z : Par H R) :
    baseChange R S H (s ⊗ₜ z) = s • Par.map (algebraMap R S) z :=
  LinearMap.liftBaseChange_tmul ..

variable [IsNoetherianRing R] [Module.Flat R S]

private theorem decomp (P : Submodule R S) [Module.Finite R P] :
    ∃ n, ∃ f : Fin n → (P →ₗ[R] R), ∃ s : Fin n → S,
      ∀ x : P, x.val = ∑ i, f i x • s i := by
  let := Module.finitePresentation_of_finite R P
  obtain ⟨n, u, v, e⟩ := Module.Flat.exists_factorization_of_finitePresentation P.subtype
  let b : Module.Basis (Fin n) R (Fin n →₀ R) := Finsupp.basisSingleOne
  refine ⟨n, fun i => (b.coord i).comp u, fun i => v (b i), fun x => ?_⟩
  change P.subtype x = ∑ i, b.repr (u x) i • v (b i)
  rw [e]
  simp_rw [← map_smul, ← map_sum, b.sum_repr]
  rfl

theorem surj (h : IsOpen (H : Set GLAd)) :
    Function.Surjective (baseChange R S H) := by
  intro z
  obtain ⟨P, hP, hz⟩ := values (R := R) h z
  let v x : P := ⟨_, hz x⟩
  have hv : IsPar H v := IsPar.of_injective P.subtype P.subtype_injective z.prop
  obtain ⟨n, f, s, e⟩ := decomp P
  let d (i) : Par H R := ⟨_, hv.map (f i)⟩
  refine ⟨∑ i, s i ⊗ₜ d i, ?_⟩
  refine Subtype.ext (funext fun x => ?_)
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) (e (v x)).symm
  intro i _
  rw [baseChange_tmul, Submodule.coe_smul_of_tower, Pi.smul_apply, map_apply,
    smul_eq_mul, mul_comm, Algebra.smul_def]
  rfl

private theorem sum_kernel {J : Type} [Fintype J] (a : J → S) (d : J → Par H R)
    (h : baseChange R S H (∑ j, a j ⊗ₜ d j) = 0) :
    ∑ j, a j ⊗ₜ[R] d j = 0 := by
  let P := Submodule.span R (Set.range a)
  let v (j) : P := ⟨a j, Submodule.subset_span (Set.mem_range_self _)⟩
  have e (x) : ∑ j, (d j).val x • v j = 0 := by
    refine Subtype.ext (Eq.trans ?_ (congrFun (congrArg Subtype.val h) x))
    rw [map_sum, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [baseChange_tmul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply,
      map_apply, Algebra.smul_def, smul_eq_mul, mul_comm]
  have : Module.Finite R P := Module.Finite.span_of_finite R (Set.finite_range _)
  obtain ⟨n, f, s, dec⟩ := decomp P
  have vanish (i) : ∑ j, f i (v j) • d j = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    simpa [mul_comm] using congrArg (f i) (e x)
  change ∑ j, (v j).val ⊗ₜ[R] d j = 0
  simp_rw [dec, sum_tmul, smul_tmul]
  rw [Finset.sum_comm]
  simp_rw [← tmul_sum, vanish, tmul_zero, Finset.sum_const_zero]

theorem inj : Function.Injective (baseChange R S H) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨T, rfl⟩ := x.exists_finset
  rw [← T.sum_attach]
  exact sum_kernel (fun j : T => j.val.1) (fun j => j.val.2)

/-- Flat base change. -/
def tensorIso (H : Subgroup GLAd) (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Module.Flat R S] (h : IsOpen (H : Set GLAd)) :
    S ⊗[R] Par H R ≃ₗ[S] Par H S :=
  LinearEquiv.ofBijective (baseChange R S H) ⟨inj, surj h⟩

theorem tensorIso_tmul (h : IsOpen (H : Set GLAd)) (s : S) (z : Par H R) :
    tensorIso H R S h (s ⊗ₜ z) = s • Par.map (algebraMap R S) z :=
  baseChange_tmul ..

end Par

end OAI.NumberTheory.Transcendence.Modularity.Pat
