import OAI.RepresentationTheory.Algebraic.RationalRep

/-!
Tensor expansions of regular functions give coactions on rational representations.
-/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {O : CoordinateRing X} {P : CoordinateRing Y}

/-- Evaluate a coordinate at a point. -/
def ev (x : X) : O →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp O.val

theorem ev_ext {f g : O} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

theorem poly_ev (f : O) : IsPolynomial O (fun x => ev x f) :=
  IsPolynomial.scalar.mpr f.property

theorem IsPolynomial.coord {f : X → ℂ} (h : IsPolynomial O f) : f ∈ O := scalar.mp h

/-- Pull back coordinates along a regular map. -/
def IsRegular.pull {a : X → Y} (h : IsRegular O P a) : P →ₐ[ℂ] O :=
  ((pre a).comp P.val).codRestrict O (fun f => h f.property)

@[simp] theorem ev_pull {a : X → Y} (h : IsRegular O P a) (f : P) (x : X) :
    ev x (h.pull f) = ev (a x) f := rfl

/-- Evaluate the first factor against a functional. -/
def contractLeft (l : Dual ℂ U) : U ⊗[ℂ] V →ₗ[ℂ] V :=
  TensorProduct.lift (l.smulRight LinearMap.id)

@[simp] theorem contractLeft_tmul (l : Dual ℂ U) (u : U) (v : V) :
    contractLeft l (u ⊗ₜ[ℂ] v) = l u • v :=
  rfl

/-- Evaluate the second factor. -/
def contractRight (l : Dual ℂ V) : U ⊗[ℂ] V →ₗ[ℂ] U :=
  TensorProduct.lift (l.smulRight LinearMap.id).flip

@[simp] theorem prodR_tmul (l : Dual ℂ V) (u : U) (v : V) :
    contractRight l (u ⊗ₜ[ℂ] v) = l v • u :=
  rfl

theorem contractions_commute (l : Dual ℂ U) (r : Dual ℂ V) (x : U ⊗[ℂ] V) :
    l (contractRight r x) = r (contractLeft l x) := by
  induction x with
  | tmul => simp [mul_comm]
  | add _ _ ih ih' => simp [ih, ih']

theorem tensor_split_right {ι : Type} (b : Basis ι ℂ V) (x : U ⊗[ℂ] V) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → x = ∑ i ∈ t, contractRight (b.coord i) x ⊗ₜ[ℂ] b i := by
  induction x with
  | tmul u v =>
    refine ⟨(b.repr v).support, fun t ht => ?_⟩
    simp only [prodR_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    conv => lhs; rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset ht (by simp +contextual)
  | add x y ih ih' =>
    obtain ⟨s, h⟩ := ih
    obtain ⟨t, h'⟩ := ih'
    refine ⟨s ∪ t, fun u hu => ?_⟩
    obtain ⟨hs, ht⟩ := Finset.union_subset_iff.mp hu
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib,
      ← h _ hs, ← h' _ ht]

theorem contractRight_ext {x y : U ⊗[ℂ] V} (h : ∀ r : Dual ℂ V, contractRight r x =
      contractRight r y) :
    x = y := by
  obtain ⟨s, hs⟩ := tensor_split_right (Basis.ofVectorSpace ℂ V) (x-y)
  rw [← sub_eq_zero, hs s (by rfl)]
  simp [h]

theorem sep_ext {ι : Type} {l : ι → Dual ℂ U}
    (sep : ∀ {x y : U}, (∀ i, l i x = l i y) → x = y)
    {x y : U ⊗[ℂ] V} (h : ∀ i, contractLeft (l i) x = contractLeft (l i) y) :
    x = y :=
  contractRight_ext fun r => sep fun i => by rw [contractions_commute, contractions_commute, h]

theorem prodL_ext {x y : U ⊗[ℂ] V} (h : ∀ l : Dual ℂ U, contractLeft l x = contractLeft l y) :
    x = y :=
  sep_ext (l := id) dual_ext h

def evalTensor (x : X) : O ⊗[ℂ] V →ₗ[ℂ] V :=
  contractLeft (ev x).toLinearMap

@[simp] theorem evalTensor_tmul (x : X) (c : O) (v : V) :
    evalTensor x (c ⊗ₜ[ℂ] v) = ev x c • v := rfl

theorem evalTensor_map {a : X → Y} (h : IsRegular O P a) (l : V →ₗ[ℂ] W)
    (t : P ⊗[ℂ] V) (x : X) :
    evalTensor x (TensorProduct.map h.pull.toLinearMap l t) = l (evalTensor (a x) t) := by
  induction t with
  | tmul => simp
  | add _ _ ih ih' => simp [ih, ih']

theorem evalTensor_ext {t u : O ⊗[ℂ] V}
    (h : ∀ x, evalTensor x t = evalTensor x u) : t = u :=
  sep_ext (l := fun x => (ev x).toLinearMap) ev_ext h

theorem poly_readAt (t : O ⊗[ℂ] V) :
    IsPolynomial O (fun x => evalTensor x t) := by
  induction t with
  | tmul c v => exact IsPolynomial.gen c.property v
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'

private theorem evalTensor_injective :
    Function.Injective (LinearMap.pi fun x => (evalTensor x : O ⊗[ℂ] V →ₗ[ℂ] V)) :=
  fun _ _ h => evalTensor_ext (congrFun h)

theorem retract_inj (f : U →ₗ[ℂ] V) (hf : Function.Injective f) :
    ∃ l : V →ₗ[ℂ] U, ∀ x, l (f x) = x := by
  obtain ⟨l, h⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨l, LinearMap.congr_fun h⟩

private theorem exists_tensorOfFun : ∃ l : (X → V) →ₗ[ℂ] O ⊗[ℂ] V,
    ∀ t, l (fun x => evalTensor x t) = t := by
  have h := retract_inj (U := O ⊗[ℂ] V) (V := X → V)
    (LinearMap.pi fun x => evalTensor x) evalTensor_injective
  exact h

/-- Extract a tensor from a polynomial function (off polynomials arbitrary). -/
def tensorOfFun (O : CoordinateRing X) : (X → V) →ₗ[ℂ] O ⊗[ℂ] V :=
  (exists_tensorOfFun (O := O) (V := V)).choose

@[simp] theorem tensorOfFun_evalTensor (t : O ⊗[ℂ] V) :
    tensorOfFun O (fun x => evalTensor x t) = t :=
  (exists_tensorOfFun (O := O) (V := V)).choose_spec t

theorem tensorOfFun_gen (c : O) (v : V) :
    tensorOfFun O (fun x => ev x c • v) = c ⊗ₜ[ℂ] v :=
  tensorOfFun_evalTensor (c ⊗ₜ[ℂ] v)

theorem IsPolynomial.evalTensor_tensorOfFun {f : X → V} (h : IsPolynomial O f) (x : X) :
    evalTensor x (tensorOfFun O f) = f x := by
  induction h with
  | @gen c hc v =>
    rw [show c = fun x => ev x (⟨c, hc⟩ : O) from rfl, tensorOfFun_gen, evalTensor_tmul]
  | @add f g _ _ ih ih' =>
    change evalTensor x (tensorOfFun O (f+g)) = f x + g x
    rw [map_add, map_add, ih, ih']

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Expansion (f : X → V) (c : ι → O) (v : ι → V) : Prop :=
  ∀ x, f x = ∑ i, ev x (c i) • v i

namespace Expansion
variable {f : X → V} {c : ι → O} {v : ι → V}

theorem poly (h : Expansion f c v) : IsPolynomial O f :=
  (IsPolynomial.sum fun i _ => IsPolynomial.gen (c i).property (v i)).congr fun x => (h x).symm

theorem as_tensor (h : Expansion f c v) :
    tensorOfFun O f = ∑ i, c i ⊗ₜ[ℂ] v i :=
  evalTensor_ext fun x => by simp [h.poly.evalTensor_tensorOfFun, h x]

theorem congr (h : Expansion f c v) {f' : X → V} (he : ∀ x, f x = f' x) :
    Expansion f' c v := funext he ▸ h

theorem map (h : Expansion f c v) (l : V →ₗ[ℂ] W) :
    Expansion (fun x => l (f x)) c (fun i => l (v i)) := by
  intro x; simp [h x]

theorem comp (h : Expansion f c v) {a : Y → X} (ha : IsRegular P O a) :
    Expansion (fun y => f (a y)) (fun i => ha.pull (c i)) v :=
  fun y => h (a y)

theorem bilinear {g : X → W} {d : κ → O} {w : κ → W}
    (hf : Expansion f c v) (hg : Expansion g d w) (b : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    Expansion (fun x => b (f x) (g x)) (fun i : ι×κ => c i.1 * d i.2)
      (fun i => b (v i.1) (w i.2)) := by
  intro x
  simp only [hf x, hg x, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, Fintype.sum_prod_type,
    map_mul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem single (c : O) (v : V) :
    Expansion (fun x => ev x c • v) (fun _ : Unit => c) (fun _ => v) := by
  intro; simp

theorem const (O : CoordinateRing X) (v : V) :
    Expansion (fun _ => v) (fun _ : Unit => (1 : O)) (fun _ => v) := by
  intro; simp

theorem add {g : X → V} {d : κ → O} {w : κ → V}
    (hf : Expansion f c v) (hg : Expansion g d w) :
    Expansion (fun x => f x + g x) (Sum.elim c d) (Sum.elim v w) := by
  intro x; simp [Fintype.sum_sum_type, hf x, hg x]

end Expansion

theorem IsPolynomial.expansion {f : X → V} (h : IsPolynomial O f) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → O) (v : ι → V), Expansion f c v := by
  induction h with
  | gen hs v => exact ⟨_,_,_,_, Expansion.single ⟨_,hs⟩ v⟩
  | add _ _ ih ih' =>
    obtain ⟨_, _, _, _, h⟩ := ih
    obtain ⟨_, _, _, _, h'⟩ := ih'
    exact ⟨_, _, _, _, h.add h'⟩

theorem IsPolynomial.finite {f : X → V} (h : IsPolynomial O f) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  obtain ⟨ι, _, c, v, h⟩ := h.expansion
  have le : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (Set.range v) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨x, rfl⟩
      rw [h x]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le le

variable {G : Type} [Group G] {O : CoordinateRing G}

namespace RationalRep
variable (ρ : RationalRep O V)

/-- Coaction, in orbit-expansion order. -/
def coact : V →ₗ[ℂ] O ⊗[ℂ] V :=
  tensorOfFun O ∘ₗ LinearMap.pi ρ.act

@[simp] theorem evalTensor_coact (g : G) (v : V) :
    evalTensor g (ρ.coact v) = ρ g v :=
  (ρ.poly v).evalTensor_tensorOfFun g

/-- Sweedler expansion of coaction. -/
abbrev OrbitExpansion (v : V) (c : ι → O) (w : ι → V) :=
  Expansion (fun g => ρ g v) c w

theorem orbitExpansion (v : V) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → O) (w : ι → V), ρ.OrbitExpansion v c w :=
  (ρ.poly v).expansion

theorem orbitExpansion_iff (v : V) (c : ι → O) (w : ι → V) :
    ρ.OrbitExpansion v c w ↔ ρ.coact v = ∑ i, c i ⊗ₜ[ℂ] w i :=
  ⟨fun h => h.as_tensor, fun h g => by dsimp only; rw [← evalTensor_coact, h]; simp⟩

def orbit (v : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun g => ρ g v)

theorem mem_orbit (v : V) : v ∈ ρ.orbit v :=
  Submodule.subset_span ⟨1, ρ.one v⟩

instance (v : V) : FiniteDimensional ℂ (ρ.orbit v) :=
  (ρ.poly v).finite

theorem stable_orbit (v : V) : ρ.Stable (ρ.orbit v) := by
  intro g
  change _ ≤ (ρ.orbit v).comap (ρ g)
  apply Submodule.span_le.mpr
  rintro _ ⟨g', rfl⟩
  exact Submodule.subset_span ⟨g*g', ρ.mul g g' v⟩

end RationalRep

namespace RationalRep

variable (a : G → Y → Y) (r : IsRegular (O.prod P) P (fun p => a p.1 p.2))

def pullMap (g : G) : P →ₐ[ℂ] P :=
  (r.comp ((IsRegular.const g).pair IsRegular.id)).pull

/-- Transport coordinates. `a` is a right action. -/
def pull (one : ∀ y, a 1 y = y)
    (mul : ∀ g h y, a (g*h) y = a h (a g y)) : RationalRep O P where
  act g := (pullMap a r g).toLinearMap
  one f := ev_ext fun y => congrArg (fun y => ev y f) (one y)
  mul g h f := ev_ext fun y => congrArg (fun y => ev y f) (mul g h y)
  poly f := by
    apply IsPolynomial.comap P.val.toLinearMap Subtype.val_injective
    exact CoordinateRing.curry (r f.property)

end RationalRep

namespace RegularGroup

/-- Right regular action on the coordinate algebra. -/
def right (r : RegularGroup O) : RationalRep O O :=
  RationalRep.pull (fun g h => h*g) (r.reg_mul.comp (IsRegular.snd.pair IsRegular.fst))
    mul_one (fun _ _ _ => (mul_assoc ..).symm)

def left (r : RegularGroup O) : RationalRep O O :=
  RationalRep.pull (fun g h => g⁻¹*h) (r.reg_mul.comp ((r.reg_inv.comp IsRegular.fst).pair
        IsRegular.snd))
    (by simp) (by simp [mul_assoc])

end RegularGroup

/-- Table for the **opposite** coproduct. -/
def CoproductExpansion (f : O) (c d : ι → O) : Prop :=
  ∀ x y : G, ev (y*x) f = ∑ i, ev x (c i) * ev y (d i)

theorem coproductExpansion_iff (r : RegularGroup O) {f : O} {c d : ι → O} :
    CoproductExpansion f c d ↔ r.right.OrbitExpansion f c d := by
  have hact (x y : G) : ev y (r.right.act x f) = ev (y * x) f := rfl
  constructor
  · exact fun h x => ev_ext fun y => by simpa [hact] using h x y
  · exact fun h x y => by simpa [hact] using congrArg (ev y) (h x)

namespace CoproductExpansion
variable {f : O} {c d : ι → O} {g : O} {a b : κ → O}

theorem right_orbitExpansion (h : CoproductExpansion f c d) (r : RegularGroup O) :
    r.right.OrbitExpansion f c d :=
  (coproductExpansion_iff r).mp h

theorem counit_l (h : CoproductExpansion f c d) :
    ∑ i, ev 1 (c i) • d i = f :=
  ev_ext fun x => by simpa using (h 1 x).symm

theorem counit_r (h : CoproductExpansion f c d) :
    ∑ i, ev 1 (d i) • c i = f :=
  ev_ext fun x => by simpa [mul_comm] using (h x 1).symm

theorem pull (h : CoproductExpansion f c d) {H : Type} [Group H] {P : CoordinateRing H}
    (p : H →* G) (r : IsRegular P O p) :
    CoproductExpansion (r.pull f) (fun i => r.pull (c i)) (fun i => r.pull (d i)) := by
  intro x y
  simp [h (p x) (p y)]

theorem one : CoproductExpansion (1 : O) (fun _ : Unit => 1) (fun _ => 1) := by
  intro x y; simp

theorem mul (h : CoproductExpansion f c d) (h' : CoproductExpansion g a b) :
    CoproductExpansion (f*g) (fun i : ι×κ => c i.1 * a i.2)
      (fun i => d i.1 * b i.2) := by
  intro x y
  simp only [map_mul, h x y, h' x y, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

end CoproductExpansion

theorem RegularGroup.coproductExpansion (r : RegularGroup O) (f : O) :
    ∃ (ι : Type) (_ : Fintype ι) (c d : ι → O), CoproductExpansion f c d := by
  obtain ⟨ι, _, c, d, h⟩ := r.right.orbitExpansion f
  exact ⟨_, _, _, _, (coproductExpansion_iff r).mpr h⟩

namespace RationalRep

theorem OrbitExpansion.coact {ρ : RationalRep O V} {v : V} {c : ι → O} {w : ι → V}
    (h : ρ.OrbitExpansion v c w) : ρ.coact v = ∑ i, c i ⊗ₜ[ℂ] w i :=
  (ρ.orbitExpansion_iff ..).mp h

theorem OrbitExpansion.counit {ρ : RationalRep O V} {v : V} {c : ι → O} {w : ι → V}
    (h : ρ.OrbitExpansion v c w) : ∑ i, ev 1 (c i) • w i = v := by
  simpa using (h 1).symm

theorem OrbitExpansion.push {ρ : RationalRep O V} {v : V} {c : ι → O} {w : ι → V}
    (h : ρ.OrbitExpansion v c w) {σ : RationalRep O W} {l : V →ₗ[ℂ] W}
    (hl : ρ.Intertwines σ l) : σ.OrbitExpansion (l v) c (fun i => l (w i)) :=
  (h.map l).congr fun g => hl g v

variable (ρ : RationalRep O V)

private theorem matrixCoefficients_finite [FiniteDimensional ℂ V] (v : V) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → O) (w : ι → V) (d : ι → ι → O),
      ρ.OrbitExpansion v c w ∧ (∀ j, CoproductExpansion (c j) c (fun i => d i j)) ∧
      (∀ i, ρ.OrbitExpansion (w i) (d i) w) := by
  let b := finBasis ℂ V
  let c (u : V) i : O := ⟨_, ((ρ.poly u).map (b.coord i)).coord⟩
  have row (u) : ρ.OrbitExpansion u (c u) b :=
    fun g => (b.sum_repr (ρ g u)).symm
  refine ⟨_, _, c v, b, fun i => c (b i), row v, fun j x y => ?_, fun i => row (b i)⟩
  change b.coord j (ρ (y*x) v) = _
  have hv : ρ x v = _ := row v x
  rw [ρ.mul, hv]
  simp only [map_sum, map_smul]
  rfl

theorem matrixCoefficients (v : V) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → O) (w : ι → V) (d : ι → ι → O),
      ρ.OrbitExpansion v c w ∧ (∀ j, CoproductExpansion (c j) c (fun i => d i j)) ∧
      (∀ i, ρ.OrbitExpansion (w i) (d i) w) := by
  obtain ⟨ι, _, c, w, d, h, hc, hw⟩ :=
    (ρ.sub _ (ρ.stable_orbit v)).matrixCoefficients_finite ⟨v, ρ.mem_orbit v⟩
  exact ⟨_, _, _, _, _, h.push (ρ.maps_sub _ _), hc, fun i => (hw i).push (ρ.maps_sub _ _)⟩

end RationalRep

theorem RegularGroup.matrixCoefficients (r : RegularGroup O) (f : O) :
    ∃ (ι : Type) (_ : Fintype ι) (c d : ι → O) (e : ι → ι → O),
      CoproductExpansion f c d ∧ (∀ j, CoproductExpansion (c j) c (fun i => e i j)) ∧
      (∀ i, CoproductExpansion (d i) (e i) d) := by
  obtain ⟨ι, _, c, d, e, h, hc, hd⟩ := r.right.matrixCoefficients f
  exact ⟨_, _, _, _, _, (coproductExpansion_iff r).mpr h, hc,
      fun i => (coproductExpansion_iff r).mpr (hd i)⟩

end

end OAI.RepresentationTheory.Algebraic

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]

    {X : Type} [AddCommGroup X] [Module ℂ X]

theorem contractRight_map (f : U →ₗ[ℂ] W) (g : V →ₗ[ℂ] X) (r : Dual ℂ X)
    (t : U ⊗[ℂ] V) :
    contractRight r (TensorProduct.map f g t) = f (contractRight (r ∘ₗ g) t) := by
  induction t with
  | tmul => simp
  | add => simp [*]

theorem contractLeft_map (f : U →ₗ[ℂ] W) (g : V →ₗ[ℂ] X) (l : Dual ℂ W)
    (t : U ⊗[ℂ] V) :
    contractLeft l (TensorProduct.map f g t) = g (contractLeft (l ∘ₗ f) t) := by
  induction t with
  | tmul => simp
  | add => simp [*]

theorem tensor_inj {f : U →ₗ[ℂ] W} {g : V →ₗ[ℂ] X}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨p, hp⟩ := retract_inj f hf
  obtain ⟨q, hq⟩ := retract_inj g hg
  apply Function.LeftInverse.injective (g := TensorProduct.map p q)
  intro x
  rw [TensorProduct.map_map, show p ∘ₗ f = LinearMap.id from LinearMap.ext hp,
    show q ∘ₗ g = LinearMap.id from LinearMap.ext hq]
  simp

theorem pseudo_inv (f : U →ₗ[ℂ] V) :
    ∃ p : V →ₗ[ℂ] U, ∀ v ∈ f.range, f (p v) = v := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict f))
  obtain ⟨p, hp⟩ := r.exists_extend
  rw [← hp] at hr
  exact ⟨p, fun v hv => congrArg Subtype.val
    (LinearMap.congr_fun hr ⟨v, hv⟩)⟩

theorem tensor_range (f : U →ₗ[ℂ] W) (g : V →ₗ[ℂ] X) (t : W ⊗[ℂ] X) :
    t ∈ (TensorProduct.map f g).range ↔
    (∀ r, contractRight r t ∈ f.range) ∧ (∀ l, contractLeft l t ∈ g.range) := by
  constructor
  · rintro ⟨_, rfl⟩
    simp only [contractRight_map, contractLeft_map]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · rintro ⟨hf, hg⟩
    obtain ⟨p, hp⟩ := pseudo_inv f
    obtain ⟨q, hq⟩ := pseudo_inv g
    refine ⟨TensorProduct.map p q t, contractRight_ext fun r => ?_⟩
    rw [TensorProduct.map_map, contractRight_map, LinearMap.comp_apply, hp _ (hf _)]
    exact dual_ext fun l => by rw [contractions_commute, contractions_commute]; exact congrArg r (hq _ (hg l))

theorem tensor_sub (S : Submodule ℂ U) (T : Submodule ℂ V) (t : U ⊗[ℂ] V) :
    t ∈ (TensorProduct.map S.subtype T.subtype).range ↔
    (∀ r, contractRight r t ∈ S) ∧ (∀ l, contractLeft l t ∈ T) := by rw [tensor_range]; simp

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}

theorem tensor_inv (α : G → U →ₗ[ℂ] U) (β : H → V →ₗ[ℂ] V)
    (hα : ∀ u, α 1 u = u) (hβ : ∀ v, β 1 v = v)
    {S : Submodule ℂ U} {T : Submodule ℂ V}
    (hs : ∀ u, u ∈ S ↔ ∀ g, α g u = u)
    (ht : ∀ v, v ∈ T ↔ ∀ h, β h v = v)
    (t : U ⊗[ℂ] V) :
    t ∈ (TensorProduct.map S.subtype T.subtype).range ↔
    ∀ g h, TensorProduct.map (α g) (β h) t = t := by
  rw [tensor_sub]
  simp_rw [hs, ht]
  constructor
  · rintro ⟨a, b⟩ g h
    refine contractRight_ext fun r => ?_
    rw [contractRight_map, a]
    exact dual_ext fun l => by rw [contractions_commute,contractions_commute,LinearMap.comp_apply,b]
  · intro a
    refine ⟨fun r g => ?_, fun l h => ?_⟩
    · simpa [contractRight_map, show β 1 = LinearMap.id from LinearMap.ext hβ] using
        congrArg (contractRight r) (a g 1)
    · simpa [contractLeft_map, show α 1 = LinearMap.id from LinearMap.ext hα] using
        congrArg (contractLeft l) (a 1 h)

namespace RationalRep
variable (α : RationalRep O U) (β : RationalRep P V)

def outer : RationalRep (O.prod P) (U ⊗[ℂ] V) :=
  (α.along (.fst _ _) IsRegular.fst).tensor (β.along (.snd _ _) IsRegular.snd)

@[simp] theorem outer_tmul (z : G × H) (u : U) (v : V) :
    α.outer β z (u ⊗ₜ[ℂ] v) = α z.1 u ⊗ₜ[ℂ] β z.2 v := rfl

end RationalRep

end

end OAI.RepresentationTheory.Algebraic
