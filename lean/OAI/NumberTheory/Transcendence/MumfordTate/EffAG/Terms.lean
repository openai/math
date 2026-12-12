module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolicFinite

/-! # Symbolic terms (ring elements)

A term is given by a graph: `x` is symbolically known if we can compute
equality to a formal variable. There is no requirement of an actual
polynomial term; e.g., given a unit we can compute its inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable {R A : Type} [CommRing R] [CommRing A] [ERep R]
variable {ρ : R →+* A}

/-- Graph description of a symbolic ring element. -/
def kT (G : Ctx ρ) (x : A) : ETask :=
  ⟨(ALL y, kP (G.push y) (x = y)).criterion⟩

lemma kT_eq (G : Ctx ρ) (x : A) :
    kT G x = (ALL y, kP (G.push y) (x = y)) :=
  rfl

/-- Tuple of symbolic ring elements. -/
def kTuple {ι : Sort*} [ERep ι] (G : Ctx ρ) (a : ι → A) : ETask :=
  INPUT i, kT G (a i)

/-- Symbolically known ring homomorphism. -/
def kBase {S : Type} [CommRing S] [ERep S] (G : Ctx ρ) (σ : S →+* A) : ETask :=
  INPUT s, kT G (σ s)

end

lemma wkT :
    Can (SYMB R A ρ G, ALL x, kT G x ⟶ₑ EXTENDING G H, kT H x) := by
  simp only [kT_eq]
  eff_intro' R A ρ G x H y
  eff_apply wkP R A ρ (G.push y)
  · eff
  · eff [ext_lift]

@[scoped effect low] lemma snocT :
    Can (SYMB R A ρ G, ALL x, kT G x ⟶ₑ IDX ι, ALL a : ι → A, kT (G.snoc a) x) := by
  eff_intro' R A ρ G x ι a
  eff_apply wkT R A ρ G <;> eff

lemma wkTuple :
    Can (SYMB R A ρ G, ALL (ι : Sort*) [ERep ι] (a : ι → A), kTuple G a ⟶ₑ
      EXTENDING G H, kTuple H a) := by
  eff_intro' R A ρ G ι a H i
  eff_apply wkT R A ρ G <;> eff

lemma wkBase :
    Can (SYMB R A ρ G, RR S, ALL σ : S →+* A, kBase G σ ⟶ₑ
      EXTENDING G H, kBase H σ) := by
  eff_intro' R A ρ G S σ H i
  eff_apply wkT R A ρ G <;> eff

@[scoped effect] lemma eqT :
    Can (SYMB R A ρ G, ALL x y, kT G x ⟶ₑ kT G y ⟶ₑ kP G (x = y)) := by
  simp only [kT_eq]
  eff_intro' R A ρ G x y
  eff_kvia ∃ z, x = z ∧ y = z
  · eff [scalar_existsP]
  · simp [eq_comm]

@[scoped effect] lemma eqTuple :
    Can (SYMB R A ρ G, ALL (ι : Type*) [ERep ι] (a b : ι → A), listAll ι ⟶ₑ
      kTuple G a ⟶ₑ kTuple G b ⟶ₑ kP G (a = b)) := by
  eff_intro' R A ρ G ι a b
  rw [funext_iff]
  eff

lemma withRingP :
    Can (SYMB R A ρ G, ALL p, (enumRing R ⟶ₑ kP G p) ⟶ₑ kP G p) := by
  simp only [kP_eq]; eff

lemma withRingT :
    Can (SYMB R A ρ G, ALL x, (enumRing R ⟶ₑ kT G x) ⟶ₑ kT G x) := by
  simp only [kT_eq,kP_eq]; eff

open MvPolynomial

lemma polyVarT :
    Can (SYMB R A ρ G, INPUT p : MvPolynomial G.I R, kT G (eval₂ ρ G.val p)) := by
  simp only [kT_eq]
  eff_intro' R A ρ G p y
  eff_apply withRingP
  eff_intro _
  eff_kvia holds (equations [rename Sum.inl p - X (.inr ())]) ρ (G.push y).val
  · eff [holdsP]
  · simp [holds_equations,eval₂_sub,eval₂_rename,sub_eq_zero,Ctx.snoc]

@[scoped effect] lemma varT :
    Can (SYMB R A ρ G, INPUT i, kT G (G.val i)) := by
  eff_intro' R A ρ G i
  eff_apply withRingT
  eff_intro _
  rw [← eval₂_X ρ G.val]
  eff [polyVarT]

@[scoped effect] lemma ownBase :
    Can (SYMB R A ρ G, kBase G ρ) := by
  eff_intro' R A ρ G r
  rw [← eval₂_C ρ G.val]
  eff [polyVarT]

/-! ## Quantifier rules for `eff`

Fresh variables are available symbolically. For convenience we provide
their computation in every extension; then the local hypothesis can apply
directly even under further binders.
-/

lemma varsTuple :
    Can (SYMB R A ρ G, IDX ι, ALL a : ι → A,
      EXTENDING (G.snoc a) H, kTuple H a) := by
  eff_intro' R A ρ G ι a
  eff_apply wkTuple R A ρ (G.snoc a) ι a
  eff_intro i
  eff_change kT (G.snoc a) ((G.snoc a).val (.inr i))
  eff

lemma varsPush :
    Can (SYMB R A ρ G, ALL x, EXTENDING (G.push x) H, kT H x) := by
  eff_intro' R A ρ G x H
  eff_apply varsTuple R A ρ G Unit (fun _ => x) H ()
  · eff
  · eff

@[scoped effect] lemma tupleExistsP :
    Can (SYMB R A ρ G, FIN ι, ALL p : (ι → A) → Prop,
      (ALL a, (EXTENDING (G.snoc a) H, kTuple H a) ⟶ₑ kP (G.snoc a) (p a)) ⟶ₑ
      kP G (∃ a, p a)) := by
  eff_intro' R A ρ G ι p +alg
  eff_apply existsP
  · eff
  · eff_intro a
    eff_apply alg a
    eff_apply varsTuple

@[scoped effect] lemma tupleForallS :
    Can (SYMB R A ρ G, FIN ι, ALL p : (ι → A) → Prop,
      (ALL a, (EXTENDING (G.snoc a) H, kTuple H a) ⟶ₑ kS (G.snoc a) (p a)) ⟶ₑ
      kS G (∀ a, p a)) := by
  eff_intro' R A ρ G ι p +alg
  eff_apply forallS
  · eff
  · eff_intro a
    eff_apply alg a
    eff_apply varsTuple

@[scoped effect] lemma termExistsP :
    Can (SYMB R A ρ G, ALL p : A → Prop,
      (ALL x, (EXTENDING (G.push x) H, kT H x) ⟶ₑ kP (G.push x) (p x)) ⟶ₑ
      kP G (∃ x, p x)) := by
  eff_intro' R A ρ G p +alg
  eff_apply scalar_existsP
  eff_intro x
  eff_apply alg x
  eff_apply varsPush

@[scoped effect] lemma termForallS :
    Can (SYMB R A ρ G, ALL p : A → Prop,
      (ALL x, (EXTENDING (G.push x) H, kT H x) ⟶ₑ kS (G.push x) (p x)) ⟶ₑ
      kS G (∀ x, p x)) := by
  eff_intro' R A ρ G p +alg
  eff_apply scalar_forallS
  eff_intro x
  eff_apply alg x
  eff_apply varsPush

/-- Useful introduction rule for computing terms via graphs. -/
lemma graphT :
    Can (SYMB R A ρ G, ALL x,
      (ALL y, (EXTENDING (G.push y) H, kT H y) ⟶ₑ kP (G.push y) (x = y)) ⟶ₑ kT G x) := by
  eff_intro' R A ρ G x +alg
  rw [kT_eq]; eff_intro y
  eff_apply alg y; eff_apply varsPush

/-! ## Ring operations -/

lemma polySnoc :
    Can (SYMB R A ρ G, IDX ι, INPUT p : MvPolynomial ι R,
      ALL a : ι → A, kT (G.snoc a) (eval₂ ρ a p)) := by
  eff_intro' R A ρ G ι p a
  rw [show eval₂ ρ a p = eval₂ ρ (G.snoc a).val (rename Sum.inr p) by
    rw [eval₂_rename]; rfl]
  eff [polyVarT]

lemma polyFin :
    Can (SYMB R A ρ G, FIN ι, INPUT p : MvPolynomial ι R,
      ALL a : ι → A, kTuple G a ⟶ₑ kT G (eval₂ ρ a p)) := by
  eff_intro' R A ρ G ι p a
  eff_apply graphT
  eff_intro y _
  eff_kvia ∃ b, a = b ∧ eval₂ ρ b p = y
  · eff [polySnoc]
  · simp

@[scoped effect] lemma zeroT :
    Can (SYMB R A ρ G, kT G 0) := by
  eff_intro' R A ρ G
  eff_apply withRingT
  rw [← map_zero ρ]
  eff

@[scoped effect] lemma oneT :
    Can (SYMB R A ρ G, kT G 1) := by
  eff_intro' R A ρ G
  eff_apply withRingT
  rw [← map_one ρ]
  eff

@[scoped effect] lemma negT :
    Can (SYMB R A ρ G, ALL x, kT G x ⟶ₑ kT G (-x)) := by
  eff_intro' R A ρ G x
  eff_apply withRingT
  rw [show -x = eval₂ ρ (fun _ : Unit => x) (-X ()) by simp [eval₂_neg]]
  eff [polyFin]

@[scoped effect] lemma diteT :
    Can (SYMB R A ρ G, INPUT p : Prop, ALL [Decidable p] (x : p → A) (y : ¬p → A),
      (ALL h, kT G (x h)) ⟶ₑ (ALL h, kT G (y h)) ⟶ₑ kT G (dite p x y)) := by
  eff_intro' R A ρ G p x y
  eff_cases h : p
  · eff
  · rw [dite_eq_left h]; eff
  · rw [dite_eq_right h]; eff

@[scoped effect] lemma iteT :
    Can (SYMB R A ρ G, INPUT p : Prop, ALL [Decidable p] (x y : A),
      (ALL _ : p, kT G x) ⟶ₑ (ALL _ : ¬p, kT G y) ⟶ₑ kT G (ite p x y)) := by
  eff_intro' R A ρ G p x y
  eff_cases h : p
  · eff
  · rw [ite_eq_left h]; eff
  · rw [ite_eq_right h]; eff

@[scoped effect] lemma addT :
    Can (SYMB R A ρ G, ALL x y, kT G x ⟶ₑ kT G y ⟶ₑ kT G (x + y)) := by
  eff_intro' R A ρ G x y
  eff_apply withRingT
  rw [show x + y = eval₂ ρ (fun b : Bool => if b then x else y) (X true + X false) by simp]
  eff [polyFin]

@[scoped effect] lemma mulT :
    Can (SYMB R A ρ G, ALL x y, kT G x ⟶ₑ kT G y ⟶ₑ kT G (x * y)) := by
  eff_intro' R A ρ G x y
  eff_apply withRingT
  rw [show x*y = eval₂ ρ (fun b : Bool => if b then x else y) (X true * X false) by simp]
  eff [polyFin]

/-- Reduce symbolic evaluation to computation in arbitrary represented
rings. -/
lemma viaRepT :
    Can (SYMB R A ρ G, ALL x,
      (ALL [ERep A], ringOps A ⟶ₑ (ALL y : A, kT G y ⟶ₑ getE y) ⟶ₑ getE x) ⟶ₑ
      kT G x) := by
  eff_intro' R A ρ G x +alg
  let : ERep A := ⟨kT G⟩
  eff_apply alg (@ := inferInstance) eff_arrow eff_arrow eff_stop
  · eff_change
      ((kT G 0 ∧ₑ ALL x, kT G x ⟶ₑ ALL y, kT G y ⟶ₑ kT G (x + y)) ∧ₑ
       (kT G 1 ∧ₑ ALL x, kT G x ⟶ₑ ALL y, kT G y ⟶ₑ kT G (x * y))) ∧ₑ
        ALL x, kT G x ⟶ₑ kT G (-x)
    eff
  · eff_intro y h
    eff_apply h

@[scoped effect] lemma subT :
    Can (SYMB R A ρ G, ALL x y, kT G x ⟶ₑ kT G y ⟶ₑ kT G (x - y)) := by
  eff_intro' R A ρ G x y
  eff_apply viaRepT
  eff

@[scoped effect] lemma powT :
    Can (SYMB R A ρ G, ALL x, kT G x ⟶ₑ INPUT n : ℕ, kT G (x ^ n)) := by
  eff_intro' R A ρ G x n
  eff_apply viaRepT
  eff

@[scoped effect] lemma eval₂T :
    Can (SYMB R A ρ G, RR S, ALL (ι : Type*) [ERep ι]
        (σ : S →+* A) (a : ι → A),
      kBase G σ ⟶ₑ kTuple G a ⟶ₑ
      INPUT p : MvPolynomial ι S, kT G (eval₂ σ a p)) := by
  eff_intro' R A ρ G S ι σ a p
  eff_apply viaRepT
  eff_intro _ _ _
  eff_have : getE σ
  · eff_rep; eff
  eff

@[scoped effect] lemma unitP :
    Can (SYMB R A ρ G, ALL x, kT G x ⟶ₑ kP G (IsUnit x)) := by
  simp only [isUnit_iff_exists_inv]
  eff

@[scoped effect] lemma unitInvT :
    Can (SYMB R A ρ G, ALL x : A, ALL hx : IsUnit x,
      kT G x ⟶ₑ kT G ((hx.unit⁻¹ : Aˣ) : A)) := by
  eff_intro' R A ρ G x hx
  eff_apply graphT
  eff_intro y _
  eff_kvia x * y = 1
  · eff
  · have h : x * (hx.unit⁻¹ : Aˣ) = 1 := hx.unit.mul_inv
    rw [← h,hx.mul_right_inj]
    exact eq_comm

/-! ## More operations on symbolic tuples -/

-- Normalize function composition.
@[scoped effect] lemma compAtT :
    Can (SYMB R A ρ G, ALL (ι : Sort*) (κ : Sort*) (a : ι → A) (f : κ → ι) (i : κ),
      kT G (a (f i)) ⟶ₑ kT G ((a ∘ f) i)) := by
  unfold Function.comp
  eff

@[scoped effect] lemma elimTuple :
    Can (SYMB R A ρ G, ALL (ι : Type*) (κ : Type*) [ERep ι] [ERep κ]
        (a : ι → A) (b : κ → A),
      kTuple G a ⟶ₑ kTuple G b ⟶ₑ kTuple G (Sum.elim a b)) := by
  eff_intro' R A ρ G ι κ a b i
  eff_apply viaRepT
  eff

@[scoped effect] lemma appendTuple :
    Can (SYMB R A ρ G, INPUT m n : ℕ, ALL (a : Fin m → A) (b : Fin n → A),
      kTuple G a ⟶ₑ kTuple G b ⟶ₑ kTuple G (Fin.append a b)) := by
  eff_intro' R A ρ G m n a b i
  eff_apply viaRepT
  eff

-- Normalize composition at element
@[scoped effect] lemma compBaseAt :
    Can (SYMB R A ρ G, ALL (S : Type*) (T : Type*) [CommRing S] [CommRing T]
        (σ : T →+* A) (φ : S →+* T) (s : S),
      kT G (σ (φ s)) ⟶ₑ kT G ((σ.comp φ) s)) := by
  simp only [RingHom.comp_apply]; eff

@[scoped effect] lemma natCastT :
    Can (SYMB R A ρ G, INPUT n : ℕ, kT G n) := by
  eff_intro' R A ρ G n
  eff_apply viaRepT
  eff

@[scoped effect] lemma intCastT :
    Can (SYMB R A ρ G, INPUT n : ℤ, kT G n) := by
  eff_intro' R A ρ G n
  eff_apply viaRepT
  eff

@[scoped effect] lemma intBase :
    Can (SYMB R A ρ G, ALL σ : ℤ →+* A, kBase G σ) := by
  eff_intro' R A ρ G σ i
  rw [RingHom.ext_int σ (Int.castRingHom A),Int.coe_castRingHom]
  eff

@[scoped effect] lemma ofNatT :
    Can (SYMB R A ρ G, INPUT n : ℕ, ALL [n.AtLeastTwo], kT G ofNat(n)) := by
  eff_intro' R A ρ G n
  eff_change kT G n
  eff

@[scoped effect] lemma sumT :
    Can (SYMB R A ρ G, ALL (ι : Type*) [ERep ι], INPUT s : Finset ι,
      ALL a : ι → A, (INPUT i, ALL _ : i ∈ s, kT G (a i)) ⟶ₑ
        kT G (∑ i ∈ s, a i)) := by
  eff_intro' R A ρ G ι s a
  eff_apply viaRepT
  eff [can_finset_sum_on]

@[scoped effect] lemma prodT :
    Can (SYMB R A ρ G, ALL (ι : Type*) [ERep ι], INPUT s : Finset ι,
      ALL a : ι → A, (INPUT i, ALL _ : i ∈ s, kT G (a i)) ⟶ₑ
        kT G (∏ i ∈ s, a i)) := by
  eff_intro' R A ρ G ι s a
  eff_apply viaRepT
  eff [can_finset_prod_on]

end OAI.NumberTheory.Transcendence.Effective.Symbolic
