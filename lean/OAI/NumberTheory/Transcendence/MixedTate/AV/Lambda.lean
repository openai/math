module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie

/-!
# The lattice Λ of a commutative algebraic group with marked points

Shared between 1-motives and the peak letters in EP.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open Module AlgebraicGeometry

variable {k Y : Type} [CommRing k] [AddCommGroup Y]
variable (G : AGp (Sp k)) (j : Y →+ G.ratPt) (s : (Sp k).pt ℂ)

/-- The fibre product of exp : Lie G → G(ℂ) and j : Y → G(ℂ). -/
@[ext]
structure Lambda where
  /-- Logarithm. -/
  log : G.Lie s
  /-- Index. -/
  u : Y
  /-- Exponential of the logarithm. -/
  exp_log : G.exp s log = G.ratMap s (j u)

attribute [simp] Lambda.exp_log

namespace Lambda

variable {G j s}

def mkProd (x : G.Lambda j s) : G.Lie s × Y :=
  (x.log, x.u)

lemma mkProd_injective : Function.Injective (mkProd : G.Lambda j s → _) :=
  fun _ _ h => Lambda.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Zero (G.Lambda j s) := ⟨⟨0, 0, by simp⟩⟩
instance : Add (G.Lambda j s) := ⟨fun x y => ⟨x.log + y.log, x.u + y.u, by simp⟩⟩
instance : Neg (G.Lambda j s) := ⟨fun x => ⟨-x.log, -x.u, by simp⟩⟩
instance : Sub (G.Lambda j s) := ⟨fun x y => ⟨x.log - y.log, x.u - y.u, by simp⟩⟩
instance : SMul ℕ (G.Lambda j s) := ⟨fun n x => ⟨n • x.log, n • x.u, by simp⟩⟩
instance : SMul ℤ (G.Lambda j s) := ⟨fun n x => ⟨n • x.log, n • x.u, by simp⟩⟩

instance : AddCommGroup (G.Lambda j s) :=
  Function.Injective.addCommGroup mkProd mkProd_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (x y : G.Lambda j s)

variable (G j s) in
def logLinear : G.Lambda j s →ₗ[ℤ] G.Lie s :=
  (AddMonoidHom.mk' log (fun _ _ => rfl)).toIntLinearMap

@[simp] lemma logLinear_apply : logLinear G j s x = x.log := rfl

@[simp] lemma log_zero : (0 : G.Lambda j s).log = 0 := rfl
@[simp] lemma log_add : (x + y).log = x.log + y.log := rfl
@[simp] lemma log_neg : (-x).log = -x.log := rfl
@[simp] lemma log_sub : (x - y).log = x.log - y.log := rfl
@[simp] lemma log_nsmul (n : ℕ) : (n • x).log = n • x.log := rfl
@[simp] lemma log_zsmul (n : ℤ) : (n • x).log = n • x.log := rfl
@[simp] lemma log_sum {ι : Type*} (t : Finset ι) (f : ι → G.Lambda j s) :
    (∑ i ∈ t, f i).log = ∑ i ∈ t, (f i).log :=
  map_sum (logLinear G j s) f t

variable (G j s) in
def uLinear : G.Lambda j s →ₗ[ℤ] Y :=
  (AddMonoidHom.mk' u (fun _ _ => rfl)).toIntLinearMap

@[simp] lemma uLinear_apply : uLinear G j s x = x.u := rfl

@[simp] lemma u_zero : (0 : G.Lambda j s).u = 0 := rfl
@[simp] lemma u_add : (x + y).u = x.u + y.u := rfl
@[simp] lemma u_neg : (-x).u = -x.u := rfl
@[simp] lemma u_sub : (x - y).u = x.u - y.u := rfl
@[simp] lemma u_nsmul (n : ℕ) : (n • x).u = n • x.u := rfl
@[simp] lemma u_zsmul (n : ℤ) : (n • x).u = n • x.u := rfl
@[simp] lemma u_sum {ι : Type*} (t : Finset ι) (f : ι → G.Lambda j s) :
    (∑ i ∈ t, f i).u = ∑ i ∈ t, (f i).u :=
  map_sum (uLinear G j s) f t

open scoped TensorProduct

variable (G j s)

/-- Complex period comparison. -/
def comparison : ℂ ⊗[ℤ] G.Lambda j s →ₗ[ℂ] G.Lie s :=
  (logLinear G j s).liftBaseChange ℂ

@[simp] lemma comparison_tmul (z : ℂ) :
    comparison G j s (z ⊗ₜ x) = z • x.log := rfl

/-- The comparison sends each basis of Λ to a basis of Lie
(if it is bijective). -/
def logBasis {ι : Type*} (h : Function.Bijective (comparison G j s))
    (b : Basis ι ℤ (G.Lambda j s)) : Basis ι ℂ (G.Lie s) :=
  (b.baseChange ℂ).map (LinearEquiv.ofBijective _ h)

@[simp] lemma logBasis_apply {ι : Type*} (h : Function.Bijective (comparison G j s))
    (b : Basis ι ℤ (G.Lambda j s)) (i : ι) :
    logBasis G j s h b i = (b i).log := by simp [logBasis]

/-- Embed the ordinary period lattice. -/
def incl : G.lattice s →ₗ[ℤ] G.Lambda j s :=
  (AddMonoidHom.mk' (fun v => ⟨v, 0, by simp⟩) (fun _ _ => Lambda.ext rfl (zero_add _).symm)
    : G.lattice s →+ G.Lambda j s).toIntLinearMap

@[simp] lemma log_incl (v : G.lattice s) : (incl G j s v).log = v := rfl
@[simp] lemma u_incl (v : G.lattice s) : (incl G j s v).u = 0 := rfl

lemma incl_injective : Function.Injective (incl G j s) :=
  fun _ _ h => Subtype.ext (congrArg log h)

lemma exact_incl_uLinear : Function.Exact (incl G j s) (uLinear G j s) := by
  intro x
  rw [uLinear_apply]
  constructor
  · exact fun hx => ⟨⟨x.log, by simp [mem_lattice, hx]⟩, Lambda.ext rfl hx.symm⟩
  · rintro ⟨v, rfl⟩
    exact u_incl ..

lemma u_surjective (h : Function.Surjective (G.exp s)) :
    Function.Surjective (uLinear G j s) := by
  intro y
  obtain ⟨v, hv⟩ := h (G.ratMap s (j y))
  exact ⟨⟨v, y, hv⟩, rfl⟩

section

variable [Module.Free ℤ Y]

lemma exists_split (h : Function.Surjective (G.exp s)) :
    ∃ e : G.Lambda j s ≃ₗ[ℤ] (G.lattice s × Y),
      (∀ v, e (incl G j s v) = (v, 0)) ∧ (∀ x, (e x).2 = x.u) := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (uLinear G j s)
    LinearMap.id (u_surjective G j s h)
  obtain ⟨e, he, he'⟩ :=
    (exact_incl_uLinear G j s).splitSurjectiveEquiv (incl_injective G j s) ⟨t, ht⟩
  refine ⟨e, fun v => ?_, fun x => (DFunLike.congr_fun he' x).symm⟩
  simp [he]

lemma free [Module.Free ℤ (G.lattice s)] (h : Function.Surjective (G.exp s)) :
    Module.Free ℤ (G.Lambda j s) := by
  obtain ⟨e, -⟩ := exists_split G j s h
  exact Module.Free.of_equiv e.symm

lemma finite [Module.Finite ℤ (G.lattice s)] [Module.Finite ℤ Y]
    (h : Function.Surjective (G.exp s)) :
    Module.Finite ℤ (G.Lambda j s) := by
  obtain ⟨e, -⟩ := exists_split G j s h
  exact Module.Finite.equiv e.symm

end

lemma exists_adapted {I : Type} [Finite I] (j : (I → ℤ) →+ G.ratPt)
    [Module.Free ℤ (G.lattice s)] (h : Function.Surjective (G.exp s))
    {ι : Type*} (b₀ : Basis ι ℤ (G.Lambda j s)) :
    ∃ (b : Basis ι ℤ (G.Lambda j s)) (e : I ↪ ι), ∀ x i, b.repr x (e i) = x.u i := by
  obtain ⟨p, -, hp⟩ := exists_split G j s h
  let b := ((Module.Free.chooseBasis ℤ (G.lattice s)).prod (Pi.basisFun ℤ I)).map p.symm
  let e := b.indexEquiv b₀
  refine ⟨b.reindex e, ⟨_, e.injective.comp Sum.inr_injective⟩, fun x i => ?_⟩
  change (b.reindex e).repr x (e (Sum.inr i)) = _
  simp [b, hp]

section Trivial

variable [Subsingleton Y]

lemma incl_surjective : Function.Surjective (incl G j s) :=
  fun x => (exact_incl_uLinear G j s x).mp (Subsingleton.elim _ _)

/-- When Y = 0 we just recover the ordinary period lattice. -/
def inclEquiv : G.lattice s ≃ₗ[ℤ] G.Lambda j s :=
  LinearEquiv.ofBijective _ ⟨incl_injective .., incl_surjective G j s⟩

@[simp] lemma inclEquiv_apply (v : G.lattice s) :
    inclEquiv G j s v = incl G j s v := rfl

@[simp] lemma val_symm_inclEquiv :
    ((inclEquiv G j s).symm x : G.Lie s) = x.log :=
  congrArg log ((inclEquiv G j s).apply_symm_apply x)

end Trivial

end Lambda

end OAI.NumberTheory.Transcendence.AGp
