module

public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar
public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
import OAI.NumberTheory.Transcendence.Groups.Motion.Power

/-!
# Faithful representations and descent

* A rational frame descends along an equivariant dominant image.
* The regular module construction of faithful representations, also
  equivariant for rational frames.
* Realizing coefficient-conjugate affine groups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
  {σ : GalC}

/-! ## Semilinear regular maps -/

lemma SigmaRegular.regular {f : X → Y} (hf : SigmaRegular (.refl _) f) : Regular f :=
  fun _ h => (hf (regular_iff.mpr h)).mem_coords

lemma SigmaRegular.comp_reg {f : Y → Z} {g : X → Y}
    (hf : SigmaRegular σ f) (hg : Regular g) :
    SigmaRegular σ (fun x => f (g x)) := hf.comp hg.sigmaRegular

lemma Regular.comp_sigma {f : Y → Z} {g : X → Y}
    (hf : Regular f) (hg : SigmaRegular σ g) :
    SigmaRegular σ (fun x => f (g x)) := hf.sigmaRegular.comp hg

lemma SigmaRegular.comp_symm {f : Y → Z} {g : X → Y}
    (hf : SigmaRegular σ f) (hg : SigmaRegular σ.symm g) :
    Regular (fun x => f (g x)) := by
  apply SigmaRegular.regular
  simpa using hf.comp hg

/-! ## Descent along a dominant map -/

section descent

variable {K : Type} [Field K] [Algebra K ℂ]

lemma mem_of_conjugates {ι V : Type} [AddCommGroup V] [Module ℂ V]
    {c : ι → ℂ} (li : LinearIndependent K c)
    {s : Finset ι} {a : ι → V} {P : Submodule ℂ V}
    (h : ∀ σ : GalC, Fixes σ K → (∑ i ∈ s, σ (c i) • a i) ∈ P) :
    ∀ i ∈ s, a i ∈ P := by
  intro i hi
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P), Submodule.mem_dualCoannihilator]
  intro l hl
  refine eq_zero_of_conjugates li (a := fun j => l (a j)) ?_ i hi
  intro σ hσ
  simpa using (Submodule.mem_dualAnnihilator l).mp hl _ (h σ hσ)

variable [HasSigma X] [HasSigma Y] [RationalFrame X]

lemma span_equivariant_coords
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (l : V →ₗ[ℂ] (X → ℂ))
    (reg : ∀ v, Regular (l v))
    (hi : Function.Injective l)
    (stab : ∀ σ : GalC, Fixes σ K → ∀ v, ∃ w, ∀ x, l w (twist σ x) = σ (l v x)) :
    Submodule.span ℂ {v | EquivariantOver K (l v)} = ⊤ := by
  apply top_unique
  intro v _
  let b := Module.Free.chooseBasis K ℂ
  obtain ⟨s, g, _, hg, e⟩ := (reg v).exists_equivariantOver_sum b
  have hm : ∀ i ∈ s, g i ∈ LinearMap.range l := by
    apply mem_of_conjugates b.linearIndependent
    intro σ hσ
    obtain ⟨w, hw⟩ := stab σ hσ v
    refine ⟨w, ?_⟩
    funext x
    obtain ⟨x, rfl⟩ := twist_surjective σ x
    simp only [hw, ← e, map_sum, map_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ← fun i => hg i σ hσ x, twist_complex]
  let P := Submodule.span ℂ {v | EquivariantOver K (l v)}
  have hmap : l v ∈ P.map l := by
    have : l v = ∑ i ∈ s, b i • g i := by funext x; simp [Finset.sum_apply, e]
    rw [this]
    refine Submodule.sum_mem _ ?_
    intro i hi
    apply Submodule.smul_mem
    obtain ⟨u, hu⟩ := hm i hi
    exact ⟨u, Submodule.subset_span (show EquivariantOver K (l u) from hu.symm ▸ hg i), hu⟩
  obtain ⟨u, hu, e⟩ := hmap
  exact hi e ▸ hu

lemma Regular.rationalFrame_of_dominant {f : X → Y} (hf : Regular f)
    (he : EquivariantOver ℚ f) (hd : zClosure (range f) = univ)
    (hσ : ∀ σ : GalC, SigmaRegular σ (twist σ : Y → Y)) :
    RationalFrame Y := by
  let l := ((coords X).val.comp hf.pull).toLinearMap
  have hi : Function.Injective l :=
    Subtype.val_injective.comp (hf.injective_pull_iff.mpr hd)
  have hs : Submodule.span ℂ {p | EquivariantOver ℚ (l p)} = ⊤ := by
    refine span_equivariant_coords l (fun p => (regular_coord p).comp hf) hi ?_
    intro σ h p
    refine ⟨(hσ σ.symm (regular_coord p)).coord, fun x => ?_⟩
    change σ (p.val (twist σ.symm (f (twist σ x)))) = _
    rw [← he σ h x, twist_symm_twist]
    rfl
  constructor
  intro p hp
  let S := Algebra.adjoin ℂ {p | p ∈ coords Y ∧ EquivariantOver ℚ p}
  suffices (⊤ : Submodule ℂ (coords Y)) ≤ S.toSubmodule.comap (coords Y).val.toLinearMap from
    this (show (⟨p, hp⟩ : coords Y) ∈ (⊤ : Submodule ℂ (coords Y)) from trivial)
  rw [← hs, Submodule.span_le]
  intro q hq
  change q.val ∈ S
  apply Algebra.subset_adjoin
  refine ⟨q.property, fun σ h y => ?_⟩
  have eq : q.val = fun y => σ.symm (q.val (twist σ y)) := by
    apply (regular_coord q).ext_of_dense (hσ σ (regular_coord q)) hd
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [he σ h]
    apply σ.injective
    rw [RingEquiv.apply_symm_apply]
    exact hq σ h x
  simpa using congrArg σ (congrFun eq y)

end descent

section finite

variable {A : Type} [Preaffine A] [ZSeparated A]

lemma regular_finite_slices [Finite A] {f : A × Y → Z}
    (h : ∀ a, Regular (fun y => f (a, y))) : Regular f := by
  classical
  let := Fintype.ofFinite A
  have hd (a : A) : Regular (fun x => if x = a then (1 : ℂ) else 0) := by
    obtain ⟨p, hp, ha⟩ :=
      (zClosed_of_finite ({a}ᶜ : Set A).toFinite).exists_coord (x := a) (by simp)
    have eq : (fun x => if x = a then (1 : ℂ) else 0) = fun x => p.val x * (p.val a)⁻¹ := by
      funext x
      split_ifs with e
      · simp [e, ha]
      · rw [hp _ e, zero_mul]
    rw [eq]
    exact (regular_coord p).mul regular_const
  intro p hp
  have hr (a : A) : Regular (fun x : A × Y =>
      (if x.1 = a then (1 : ℂ) else 0) * p (f (a, x.2))) :=
    ((hd a).comp regular_fst).mul ((regular_iff.mpr hp).comp ((h a).comp regular_snd))
  simpa [Function.comp_def] using
    (regular_finsetSum Finset.univ (fun a _ => hr a)).mem_coords

variable [HasSigma A] [RationalFrame A] [HasSigma Y] [RationalFrame Y] [HasSigma Z]

/-- Like `Regular.rationalFrame_of_dominant`, with equivariance required only
for automorphisms fixing a given algebraic parameter. -/
lemma Regular.rationalFrame_of_dominant_finite {f : Y → Z} (hf : Regular f)
    (hd : zClosure (range f) = univ)
    (hσ : ∀ σ : GalC, SigmaRegular σ (twist σ : Z → Z))
    (a : A) (ha : (range fun σ : GalC => twist σ a).Finite)
    (he : ∀ σ : GalC, twist σ a = a → ∀ y, twist σ (f y) = f (twist σ y)) :
    RationalFrame Z := by
  let S := range fun σ : GalC => twist σ a
  let : HasSigma S :=
    { twist := fun σ b => ⟨twist σ b.val, by
        obtain ⟨τ, e⟩ := b.property
        exact ⟨τ.trans σ, by dsimp only; rw [twist_trans, ← e]⟩⟩
      twist_refl _ := Subtype.ext (twist_refl _)
      twist_trans _ _ _ := Subtype.ext (twist_trans ..) }
  have : Finite S := ha.to_subtype
  have : RationalFrame S := zInducing_subtype_val.rationalFrame (fun _ _ _ => rfl)
  choose r hr using show ∀ b : S, ∃ σ, twist σ a = b.val from fun b => b.property
  let g (x : S × Y) := twist (r x.1) (f (twist (r x.1).symm x.2))
  have hg : Regular g :=
    regular_finite_slices fun b => (hσ (r b)).comp_symm (hf.comp_sigma (sigmaRegular_twist _))
  have eq (b : S) (σ : GalC) (h : twist σ a = b.val) (y) :
      twist σ (f y) = g (b, twist σ y) := by
    have e := he (σ.trans (r b).symm) (by rw [twist_trans, h, ← hr b, twist_symm_twist]) y
    rw [twist_trans, twist_trans] at e
    simp only [g, ← e, twist_twist_symm]
  refine hg.rationalFrame_of_dominant ?_ ?_ hσ
  · rintro σ _ ⟨b, y⟩
    obtain ⟨y, rfl⟩ := twist_surjective (r b) y
    rw [← eq b _ (hr b), twist_prod, ← twist_trans, ← twist_trans]
    exact eq _ _ (by rw [twist_trans, hr]; rfl) y
  · refine eq_univ_of_univ_subset (hd.symm.subset.trans (zClosure_mono ?_))
    rintro _ ⟨y, rfl⟩
    let b : S := ⟨a, .refl _, twist_refl a⟩
    exact ⟨(b, y), by simpa using (eq b _ (twist_refl a) y).symm⟩

end finite

/-! ## Right regular representation -/

variable [Group X] [RegularMul X]

/-- Pull back along right translation. -/
def rightRegular (X : Type) [Group X] [Preaffine X] [RegularMul X] :
    Representation ℂ X (coords X) where
  toFun g := (regular_id'.mul (regular_const (y := g))).pull.toLinearMap
  map_one' := by
    ext p x
    change p.val (x * 1) = p.val x
    rw [mul_one]
  map_mul' g h := by
    ext p x
    change p.val (x * (g * h)) = p.val (x * g * h)
    rw [mul_assoc]

lemma rightRegular_apply (g : X) (p : coords X) (x) :
    (rightRegular X g p).val x = p.val (x * g) := rfl

lemma coeffRegular_rightRegular : CoeffRegular (rightRegular X) := by
  rw [coeffRegular_iff]
  intro p
  exact vRegular_coordCurry (((regular_snd.mul regular_fst).pull p))

lemma fg_span_rightRegular (p : coords X) :
    (Submodule.span ℂ (range (fun g => rightRegular X g p))).FG := by
  let q := (regular_snd.mul regular_fst).pull p
  change (Submodule.span ℂ (range (coordCurry q))).FG
  generalize q = a
  induction a using coords_prod_induction with
  | mul a b =>
    refine (Submodule.fg_span_singleton b).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨a.val x, rfl⟩
  | add a b ia ib =>
    refine (ia.sup ib).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span (mem_range_self x))
      (Submodule.subset_span (mem_range_self x))

variable {ι : Type}

/-- Right module generated by some coordinates. -/
def rightSpan (p : ι → coords X) : Submodule ℂ (coords X) :=
  Submodule.span ℂ (⋃ i, range fun g => rightRegular X g (p i))

namespace rightSpan

variable {p : ι → coords X}

lemma mem (i : ι) (g : X) : rightRegular X g (p i) ∈ rightSpan p :=
  Submodule.subset_span (mem_iUnion.mpr ⟨i, mem_range_self _⟩)

lemma contains_gen (i : ι) : p i ∈ rightSpan p := by
  simpa using mem (p := p) i 1

lemma stable : RepStable (rightRegular X) (rightSpan p) := by
  intro g
  change rightSpan p ≤ (rightSpan p).comap (rightRegular X g)
  apply Submodule.span_le.mpr
  intro _ h
  obtain ⟨i, g', rfl⟩ := mem_iUnion.mp h
  simpa using mem i (g * g')

instance [Finite ι] : FiniteDimensional ℂ (rightSpan p) := by
  rw [FiniteDimensional, Module.Finite.iff_fg, rightSpan, Submodule.span_iUnion]
  exact Submodule.fg_iSup _ fun _ => fg_span_rightRegular _

def rep (p : ι → coords X) : Representation ℂ X (rightSpan p) :=
  (stable (p := p)).subrep.toRepresentation

lemma coeffRegular_rep : CoeffRegular (V := rightSpan p) (rep p) :=
  coeffRegular_rightRegular.sub _ stable

lemma rep_apply (g : X) (q : rightSpan p) (x) :
    (rep p g q).val.val x = q.val.val (x * g) := rfl

lemma injective_rep (hp : ∀ g h : X, (∀ i, (p i).val g = (p i).val h) → g = h) :
    ∀ g h, (∀ q, rep p g q = rep p h q) → g = h := by
  intro g h he
  apply hp
  intro i
  have := rep_apply g (p := p) ⟨p i, contains_gen i⟩ 1
  rw [he, rep_apply] at this
  simpa using this.symm

variable {K : Type} [Field K] [Algebra K ℂ]
    [HasSigma X] [TwistMul X]

lemma exists_conj (hp : ∀ i, EquivariantOver K (p i).val)
    (σ : GalC) (hσ : Fixes σ K) (q : rightSpan p) :
    ∃ r : rightSpan p, ∀ x, r.val.val (twist σ x) = σ (q.val.val x) := by
  obtain ⟨q, h⟩ := q
  change ∃ r : rightSpan p, ∀ x, _ = σ (q.val x)
  induction h using Submodule.span_induction
  case mem _ h =>
    obtain ⟨i, g, rfl⟩ := mem_iUnion.mp h
    refine ⟨⟨_, mem i (twist σ g)⟩, fun x => ?_⟩
    simpa [rightRegular_apply] using (hp i σ hσ (x * g)).symm
  case zero => exact ⟨0, by simp⟩
  case add ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨a + b, by simp [ha, hb]⟩
  case smul c a _ h =>
    obtain ⟨r, hr⟩ := h
    exact ⟨σ c • r, by simp [hr]⟩

end rightSpan

/-! ## Faithful matrix representations -/

section matrix
variable [RegularInv X]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ X V}

omit [RegularMul X]

lemma CoeffRegular.exists_faithful [FiniteDimensional ℂ V]
    (hr : CoeffRegular ρ) (hi : ∀ g h, (∀ v, ρ g v = ρ h v) → g = h) :
    ∃ n : ℕ, ∃ f : X →* GL (Fin n) ℂ, Regular f ∧ Function.Injective f := by
  let b := Module.finBasis ℂ V
  refine ⟨_, _, hr.regular_repMatrix b, fun g h e => ?_⟩
  rw [repMatrix_eq_iff] at e
  exact hi g h (by rw [e]; exact fun _ => rfl)

lemma exists_fin_basis_mem [FiniteDimensional ℂ V] {P : V → Prop}
    (h : Submodule.span ℂ {v | P v} = ⊤) :
    ∃ n : ℕ, ∃ b : Module.Basis (Fin n) ℂ V, ∀ i, P (b i) := by
  obtain ⟨v, hv, hs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {v | P v}
  exact ⟨_, Module.Basis.mk hi (hs.trans h).ge, fun i => by rw [Module.Basis.mk_apply]; exact hv i⟩

variable {K : Type} [Field K] [Algebra K ℂ]
    [HasSigma X] [TwistMul X]

lemma CoeffRegular.exists_faithful_rat [FiniteDimensional ℂ V] [RationalFrame X]
    (hr : CoeffRegular ρ) (hi : ∀ g h, (∀ v, ρ g v = ρ h v) → g = h)
    (l : V →ₗ[ℂ] (X → ℂ)) (reg : ∀ v, Regular (l v))
    (hl : Function.Injective l) (hlρ : ∀ g v x, l (ρ g v) x = l v (x * g))
    (stab : ∀ σ : GalC, Fixes σ K → ∀ v, ∃ w, ∀ x, l w (twist σ x) = σ (l v x)) :
    ∃ n : ℕ, ∃ f : X →* GL (Fin n) ℂ,
      Regular f ∧ Function.Injective f ∧ EquivariantOver K f := by
  obtain ⟨n, b, hb⟩ := exists_fin_basis_mem (span_equivariant_coords l reg hl stab)
  refine ⟨_, _, hr.regular_repMatrix b, fun g h e => hi _ _ ?_, ?_⟩
  · rw [repMatrix_eq_iff] at e
    intro v; rw [e]
  intro σ hσ g
  ext i j
  change σ ((repMatrix ρ b g).val i j) = (repMatrix ρ b (twist σ g)).val i j
  rw [repMatrix_entry, repMatrix_entry]
  have eq : ρ (twist σ g) (b j) =
      ∑ i, σ (b.repr (ρ g (b j)) i) • b i := by
    apply hl
    funext x
    obtain ⟨x, rfl⟩ := twist_surjective σ x
    rw [hlρ, ← twist_mul, ← hb j σ hσ, twist_complex, ← hlρ]
    nth_rw 1 [← b.sum_repr (ρ g (b j))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      ← fun i => hb i σ hσ x, twist_complex]
  rw [eq, b.repr_sum_self]

end matrix

variable [RegularInv X]

variable (X) in
lemma exists_faithful [ZFiniteType X] [ZSeparated X] :
    ∃ n : ℕ, ∃ f : X →* GL (Fin n) ℂ, Regular f ∧ Function.Injective f := by
  obtain ⟨n, f, hf⟩ := exists_zInducing_fin X
  let p (i) := ((regular_apply i).comp hf.regular).coord
  exact rightSpan.coeffRegular_rep.exists_faithful (rightSpan.injective_rep (p := p)
    (fun _ _ h => hf.injective (funext h)))

variable (X) in
lemma exists_faithful_rat [ZFiniteType X] [ZSeparated X]
    [HasSigma X] [RationalFrame X] [TwistMul X] :
    ∃ n : ℕ, ∃ f : X →* GL (Fin n) ℂ,
      Regular f ∧ Function.Injective f ∧ EquivariantOver ℚ f := by
  obtain ⟨n, f, hf, he⟩ := exists_zInducing_fin_rat (ZFiniteType.fg (X := X))
  let p (i) := ((regular_apply i).comp hf.regular).coord
  have hi := rightSpan.injective_rep (p := p) (fun _ _ h => hf.injective (funext h))
  let l := ((coords X).val.toLinearMap.comp (rightSpan p).subtype)
  exact rightSpan.coeffRegular_rep.exists_faithful_rat hi l
    (fun v => regular_coord _) (Subtype.val_injective.comp Subtype.val_injective)
    (rightSpan.rep_apply) (rightSpan.exists_conj (equivariantOver_pi_iff.mp he))

lemma exists_twist_group [Affine X] (hx : ZConnected (univ : Set X)) (σ : GalC) :
    ∃ n : ℕ, ∃ H : Subgroup (GL (Fin n) ℂ),
      ZClosed (H : Set (GL (Fin n) ℂ)) ∧ ZConnected (H : Set (GL (Fin n) ℂ)) ∧
      ∃ e : X ≃* H, SigmaRegular σ e ∧ SigmaRegular σ.symm e.symm := by
  obtain ⟨n, f, hf, hi⟩ := exists_faithful X
  let G := f.range
  have hg : ZClosed (G : Set (GL (Fin n) ℂ)) := hf.zClosed_monoidHom_range
  have hc : ZConnected (G : Set (GL (Fin n) ℂ)) := by simpa [G] using hx.image hf
  have : Affine G := hg.affine
  let e : X ≃* G := MonoidHom.ofInjective hi
  have re : Regular e := hf.codRestrict _
  let g : G ≃* (twist σ G) := (twistMulEquiv σ).subgroupMap G
  have rg : SigmaRegular σ g := sigmaRegular_twistOn σ (fun _ h => (twist_mem_twist σ).mpr h)
  have sg : SigmaRegular σ.symm g.symm :=
    sigmaRegular_twistOn σ.symm (fun _ h => mem_twist_subgroup.mp h)
  exact ⟨n, twist σ G, hg.twist_subgroup _, hc.twist_subgroup _, e.trans g,
    rg.comp_reg re, re.symm_mulEquiv.comp_sigma sg⟩

end OAI.NumberTheory.Transcendence.Groups
