module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
import OAI.NumberTheory.Transcendence.Groups.Group.Word
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Groups.Motion.Power

/-!
# Saturation and irreducibility of self-incidence

For a pointed dominant map `f` to a connected affine group, with normal
irreducible affine source. Saturation means no nontrivial isogeny lifts it.

To get irreducibility of a self-incidence (of a suitable convolution power,
after shrinking), take a surjective convolution power of minimal envelope rank
(rank of relative integral closure). Comparing with its double makes it
possible to lift all translations to the envelope. A connected finite cover
tracks this action (on any finite packet of functions). Saturation then
forces the integral closure to be trivial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function

section
variable {G X : Type} [Group G] [Preaffine G] [Preaffine X]

/-- No nontrivial connected cover lifting this map. -/
def LiftSaturated (f : X → G) : Prop :=
  ∀ {Y : Type} [Group Y] [Preaffine Y] [RegularMul Y] [RegularInv Y] [Affine Y],
    ZConnected (univ : Set Y) →
    ∀ p : Y →* G, Regular p → Surjective p → (p.ker : Set Y).Finite →
    (∃ l : X → Y, Regular l ∧ ∀ x, p (l x) = f x) →
    Injective p

section descent

open Module Matrix

variable [RegularMul G] [RegularInv G] [Affine G] [Affine X] {f : X → G}

variable {P : Type} [Group P] {o : X}

private lemma desc_codomain {Y : Type} [Group Y] [Preaffine Y]
    [RegularMul Y] [RegularInv Y] [Affine Y]
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f)
    (hs : Surjective f) (hl : LiftSaturated f)
    (π : P →* G) (s : X → P) (ho : s o = 1) (e : ∀ x, π (s x) = f x)
    (ρ : P →* Y) (hd : (ρ '' (π.ker : Set P)).Finite) (hr : Regular (ρ ∘ s)) :
    ∃ t : G →* Y, Regular t ∧ ∀ x, t (f x) = ρ (s x) := by
  let a (x : X) := (f x, ρ (s x))
  let H := Subgroup.closure (range a)
  have ar : Regular a := hf.prodMk hr
  have a1 : 1 ∈ range a := ⟨o, by simp [a, ← e, ho]⟩
  have ai : ZIrreducible (range a) := by simpa using hi.image ar
  have : Affine H := (ar.zConstructible_range.zClosed_closure ai a1).affine
  have hc : ZConnected (univ : Set H) :=
    (ai.zConnected.subgroup_closure a1).univ_subgroup
  let l (x : X) : H := ⟨a x, Subgroup.subset_closure (mem_range_self x)⟩
  let p := (MonoidHom.fst G Y).comp H.subtype
  have pr : Regular p := regular_subtype_val.fst
  have ps : Surjective p := by intro g; obtain ⟨x, rfl⟩ := hs g; exact ⟨l x, rfl⟩
  let q := (MonoidHom.snd G Y).comp H.subtype
  have qr : Regular q := regular_subtype_val.snd
  have incl : H ≤ (π.prod ρ).range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨s x, Prod.ext (e x) rfl⟩
  have fk : (p.ker : Set H).Finite := by
    refine hd.of_injOn (f := q) ?_ ?_
    · intro y hy
      obtain ⟨b, hb⟩ := incl y.property
      exact ⟨b, (congrArg Prod.fst hb).trans hy, congrArg Prod.snd hb⟩
    · intro y hy z hz h
      exact Subtype.ext (Prod.ext ((show p y = 1 from hy).trans (show p z = 1 from hz).symm) h)
  have pi := hl hc p pr ps fk ⟨l, ar.codRestrict _, fun _ => rfl⟩
  obtain ⟨t, tr, ht⟩ := pr.exists_factor ps qr
    (by rw [p.ker_eq_bot pi]; exact bot_le)
  exact ⟨t, tr, fun x => DFunLike.congr_fun ht (l x)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma desc_coeff_fd [FiniteDimensional ℂ V]
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f)
    (hs : Surjective f) (hl : LiftSaturated f)
    (π : P →* G) (s : X → P) (ho : s o = 1) (e : ∀ x, π (s x) = f x)
    (ρ : Representation ℂ P V)
    (hd : ∀ v : V, ((fun p => ρ p v) '' (π.ker : Set P)).Finite)
    (hr : ∀ v : V, VRegular fun x => ρ (s x) v)
    (v : V) (l : Dual ℂ V) :
    ∃ a : G → ℂ, Regular a ∧ ∀ x, a (f x) = l (ρ (s x) v) := by
  let b := Module.finBasis ℂ V
  have hd' : (repMatrix ρ b '' (π.ker : Set P)).Finite := by
    have he := Finite.pi' fun i => Finite.pi' fun j => (hd (b j)).image (b.coord i)
    refine he.of_injOn (f := fun m i j => m.val i j) ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ i j
      exact ⟨ρ p (b j), ⟨p, hp, rfl⟩, (repMatrix_entry ρ b p i j).symm⟩
    · intro x _ y _ h
      exact Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  have hr' : Regular (repMatrix ρ b ∘ s) := by
    rw [regular_GL_iff_val, regular_matrix_iff]
    intro i j
    simp only [Function.comp_apply, repMatrix_entry]
    exact hr (b j) (b.coord i)
  obtain ⟨t, tr, ht⟩ := desc_codomain hi hf hs hl π s ho e _ hd' hr'
  refine ⟨_, tr.coeff_toRep (b.equivFun v) (l.comp b.equivFun.symm.toLinearMap), fun x => ?_⟩
  rw [toRep_apply, ht, ← toRep_apply, toRep_repMatrix]
  simp

private lemma desc_coeff
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f)
    (hs : Surjective f) (hl : LiftSaturated f)
    (π : P →* G) (s : X → P) (ho : s o = 1) (e : ∀ x, π (s x) = f x)
    (ρ : Representation ℂ P V)
    (hd : ∀ v : V, ((fun p => ρ p v) '' (π.ker : Set P)).Finite)
    (hr : ∀ v : V, VRegular fun x => ρ (s x) v)
    (hfam : ∀ v : V, (Submodule.span ℂ (range fun x => ρ (s x) v)).FG)
    (v : V) (l : Dual ℂ V) :
    ∃ a : G → ℂ, Regular a ∧ ∀ x, a (f x) = l (ρ (s x) v) := by
  let W := Submodule.span ℂ (range fun p => ρ p v)
  have wm (p : P) : ρ p v ∈ W := Submodule.subset_span ⟨p, rfl⟩
  have vw : v ∈ W := by simpa using wm 1
  have stab : RepStable ρ W := by
    intro p
    change W ≤ W.comap (ρ p)
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    simpa using wm (p * q)
  let K := (fun p => ρ p v) '' (π.ker : Set P)
  have : _root_.Finite K := (hd v).to_subtype
  have : FiniteDimensional ℂ W := by
    have hfg := Submodule.fg_iSup _ fun k : K => hfam k.val
    refine W.fg_iff_finiteDimensional.mp (hfg.of_le (Submodule.span_le.mpr ?_))
    rintro _ ⟨p, rfl⟩
    obtain ⟨x, hx⟩ := hs (π p)
    let k : K := ⟨ρ ((s x)⁻¹ * p) v, ⟨_, by simp [e, hx], rfl⟩⟩
    apply Submodule.mem_iSup_of_mem k
    refine Submodule.subset_span ⟨x, ?_⟩
    change ρ (s x) (ρ _ v) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  let σ : Representation ℂ P W := stab.subrep.toRepresentation
  refine desc_coeff_fd hi hf hs hl π s ho e σ ?_ ?_ ⟨v, vw⟩ (l.comp W.subtype)
  · intro w
    refine (hd w.val).of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · exact fun w => VRegular.of_map W.subtype W.subtype_injective (hr w.val)

end descent

private lemma fg_coordCurry {Y : Type} [Preaffine Y] (a : coords (X × Y)) :
    (Submodule.span ℂ (range (coordCurry a))).FG := by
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

variable [RegularMul G]

private def shiftBy (g : G) : coords G →ₐ[ℂ] coords G :=
  (regular_id'.mul (regular_const (y := g))).pull

private lemma shiftBy_val (g : G) (r : coords G) (x : G) :
    (shiftBy g r).val x = r.val (x * g) := rfl

private lemma shiftBy_mul (g h : G) (r : coords G) :
    shiftBy (g * h) r = shiftBy g (shiftBy h r) := by
  ext; simp [shiftBy_val, mul_assoc]

private lemma shiftBy_one (r : coords G) : shiftBy 1 r = r := by
  ext; simp [shiftBy_val]

private def liftGroup {B : Type} [CommSemiring B] [Algebra ℂ B] (i : coords G →ₐ[ℂ] B) :
    Subgroup (G × (B ≃ₐ[ℂ] B)) where
  carrier := {z | ∀ r, z.2 (i r) = i (shiftBy z.1 r)}
  one_mem' := by
    intro r
    change i r = i (shiftBy 1 r)
    rw [shiftBy_one]
  mul_mem' := by
    intro z w hz hw r
    change z.2 (w.2 (i r)) = i (shiftBy (z.1 * w.1) r)
    rw [hw, hz, shiftBy_mul]
  inv_mem' := by
    intro z hz r
    change z.2.symm (i r) = i (shiftBy z.1⁻¹ r)
    apply z.2.injective
    rw [AlgEquiv.apply_symm_apply, hz, ← shiftBy_mul, mul_inv_cancel, shiftBy_one]

variable [RegularInv G] [Affine G] [Affine X]
  {f : X → G} {o : X}

private lemma desc_algebra {B : Type} [CommRing B] [Algebra ℂ B]
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f) (ho : f o = 1)
    (hs : Surjective f) (hl : LiftSaturated f)
    (base : coords G →ₐ[ℂ] B) (i : B →ₗ[ℂ] coords X) (inj : Injective i)
    (finite_deck : ∀ x, ((fun p : B →ₐ[ℂ] B => p x) '' {p | ∀ r, p (base r) = base r}).Finite)
    (bij_deck : ∀ p : B →ₐ[ℂ] B, (∀ r, p (base r) = base r) → Bijective p)
    (S : X → B →ₐ[ℂ] B)
    (h1 : ∀ b, S o b = b)
    (hS : ∀ x r, S x (base r) =
      base (shiftBy (f x) r))
    (hr : ∀ b, Regular fun z : X × X => (i (S z.1 b)).val z.2)
    (b : B) :
    ∃ a : G → ℂ, Regular a ∧ ∀ x, a (f x) = (i (S x b)).val o := by
  have double (x y) (h : f x * f y = 1) : Bijective (S x ∘ S y) := by
    refine bij_deck ((S x).comp (S y)) fun r => ?_
    rw [AlgHom.comp_apply, hS, hS, ← shiftBy_mul, h, shiftBy_one]
  have bij (x) : Bijective (S x) := by
    obtain ⟨y, hy⟩ := hs (f x)⁻¹
    exact ⟨(double y x (by simp [hy])).1.of_comp,
      (double x y (by simp [hy])).2.of_comp⟩
  let P := liftGroup base
  let π := (MonoidHom.fst G _).comp P.subtype
  let s (x : X) : P := ⟨(f x, AlgEquiv.ofBijective (S x) (bij x)), hS x⟩
  let ρ : Representation ℂ P B :=
    { toFun := fun p => p.val.2.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine desc_coeff hi hf hs hl π s (o := o) ?_ (fun _ => rfl) ρ ?_ ?_ ?_ b
    ((point o).toLinearMap.comp i)
  · exact Subtype.ext (Prod.ext ho (AlgEquiv.ext h1))
  · intro v
    apply (finite_deck v).subset
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.val.2.toAlgHom, fun r => ?_, rfl⟩
    change p.val.1 = 1 at hp
    exact (p.property r).trans (by rw [hp, shiftBy_one])
  · exact fun v => VRegular.of_map i inj
      (vRegular_coordCurry (hr v).coord)
  · intro v
    apply Submodule.fg_of_fg_map_injective i inj
    rw [Submodule.map_span, ← range_comp]
    exact fg_coordCurry (hr v).coord

variable {Y : Type} [Preaffine Y] {g : Y → G} {m : X × X → Y}

private def EnvelopeDescent {R A A₂ : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] [CommRing A₂] [Algebra ℂ A₂]
    (f : R →ₐ[ℂ] A) (g : R →ₐ[ℂ] A₂) : Prop :=
  ∀ {B C : Type} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (base : R →ₐ[ℂ] B) (base₂ : R →ₐ[ℂ] C)
    (i : B →ₐ[ℂ] A) (j : C →ₐ[ℂ] A₂), Injective i →
    (∀ x, ((fun p : B →ₐ[ℂ] B => p x) '' {p | ∀ r, p (base r) = base r}).Finite) →
    (∀ p : B →ₐ[ℂ] B, (∀ r, p (base r) = base r) → Bijective p) →
    (∀ p : C →ₐ[ℂ] B, (∀ r, p (base₂ r) = base r) → Bijective p) →
    (∀ (p : A₂ →ₐ[ℂ] A) (σ : R →ₐ[ℂ] R),
      (∀ r, p (g r) = f (σ r)) →
      ∃ q : C →ₐ[ℂ] B, (∀ x, i (q x) = p (j x)) ∧ ∀ r, q (base₂ r) = base (σ r)) →
    ∀ b, i b ∈ f.range

private lemma desc_double
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f) (ho : f o = 1)
    (hs : Surjective f) (hl : LiftSaturated f)
    (hg : Regular g) (hm : Regular m) (e : ∀ x y, g (m (x, y)) = f x * f y)
    : EnvelopeDescent hf.pull hg.pull := by
  intro B C _ _ _ _ base base₂ i j inj finite_deck bij_deck bij lift b
  have slice (y : X) : Regular (fun x => m (x, y)) := hm.comp (regular_id'.prodMk regular_const)
  have sq (y : X) (r) : (slice y).pull (hg.pull r) = hf.pull (shiftBy (f y) r) := by
    ext; simp [Regular.pull_apply, e, shiftBy_val]
  choose Q Qval Qbase using fun y => lift _ _ (sq y)
  have Qone (r) : Q o (base₂ r) = base r := by rw [Qbase, ho, shiftBy_one]
  let E := AlgEquiv.ofBijective (Q o) (bij _ Qone)
  let S (x : X) := (Q x).comp E.symm.toAlgHom
  have Sone (v) : S o v = v := E.apply_symm_apply v
  have Sbase (x r) : S x (base r) = base (shiftBy (f x) r) := by
    change Q x (E.symm (base r)) = _
    rw [show base r = E (base₂ r) from (Qone r).symm, AlgEquiv.symm_apply_apply, Qbase]
  have Sr (v) : Regular (fun z : X × X => (i (S z.1 v)).val z.2) := by
    refine ((regular_coord (j (E.symm v))).comp (hm.comp (regular_snd.prodMk regular_fst))).congr ?_
    intro z
    change _ = (i (Q z.1 _)).val z.2
    rw [Qval]
    rfl
  have slice' : Regular (fun y => m (o, y)) := hm.comp (regular_const.prodMk regular_id')
  obtain ⟨P, Pval, Pbase⟩ := lift slice'.pull (AlgHom.id ℂ _) fun r => by
    ext; simp [Regular.pull_apply, e, ho]
  obtain ⟨w, rfl⟩ := (bij P Pbase).2 b
  obtain ⟨a, hr, ha⟩ := desc_algebra hi hf ho hs hl base i.toLinearMap inj
    finite_deck bij_deck S Sone Sbase Sr (E w)
  refine ⟨hr.coord, ?_⟩
  ext x
  refine (ha x).trans ?_
  change (i (Q x (E.symm (E w)))).val o = _
  rw [E.symm_apply_apply, Qval, Pval]
  rfl

private lemma use_desc {R A A₂ : Type}
    [CommRing R] [Algebra ℂ R] [IsDomain R]
    [CommRing A] [Algebra ℂ A] [IsDomain A] [IsIntegrallyClosed A] [Algebra.FiniteType ℂ A]
    [CommRing A₂] [Algebra ℂ A₂] [IsDomain A₂] [IsIntegrallyClosed A₂] [Algebra.FiniteType ℂ A₂]
    (f : R →ₐ[ℂ] A) (g : R →ₐ[ℂ] A₂) (inj : Injective f) (inj₂ : Injective g)
    (hle : envelopeRank f ≤ envelopeRank g)
    (h : EnvelopeDescent f g) :
    ∀ a : A, IsIntegral f.range a → a ∈ f.range :=
  fun a ha => h (envelopeBase f) (envelopeBase g)
    (envelope f).val (envelope g).val Subtype.val_injective
    (envelope_deck_finite f)
    (bij_envelope _ _ inj inj le_rfl) (bij_envelope _ _ inj₂ inj hle)
    (liftEnvelope _ _) ⟨a, mem_envelope_of_integral f ha⟩

variable [Affine Y] [IsIntegrallyClosed (coords X)] [IsIntegrallyClosed (coords Y)]

/-- Comparing with a second word which realizes the double. -/
theorem LiftSaturated.exists_irreducible_fiberSquare (hl : LiftSaturated f)
    (hi : ZIrreducible (univ : Set X)) (hf : Regular f) (ho : f o = 1)
    (hs : Surjective f)
    (hi₂ : ZIrreducible (univ : Set Y)) (hg : Regular g)
    (hm : Regular m) (e : ∀ x y, g (m (x, y)) = f x * f y)
    (hle : envelopeRank hf.pull ≤ envelopeRank hg.pull) :
    ∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare f u) := by
  have : IsDomain (coords X) := zIrreducible_univ_iff_isDomain.mp hi
  have : IsDomain (coords Y) := zIrreducible_univ_iff_isDomain.mp hi₂
  have : IsDomain (coords G) :=
    zIrreducible_univ_iff_isDomain.mp (by simpa [hs.range_eq] using hi.image hf)
  have hs₂ : Surjective g := by
    intro v
    obtain ⟨x, rfl⟩ := hs v
    exact ⟨m (x, o), by rw [e, ho, mul_one]⟩
  have inj := hf.injective_pull_iff.mpr (by simp [hs.range_eq])
  have inj₂ := hg.injective_pull_iff.mpr (by simp [hs₂.range_eq])
  exact hf.exists_irreducible_fiberSquare hi
    (use_desc hf.pull hg.pull inj inj₂ hle (desc_double hi hf ho hs hl hg hm e))

end

/-! ## Bounding degrees by components, and the converse -/

variable {G X Y : Type} [Group G] [Preaffine X]
  [Group Y] [Preaffine Y] [RegularMul Y] [RegularInv Y] [Affine Y]
  {f : X → G} {l : X → Y}

omit [Preaffine X] in
theorem zClosure_range_lift
    (hs : Surjective f) (hy : ZConnected (univ : Set Y))
    (p : Y →* G) (hk : (p.ker : Set Y).Finite) (he : ∀ x, p (l x) = f x) :
    zClosure (range l) = univ := by
  have : _root_.Finite p.ker := hk.to_subtype
  let s (k : p.ker) := (fun y => k.val * y) ⁻¹' zClosure (range l)
  have hc k : ZClosed (s k) := zClosed_zClosure.preimage (regular_const.mul regular_id')
  have cov : univ ⊆ ⋃ k, s k := by
    intro y _
    obtain ⟨x, hx⟩ := hs (p y)
    let k : p.ker := ⟨l x * y⁻¹, by simp [he, hx]⟩
    exact mem_iUnion.mpr ⟨k, subset_zClosure ⟨x, by simp [k]⟩⟩
  obtain ⟨k, h⟩ := hy.zIrreducible_univ.subset_iUnion hc cov
  refine eq_univ_of_forall fun y => ?_
  rw [← mul_inv_cancel_left k.val y]
  exact h (mem_univ _)

variable [Affine X]

lemma image_fiberSquare_lift
    (hs : Surjective f) (hy : ZConnected (univ : Set Y))
    (p : Y →* G) (hk : (p.ker : Set Y).Finite)
    (hl : Regular l) (he : ∀ x, p (l x) = f x)
    {u} (hu : ZConstructible u) (hd : zClosure u = univ) :
    (fun z => l z.1 * (l z.2)⁻¹) '' fiberSquare f u = p.ker := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, y⟩, ⟨h, _, _⟩, rfl⟩
    simp [he, show f x = f y from h]
  intro k hk'
  have hd' : zClosure (l '' u) = univ := by
    have h := hl.image_zClosure_subset (s := u)
    rw [hd, image_univ] at h
    exact eq_univ_of_univ_subset ((zClosure_range_lift hs hy p hk he) ▸
      zClosure_minimal h zClosed_zClosure)
  obtain ⟨t, ho, hd'', ht⟩ := (hu.image hl).exists_dense_open hd'
  obtain ⟨z, hz⟩ : t.Nonempty := zClosure_nonempty.mp (hd'' ▸ univ_nonempty)
  have hv := ho.preimage ((regular_const (y := k)).mul regular_id')
  obtain ⟨_, hz, y, hy, rfl⟩ := zClosure_nonempty.mp ⟨k⁻¹ * z, hv.inter_zClosure
    ⟨by simpa, hd' ▸ mem_univ _⟩⟩
  obtain ⟨x, hx, eq⟩ := ht hz
  change p k = 1 at hk'
  refine ⟨(x, y), ⟨?_, hx, hy⟩, by simp [eq]⟩
  simpa [he, hk'] using congrArg p eq

theorem ZIrreducible.finite_subsingleton {A : Type} [Preaffine A] [ZSeparated A]
    {s : Set A} (h : ZIrreducible s) (hf : s.Finite) : s.Subsingleton := by
  have : _root_.Finite s := hf.to_subtype
  obtain ⟨x, hx⟩ := h.subset_iUnion (fun a : s => zClosed_of_finite (finite_singleton a.val))
    fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, rfl⟩
  exact fun _ ha _ hb => (mem_singleton_iff.mp (hx ha)).trans (mem_singleton_iff.mp (hx hb)).symm

theorem card_ker_le_fiberSquare
    (hs : Surjective f) (hy : ZConnected (univ : Set Y))
    (p : Y →* G) (hk : (p.ker : Set Y).Finite)
    (hl : Regular l) (he : ∀ x, p (l x) = f x)
    {u} (hu : ZConstructible u) (hd : zClosure u = univ) :
    Nat.card p.ker ≤ Nat.card (zComponents (fiberSquare f u)) := by
  let S := fiberSquare f u
  let d (z : X × X) := l z.1 * (l z.2)⁻¹
  have hr : Regular d := (hl.comp regular_fst).mul (hl.comp regular_snd).inv
  have eq : d '' S = p.ker := image_fiberSquare_lift hs hy p hk hl he hu hd
  have (y : p.ker) : ∃ c : zComponents S, y.val ∈ d '' c.val := by
    obtain ⟨z, hz, he⟩ := eq.symm.subset y.property
    obtain ⟨t, ht, hz⟩ := sUnion_zComponents.symm.subset hz
    exact ⟨⟨t, ht⟩, z, hz, he⟩
  choose c hc using this
  have : _root_.Finite (zComponents S) := finite_zComponents.to_subtype
  apply Nat.card_le_card_of_injective c
  intro y z h
  have ci := mem_zComponents.mp (c z).property
  exact Subtype.ext ((ci.irreducible.image hr).finite_subsingleton
    (hk.subset ((image_mono ci.subset).trans eq.subset)) (h ▸ hc y) (hc z))

theorem liftSaturated_of_fiberSquare {G : Type} [Group G] [Preaffine G] {f : X → G}
    (hs : Surjective f) {u} (hu : ZConstructible u) (hd : zClosure u = univ)
    (hi : ZIrreducible (fiberSquare f u)) : LiftSaturated f := by
  rintro Y _ _ _ _ _ hy p _ _ hk ⟨l, hl, he⟩
  have : ZIrreducible (p.ker : Set Y) := by
    rw [← image_fiberSquare_lift hs hy p hk hl he hu hd]
    exact hi.image ((hl.comp regular_fst).mul (hl.comp regular_snd).inv)
  exact (injective_iff_map_eq_one p).mpr fun x hx =>
    this.finite_subsingleton hk hx p.ker.one_mem

end OAI.NumberTheory.Transcendence.Groups
