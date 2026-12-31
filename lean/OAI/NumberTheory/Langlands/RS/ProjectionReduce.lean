module

public import OAI.NumberTheory.Langlands.RS.Projection
import OAI.NumberTheory.Langlands.MGL.Haar
import OAI.NumberTheory.Langlands.Blocks.UnipotentK

/-!
# Projection of Haar to finite coordinate sets

Reduce the measure compatibility hypotheses of `Projection` to
the normalization of additive Haar on adèles. Good-outside is
integrality of all upper coordinates for unipotent elements, and
the projection commutes with these coordinates.
-/

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.RS

namespace ReduceProjection

lemma measurePreserving_flip {I J : Type*} [Fintype I] [Fintype J]
    {X : I → J → Type*} [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (fun f j i ↦ f i j)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j)
      (Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j) := by
  let ν := Measure.pi fun p : I × J ↦ μ p.1 p.2
  have h : MeasurePreserving (fun f (p : I × J) ↦ f p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j) ν := by
    refine MeasurePreserving.mk (by fun_prop) (Measure.pi_eq fun s ms ↦ ?_).symm
    have e : (fun f (p : I × J) ↦ f p.1 p.2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i ↦ Set.univ.pi (fun j ↦ s (i, j))) := by
      ext; simp [Set.mem_pi]
    rw [Measure.map_apply (by fun_prop) (.univ_pi ms), e, Measure.pi_pi, Fintype.prod_prod_type]
    simp_rw [Measure.pi_pi]
  let e : (∀ j i, X i j) ≃ᵐ ((p : I × J) → X p.1 p.2) :=
    { toFun := fun f p ↦ f p.2 p.1
      invFun := fun f j i ↦ f (i,j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have he : MeasurePreserving e (Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j) ν := by
    refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have eq : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun j ↦ Set.univ.pi (fun i ↦ s (i,j))) := by
      ext
      simp only [Set.mem_preimage, Set.mem_pi, Prod.forall, Set.mem_univ, forall_true_left]
      exact forall_comm
    rw [e.map_apply, eq, Measure.pi_pi, Fintype.prod_prod_type_right]
    simp_rw [Measure.pi_pi]
  exact (he.symm e).comp h

lemma projection_box {ι X : Type*} {Y : ι → Type*} [MeasurableSpace X]
    [∀ i, MeasurableSpace (Y i)] {μ : Measure X} {ν : ∀ i, Measure (Y i)}
    [∀ i, SigmaFinite (ν i)] {f : ∀ i, X → Y i} {K : ∀ i, Set (Y i)}
    (mf : ∀ i, Measurable (f i))
    (rect : ∀ s : ∀ i, Set (Y i), (∀ i, MeasurableSet (s i)) →
      (∀ᶠ i in cofinite, s i = K i) →
      μ {x | ∀ i, f i x ∈ s i} = ∏' i, ν i (s i))
    (S : Finset ι)
    (mk : ∀ i ∉ S, MeasurableSet (K i))
    (unit : ∀ i ∉ S, ν i (K i) = 1) :
    MeasurePreserving (fun x (i : S) ↦ f i x)
      (μ.restrict {x | ∀ i ∉ S, f i x ∈ K i})
      (Measure.pi fun i : S ↦ ν i) := by
  classical
  have m : Measurable (fun x (i : S) ↦ f i x) := by fun_prop
  refine ⟨m, (Measure.pi_eq fun s ms ↦ ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi ms),
    Measure.restrict_apply (m (.univ_pi ms))]
  let s' (i) := if h : i ∈ S then s ⟨i,h⟩ else K i
  have e : (fun x (i : S) ↦ f i x) ⁻¹' Set.univ.pi s ∩ {x | ∀ i ∉ S, f i x ∈ K i} =
      {x | ∀ i, f i x ∈ s' i} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a,b⟩ i
      unfold s'; split
      next h => exact a ⟨i,h⟩
      next h => exact b i h
    · intro a
      exact ⟨fun i ↦ by simpa [s', i.property] using a i,
        fun i h ↦ by simpa [s', h] using a i⟩
  rw [e, rect, tprod_eq_prod (s := S)]
  · rw [← Finset.prod_attach]
    simp [s']
  · intro i hi
    simpa [s', hi] using unit i hi
  · intro i
    unfold s'; split
    · exact ms _
    · exact mk i ‹_›
  · exact mem_of_superset S.finite_toSet.compl_mem_cofinite fun i hi ↦ dite_eq_right hi

open MGL

variable {F : Type} [Field F] [NumberField F]
variable (n : ℕ) (S : Finset (Place F))

local notation "B" => Blocks.ones n
noncomputable abbrev dx (v : Place F) := (stdCharacter v.Comp).haar

structure GoodPlace (v : Place F) : Prop where
  op : IsOpen (maxK n v.Comp : Set (MGL n v.Comp))
  vol : localHaar n v.Comp (maxK n v.Comp) = 1
  crit (u : unip n v.Comp) :
    u.val ∈ maxK n v.Comp ↔ ∀ p, (B).unipotentEquiv u p ∈ v.ring

lemma eventually_goodPlace : ∀ᶠ v : Place F in cofinite, GoodPlace n v := by
  rw [Place.eventually_iff_finite]
  refine .of_forall fun v ↦ ⟨isOpen_maxK .., localHaar_maxK .., fun u ↦ ?_⟩
  rw [(B).unipotent_mem_maxK u.property]
  exact ⟨fun h p ↦ h _ _ p.2, fun h i j hij ↦ h ⟨(i,j), hij⟩⟩

variable {n S}

lemma op_goodOutside (hs : ∀ v ∉ S, GoodPlace n v) :
    IsOpen (goodOutside n S : Set (MGL n (Adele F))) := by
  classical
  let V (v : Place F) := if v ∈ S then Set.univ else (maxK n v.Comp : Set (MGL n v.Comp))
  have e : (goodOutside n S : Set (MGL n (Adele F))) =
      {g | ∀ v, eval v g ∈ V v} := by
    ext g
    change (∀ v ∉ S, _) ↔ ∀ v, _
    refine forall_congr' fun v ↦ ?_
    by_cases hv : v ∈ S <;> simp [V, hv]
  rw [e]
  refine isOpen_box (fun v ↦ ?_) ?_
  · unfold V; split
    · exact isOpen_univ
    · exact (hs v ‹_›).op
  · exact mem_of_superset S.finite_toSet.compl_mem_cofinite fun v hv ↦ ite_eq_right hv

def tailBox (S : Finset (Place F)) : Set (Adele F) :=
  {x | ∀ v ∉ S, Adele.eval v x ∈ v.ring}

lemma measurableSet_tailBox : MeasurableSet (tailBox S) := by
  simp only [tailBox, Set.ofPred_forall]
  exact .iInter fun v ↦ .iInter fun _ ↦
    (Adele.continuous_eval v).measurable v.isOpen_ring.measurableSet

lemma unipotentBox_tail (hs : ∀ v ∉ S, GoodPlace n v) :
    (unip n (Adele F)).subtype ⁻¹' (goodOutside n S : Set (MGL n (Adele F))) =
      (B).unipotentEquiv ⁻¹' Set.univ.pi (fun _ ↦ tailBox S) := by
  ext x
  change (∀ v ∉ S, ((evalU n v) x).val ∈ maxK n v.Comp) ↔ _
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    tailBox, Set.mem_ofPred_eq]
  have e (v) :
      (B).unipotentEquiv (evalU n v x) =
      fun p ↦ Adele.eval v ((B).unipotentEquiv x p) :=
    (B).unipotentEquiv_map _ x
  constructor
  · intro h p v hv
    have h' := (hs v hv).crit _ |>.mp (h v hv)
    rw [e] at h'
    exact h' p
  · intro h v hv
    rw [(hs v hv).crit, e]
    exact fun p ↦ h p v hv

lemma projects (hs : ∀ v ∉ S, GoodPlace n v)
    (ha : MeasurePreserving (fun x (v : S) ↦ Adele.eval v.val x)
      ((Adele.haar F).restrict (tailBox S))
      (Measure.pi fun v : S ↦ dx v.val)) :
    Projects n S where
  isOpen := op_goodOutside hs
  map_G :=
    (projection_box (fun v ↦ (MGL.continuous_eval v).measurable)
      (adelHaar_box n F) S (fun v hv ↦ (hs v hv).op.measurableSet)
      (fun v hv ↦ (hs v hv).vol)).map_eq
  map_U := by
    have (v : S) : SecondCountableTopology (unip n v.val.Comp) :=
      (B).unipotentHomeomorph.secondCountableTopology
    have m₁ := ((B).measurePreserving_unipotentEquiv (Adele.haar F)).restrict_preimage
      (.univ_pi (fun _ ↦ measurableSet_tailBox (S := S)))
    rw [Measure.restrict_pi_pi, ← unipotentBox_tail hs] at m₁
    have m₂ := measurePreserving_pi _ _ (fun _ : (B).Upper ↦ ha)
    have m₃ := measurePreserving_flip (fun (_ : (B).Upper) (v : S) ↦ dx v.val)
    have m₄ := measurePreserving_pi _ _ (fun v : S ↦
      (B).measurePreserving_unipotentEquiv_symm (dx v.val))
    have e : (projU n S : _ → _) = (fun x (v : S) ↦
        (B).unipotentEquiv.symm (fun p ↦ Adele.eval v.val ((B).unipotentEquiv x p))) := by
      funext x v
      apply (B).unipotentEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (B).unipotentEquiv_map (Adele.eval v.val).toRingHom x
    rw [e]
    exact (m₄.comp (m₃.comp (m₂.comp m₁))).map_eq

end ReduceProjection

open ReduceProjection

variable {F : Type} [Field F] [NumberField F]

public lemma projection_of_normalization
    (rect : RestrictedProduct.IsProductMeasure _
      (fun v : Place F ↦ (stdCharacter v.Comp).haar) (Adele.haar F))
    (unit : ∀ᶠ v : Place F in cofinite, (stdCharacter v.Comp).haar (v.ring : Set v.Comp) = 1) :
    Projection F where
  projects n := by
    have exists_finset_of_cofinite {p : Place F → Prop} (hp : ∀ᶠ v in cofinite, p v) :
        ∃ S : Finset (Place F), ∀ v ∉ S, p v := by
      change {v | ¬ p v}.Finite at hp
      exact ⟨hp.toFinset, fun v hv ↦ by simpa using hv⟩
    obtain ⟨S, hs⟩ := exists_finset_of_cofinite (unit.and (eventually_goodPlace n))
    filter_upwards [eventually_ge_atTop S] with T hT
    apply projects (fun v hv ↦ (hs v (fun h ↦ hv (hT h))).2)
    exact projection_box (fun v ↦ (Adele.continuous_eval v).measurable)
      rect T (fun v _ ↦ v.isOpen_ring.measurableSet)
      (fun v hv ↦ (hs v (fun h ↦ hv (hT h))).1)

end OAI.NumberTheory.Langlands.RS
