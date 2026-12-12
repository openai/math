import OAI.RepresentationTheory.Graded.UniversalEntries

/-!
Spanning conditions on matrix coefficients identify the image of the universal entries with the
equivariant matrices.
-/

/-! ## Detection by generating coefficients -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

namespace SpansCoordinates

variable (x : SpansCoordinates X)
include x

theorem coefficient_induction {f : G → V} (hf : IsPolynomial O f) {p : (G → V) → Prop}
    (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g))
    (atom : ∀ i s t v, p (fun g => (X i).m g s t • v)) :
    p f := by
  induction hf with
  | gen hs v =>
    replace hs := x hs
    induction hs using Submodule.span_induction generalizing v with
    | mem f h =>
      obtain ⟨i, s, t, rfl⟩ := h; exact atom i s t v
    | zero =>
      simp only [Pi.zero_apply, zero_smul]; exact zero
    | add f g _ _ h h' =>
      simp only [Pi.add_apply, add_smul]
      exact add _ _ (h v) (h' v)
    | smul z f _ h =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm z, mul_smul]
      exact h _
  | add _ _ h h' => exact add _ _ h h'

theorem inverseCoefficient_induction (r : RegularGroup O) {f : G → V} (hf : IsPolynomial O f)
    {p : (G → V) → Prop} (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g))
    (atom : ∀ i s t v, p (fun g => (X i).m g⁻¹ s t • v)) :
    p f := by
  simpa using x.coefficient_induction (hf.comp r.reg_inv)
    (p := fun h => p (fun g => h g⁻¹)) zero (fun _ _ => add _ _) atom

theorem productCoefficient_induction (r : RegularGroup O) {f : G × G → V}
    (hf : IsPolynomial (O.prod O) f)
    {p : (G × G → V) → Prop} (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g))
    (atom : ∀ i j s t s' t' v,
      p (fun g => (X i).m g.1 s t • (X j).m g.2⁻¹ s' t' • v)) :
    p f := by
  let F : G → polySub O V := fun g =>
    ⟨fun h => f (g, h), mem_polySub.mpr (hf.comp ((IsRegular.const g).pair IsRegular.id))⟩
  have hp : IsPolynomial O F := IsPolynomial.subtype hf.curry
  refine x.coefficient_induction hp (p := fun k => p (fun g => (k g.1).val g.2))
    zero (fun _ _ => add _ _) fun i s t h => ?_
  change p (fun g => (X i).m g.1 s t • h.val g.2)
  refine x.inverseCoefficient_induction r (mem_polySub.mp h.2)
    (p := fun k => p (fun g => (X i).m g.1 s t • k g.2))
    ?_ ?_ (fun j s' t' v => atom i j s t s' t' v)

  · simp only [Pi.zero_apply, smul_zero]; exact zero
  · intro _ _ h g
    simp only [Pi.add_apply, smul_add]
    exact add _ _ h g

end SpansCoordinates

private def weightedAverage (r : Reductive O) (ρ : RationalRep O V) : (G → V) →ₗ[ℂ] V :=
  integrate r.mean ∘ₗ LinearMap.pi (fun g => ρ g ∘ₗ LinearMap.proj g)

private theorem induction_of_average (r : Reductive O) (ρ : RationalRep O V)
    {p : V → Prop} (h : ∀ f, IsPolynomial O f → p (weightedAverage r ρ f)) (v : V) : p v := by
  have e : weightedAverage r ρ (fun g => ρ g⁻¹ v) = v := by
    change integrate r.mean (fun g => ρ g (ρ g⁻¹ v)) = v
    simp [← ρ.mul, r.integrate_const]
  rw [← e]
  exact h _ ((ρ.poly v).comp r.reg_inv)

theorem reynolds_integrate (r : Reductive O) (S T : MatrixModule O) (ρ : RationalRep O V)
    (l : S.mats T V →ₗ[ℂ] W) (A : S.mats T V) :
    l (reynolds r S T ρ A) =
    integrate r.mean (fun g => l (S.conjugateAction T ρ g A)) :=
  (integrate_map r.mean ((S.act T r.toRegularGroup ρ).poly A) l).symm

namespace SpansCoordinates

variable (x : SpansCoordinates X)
include x

@[elab_as_elim] theorem pair_induction (r : Reductive O) (ρ : RationalRep (O.prod O) V)
    (v : V) {p : V → Prop} (zero : p 0) (add : ∀ v w, p v → p w → p (v+w))
    (entry : ∀ i j (A : equivariantMatrices X ρ i j) s t, p (A.val s t)) :
    p v := by
  apply induction_of_average (r.prod r) ρ _ v
  intro f hf
  refine x.productCoefficient_induction r.toRegularGroup hf (p := fun f => p
      (weightedAverage _ _ f)) (by simpa)
    (fun _ _ h h' => by rw [map_add]; exact add _ _ h h') ?_
  intro i j s t s' t' v₀
  let A : (X j).mats (X i) V := Matrix.single t s' v₀
  let l := Matrix.entryLinearMap ℂ V s t'
  let B := reynolds (r.prod r) (X j).snd (X i).fst ρ A
  suffices weightedAverage (r.prod r) ρ (fun g => (X i).m g.1 s t • (X j).m g.2⁻¹ s' t' • v₀)
      = l B from by
    rw [this]
    exact entry j i ⟨B, reynolds_mem _ (X j).snd (X i).fst ρ A⟩ s t'
  unfold B
  refine Eq.trans ?_ (reynolds_integrate (r.prod r) (X j).snd (X i).fst ρ l A).symm
  change integrate _ (fun g => ρ g _) = _
  congr 1
  funext g
  change _ = (X j).snd.conjugateAction (X i).fst ρ g A s t'
  rw [MatrixModule.conjugateAction_apply]
  simp [A, Matrix.single_apply, ite_and, apply_ite (ρ.act g)]
  exact smul_comm _ _ _

end SpansCoordinates

theorem Realization.entriesSpan {m : ScalarBimodule X M} {ρ : RationalRep (O.prod O) V}
    (e : Realization m ρ) (r : Reductive O) (x : SpansCoordinates X) :
    EntriesSpan X e.matrix := by
  apply top_unique
  rintro v -
  induction v using x.pair_induction r ρ with
  | zero => exact Submodule.zero_mem _
  | add v w ih ih' => exact Submodule.add_mem _ ih ih'
  | entry i j A s t =>
    obtain ⟨a, h⟩ := e.onto A.2
    rw [← h]
    exact Submodule.subset_span ⟨i, j, a, s, t, rfl⟩

structure SpansColumns (X : I → MatrixModule O) (Z : MatrixModule O) (α : RationalRep O U) :
    Prop where
  induction (A : Matrix Z.indices Unit U)
      {p : Matrix Z.indices Unit U → Prop} (zero : p 0)
      (add : ∀ A B, p A → p B → p (A+B))
      (atom : ∀ i (B : (X i).hom Z α) (f : Matrix (X i).indices Unit ℂ),
        p (Entry.right f B.val)) : p A

structure SpansRows (X : I → MatrixModule O) (Z : MatrixModule O) (α : RationalRep O U) : Prop where
  induction (A : Matrix Unit Z.indices U)
      {p : Matrix Unit Z.indices U → Prop} (zero : p 0)
      (add : ∀ A B, p A → p B → p (A+B))
      (atom : ∀ i (B : Z.hom (X i) α) (f : Matrix Unit (X i).indices ℂ),
        p (Entry.left f B.val)) : p A

attribute [elab_as_elim] SpansColumns.induction SpansRows.induction

namespace SpansCoordinates

private abbrev trivialLine (O : CoordinateRing G) : MatrixModule O where
  indices := Unit
  matrixRep := {
    m := fun _ => 1
    one' := by ext; simp
    mul := by simp
    regular := fun _ _ => IsPolynomial.scalar.mp (IsPolynomial.const _)
  }

private theorem scalarEntry {J : Type} [Fintype J] [DecidableEq J] (L : Matrix J J ℂ) (s t : J) :
    Matrix.single () s (1 : ℂ) * (L * Matrix.single t () (1 : ℂ)) =
    L s t • (1 : Matrix Unit Unit ℂ) := by
  ext a b; cases a; cases b
  simp [Matrix.mul_apply, Matrix.single_apply]

theorem columns (x : SpansCoordinates X) (r : Reductive O)
    (Z : MatrixModule O) (α : RationalRep O U) : SpansColumns X Z α where
  induction A p hz ha hb := by
    let β : RationalRep O (Matrix Z.indices Unit U) := (trivialLine O).act Z r.toRegularGroup α
    apply induction_of_average r β _ A
    intro h hh
    refine x.inverseCoefficient_induction r.toRegularGroup hh
      (p := fun h => p (weightedAverage _ _ h))
      (by simpa) (fun _ _ h h' => by rw [map_add]; exact ha _ _ h h') ?_
    intro i s t A₀
    let B := Entry.right (Matrix.single () s (1 : ℂ)) A₀
    let f := Matrix.single t () (1 : ℂ)
    suffices weightedAverage r β (fun g => (X i).m g⁻¹ s t • A₀) =
        Entry.right f (reynolds r (X i) Z α B) from by
      rw [this]
      exact hb i ⟨_, reynolds_mem r (X i) Z α B⟩ f

    refine Eq.trans ?_ (reynolds_integrate r (X i) Z α (Entry.right f) B).symm
    change integrate _ (fun g => β g ((X i).m g⁻¹ s t • A₀)) = _
    congr 1
    funext g
    rw [map_smul]
    change _ • Entry.right (1 : Matrix Unit Unit ℂ) (Entry.left (Z.m g) (Entry.map (α g) A₀)) =
      Entry.right (Matrix.single t () (1 : ℂ)) ((X i).conjugateAction Z α g (Entry.right (Matrix.single () s 1) A₀))
    rw [MatrixModule.conjugateAction_def, Entry.map_right, Entry.left_right,
        ← Entry.right_mul (M := (X i).m g⁻¹),
      ← Entry.right_mul, scalarEntry, map_smul, LinearMap.smul_apply]

theorem rows (x : SpansCoordinates X) (r : Reductive O)
    (Z : MatrixModule O) (α : RationalRep O U) : SpansRows X Z α where
  induction A p hz ha hb := by
    let β : RationalRep O (Matrix Unit Z.indices U) := Z.act (trivialLine O) r.toRegularGroup α
    apply induction_of_average r β _ A
    intro h hh
    refine x.coefficient_induction hh (p := fun h => p (weightedAverage _ _ h))
      (by simpa) (fun _ _ h h' => by rw [map_add]; exact ha _ _ h h') ?_
    intro i s t A₀
    let B := Entry.left (Matrix.single t () (1 : ℂ)) A₀
    let f := Matrix.single () s (1 : ℂ)
    suffices weightedAverage r β (fun g => (X i).m g s t • A₀) =
        Entry.left f (reynolds r Z (X i) α B) from by
      rw [this]
      exact hb i ⟨_, reynolds_mem r Z (X i) α B⟩ f
    refine Eq.trans ?_ (reynolds_integrate r Z (X i) α (Entry.left f) B).symm
    change integrate _ (fun g => β g ((X i).m g s t • A₀)) = _
    congr 1
    funext g
    rw [map_smul]
    change _ • Entry.right (Z.m g⁻¹) (Entry.left (1 : Matrix Unit Unit ℂ) (Entry.map (α g) A₀)) =
      Entry.left (Matrix.single () s (1 : ℂ)) (Z.conjugateAction (X i) α g (Entry.left (Matrix.single t () 1) A₀))
    rw [MatrixModule.conjugateAction_def, Entry.map_left, Entry.left_right,
      ← Entry.left_mul ((X i).m g), ← Entry.left_mul, scalarEntry, map_smul, LinearMap.smul_apply, map_smul]

end SpansCoordinates

variable (p : H →* G) (hp : IsRegular P O p)
    {S T : MatrixModule O} {α : RationalRep O U}

theorem pullback_mem {A : S.mats T U} (hA : A ∈ S.hom T α) :
    A ∈ (S.restrictAlong p hp).hom (T.restrictAlong p hp) (α.along p hp) :=
  (MatrixModule.mem_hom ..).mpr fun h => (MatrixModule.mem_hom ..).mp hA (p h)

theorem pullback_mem_iff (hs : Function.Surjective p) {A : S.mats T U} :
    A ∈ (S.restrictAlong p hp).hom (T.restrictAlong p hp) (α.along p hp) ↔
    A ∈ S.hom T α := by
  refine ⟨fun hA => (MatrixModule.mem_hom ..).mpr fun g => ?_, pullback_mem p hp⟩
  obtain ⟨h, rfl⟩ := hs g
  exact (MatrixModule.mem_hom ..).mp hA h

theorem SpansColumns.pullback (h : SpansColumns X T α) :
    SpansColumns (fun i => (X i).restrictAlong p hp) (T.restrictAlong p hp) (α.along p hp) where
  induction A _ hz ha hb := h.induction A hz ha fun i B f =>
    hb i ⟨B.val, pullback_mem p hp B.2⟩ f

theorem SpansRows.pullback (h : SpansRows X T α) :
    SpansRows (fun i => (X i).restrictAlong p hp) (T.restrictAlong p hp) (α.along p hp) where
  induction A _ hz ha hb := h.induction A hz ha fun i B f =>
    hb i ⟨B.val, pullback_mem p hp B.2⟩ f

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

/-!
## Matrix kernel equivalence

Realizing every matrix bimodule by a kernel.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

namespace ScalarBimodule

variable {m : ScalarBimodule X M} {F : EntryFamily X M V} {ρ : RationalRep (O.prod O) V}
    (r : Reductive O)
include r

theorem Universal.injective (h : m.Universal F) (i j : I) :
    Function.Injective (F i j) := by
  intro a b hab
  rw [← m.sum_averagedEntries r a, ← m.sum_averagedEntries r b]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hs := h.factors_lift (m.averagedEntries_natural r (i' := i) (j' := j) s t)
  rw [← hs, ← hs, hab]

theorem Natural.onto (h : m.Natural F) (s : EntriesSpan X F)
    (hF : ∀ i j a, F i j a ∈ equivariantMatrices X ρ i j)
    {A : (X i).mats (X j) V} (hA : A ∈ equivariantMatrices X ρ i j) :
    ∃ a, F i j a = A := by
  rw [← doubleReynolds_eq r hA]
  change doubleReynolds _ _ _ _ _ ∈ (F i j).range
  clear hA
  induction A using matrix_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add M N ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
  | single q t v =>
    induction v using s.induction with
    | zero => simp
    | add v w ih ih' =>
      rw [Matrix.single_add, map_add]
      exact Submodule.add_mem _ ih ih'

    | entry k l a s' t' =>
      rw [← isolate_entry]
      let M := Matrix.single q s' (1 : ℂ)
      let N := Matrix.single t' t (1 : ℂ)
      refine ⟨m.left (scalarProjection r X l j M) (m.right (scalarProjection r X i k N) a), ?_⟩
      rw [h.left, h.right]
      exact (doubleReynolds_left_right (Z := X j) (Y := X i) r M N (hF k l a)).symm

def Universal.toRealization (h : m.Universal F) : Realization m (h.action r.toRegularGroup) where
  matrix := F
  natural := h.natural
  mem := h.mem_equivariantMatrices r.toRegularGroup
  injective := h.injective r
  onto hA := h.natural.onto r h.entriesSpan (fun _ _ => h.mem_equivariantMatrices r.toRegularGroup) hA

theorem exists_realization (m : ScalarBimodule X M) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : RationalRep (O.prod O) V) (e : Realization m ρ), m.Universal e.matrix :=
  ⟨m.coend, inferInstance, inferInstance, _, m.universal.toRealization r, m.universal⟩

open OAI.CategoryTheory.BigradedDG (Cochain)

theorem RespectsComplex.exists_chainRealization {m : ScalarBimodule X M}
    {C : ∀ i j, Complex ℂ (M i j)} (h : m.RespectsComplex C) :
    ∃ (K : Cochain) (ρ : RationalRep (O.prod O) K.V) (e : Realization m ρ),
      EquivariantComplex K.cx ρ ∧ e.RespectsComplex C K.cx ∧ m.Universal e.matrix :=
  ⟨.bundle (m.universal.complex h), _, m.universal.toRealization r,
    m.universal.equivariantComplex h r.toRegularGroup, m.universal.chainCompatible h, m.universal⟩

end ScalarBimodule

theorem pseudoinverse (r : Reductive O) {ρ : RationalRep O V} {σ : RationalRep O W}
    {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) :
    ∃ g : W →ₗ[ℂ] V, σ.Intertwines ρ g ∧ ∀ v, f (g (f v)) = f v := by
  obtain ⟨p, hp⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨q, hq⟩ := p.exists_extend
  have e : f ∘ₗ (q ∘ₗ f) = f := by
    rw [← hq] at hp
    exact LinearMap.ext fun v =>
      congrArg Subtype.val (LinearMap.congr_fun hp (f.rangeRestrict v))

  replace e := congrArg (r.average ρ σ) e
  rw [r.average_post h, r.average_pre h, r.average_of_maps h] at e
  exact ⟨_, r.maps_average _ _ q, LinearMap.congr_fun e⟩

abbrev mapCoefficients {ρ : RationalRep (O.prod O) V} {σ : RationalRep (O.prod O) W}
    {f : V →ₗ[ℂ] W} (X : I → MatrixModule O) (hf : ρ.Intertwines σ f) (i j : I) :
    equivariantMatrices X ρ i j →ₗ[ℂ] equivariantMatrices X σ i j :=
  (X i).snd.coeff (X j).fst hf

section conservative

variable {ρ : RationalRep (O.prod O) V} {σ : RationalRep (O.prod O) W}
    {f : V →ₗ[ℂ] W} (r : Reductive O) (x : SpansCoordinates X) (hf : ρ.Intertwines σ f)
include r x

theorem injective_iff :
    Function.Injective f ↔ ∀ i j, Function.Injective (mapCoefficients X hf i j) := by
  constructor
  · exact fun h i j _ _ e => Subtype.ext (Matrix.ext fun s t =>
      h (congrArg (fun y => y.val s t) e))
  intro h
  obtain ⟨g, hg, e⟩ := pseudoinverse (r.prod r) hf
  have left : Function.LeftInverse g f := by
    intro v
    induction v using x.pair_induction r ρ with
    | zero => simp
    | add v w ih ih' => rw [map_add,map_add,ih,ih']
    | entry i j A s t =>
      have ha : mapCoefficients X hg i j (mapCoefficients X hf i j A) = A :=
        h i j (Subtype.ext (Matrix.ext fun s t => e _))
      exact congrArg (fun a => a.val s t) ha
  exact left.injective

theorem surjective_iff :
    Function.Surjective f ↔ ∀ i j, Function.Surjective (mapCoefficients X hf i j) := by
  constructor
  · intro h i j B
    obtain ⟨g, hg, e⟩ := pseudoinverse (r.prod r) hf
    have right : Function.RightInverse g f := by
      intro w
      obtain ⟨v, rfl⟩ := h w
      exact e v
    exact ⟨mapCoefficients X hg i j B, Subtype.ext (Matrix.ext fun s t => right _)⟩

  intro h w
  change w ∈ f.range
  induction w using x.pair_induction r σ with
  | zero => exact Submodule.zero_mem _
  | add v w ih ih' => exact Submodule.add_mem _ ih ih'
  | entry i j B s t =>
    obtain ⟨A, rfl⟩ := h i j B
    exact ⟨A.val s t, rfl⟩

theorem bijective_iff :
    Function.Bijective f ↔ ∀ i j, Function.Bijective (mapCoefficients X hf i j) := by
  simp only [Function.Bijective, injective_iff r x hf, surjective_iff r x hf, forall_and]

end conservative

namespace Realization

variable {ρ : RationalRep (O.prod O) V} {σ : RationalRep (O.prod O) W}
    {f : V →ₗ[ℂ] W} {m : ScalarBimodule X M} (e : Realization m ρ)
    (r : Reductive O) (x : SpansCoordinates X)
include r x

theorem maps_iff (f : V →ₗ[ℂ] W) :
    ρ.Intertwines σ f ↔ ∀ i j a, Entry.map f (e.matrix i j a) ∈ equivariantMatrices X σ i j :=
  (e.entriesSpan r x).maps_iff (fun _ _ => e.mem) f

theorem comm_iff (f : V →ₗ[ℂ] W) (g : G × G) (d : W →ₗ[ℂ] W) :
    (∀ v, f (ρ g v) = d (f v)) ↔
    (∀ i j a, Entry.map d (Entry.map f (e.matrix i j a)) =
      Entry.left ((X j).m g.1⁻¹) (Entry.right ((X i).m g.2)
        (Entry.map f (e.matrix i j a)))) :=
  (e.entriesSpan r x).comm_iff (fun _ _ => e.mem) f g d

theorem chainCompatible_iff {C : ∀ i j, Complex ℂ (M i j)}
    {D : Complex ℂ V} {E : Complex ℂ W} (h : e.RespectsComplex C D) :
    ChainCompatible D E f ↔ ∀ i j, ChainCompatible (C i j) (Entry.cx _ _ E)
      (Entry.map f ∘ₗ e.matrix i j) :=
  (e.entriesSpan r x).chainCompatible_iff h

theorem bijective {d : Realization m σ} (h : FactorsEntries e.matrix d.matrix f) :
    Function.Bijective f := by
  have hf := (e.maps_iff (σ := σ) r x f).mpr (fun i j a => h i j a ▸ d.mem a)
  rw [bijective_iff r x hf]
  intro i j
  have eq : (mapCoefficients X hf i j) ∘ (e.matrixEquiv i j) = (d.matrixEquiv i j) :=
    funext fun a => Subtype.ext (h i j a)
  exact (Function.Bijective.of_comp_iff _ (e.matrixEquiv i j).bijective).mp
    (eq ▸ (d.matrixEquiv i j).bijective)

theorem universal : m.Universal e.matrix where
  natural := e.natural
  entriesSpan := e.entriesSpan r x
  lifts {W} _ _ {F} h := by
    obtain ⟨U, _, _, α, d, hd⟩ := m.exists_realization r
    obtain ⟨g, hg⟩ := hd.lifts h
    obtain ⟨f, hf⟩ := hd.lifts e.natural
    let t := LinearEquiv.ofBijective f (d.bijective r x hf)
    refine ⟨g ∘ₗ t.symm.toLinearMap, fun i j a => ?_⟩
    rw [← hf, ← hg]
    exact Matrix.ext fun _ _ => congrArg g (t.symm_apply_apply _)

def lift {F : EntryFamily X M U} (r : Reductive O) (x : SpansCoordinates X)
    (e : Realization m ρ) (h : m.Natural F) : V →ₗ[ℂ] U :=
  (e.universal r x).lift h

theorem factors_lift {F : EntryFamily X M U} (h : m.Natural F) :
    FactorsEntries e.matrix F (e.lift r x h) :=
  (e.universal r x).factors_lift h

theorem exists_factorization {F : EntryFamily X M U} (h : m.Natural F) :
    ∃ f, FactorsEntries e.matrix F f :=
  (e.universal r x).lifts h

end Realization

/-! ## Maps of bimodules -/

variable {N : I → I → Type} [∀ i j, AddCommGroup (N i j)] [∀ i j, Module ℂ (N i j)]

structure ScalarBimodule.Respects (m : ScalarBimodule X M) (n : ScalarBimodule X N)
    (g : ∀ i j, M i j →ₗ[ℂ] N i j) : Prop where
  left {i j k : I} (f : ScalarIntertwiner X j k) (a : M i j) :
    g i k (m.left f a) = n.left f (g i j a)
  right {i j k : I} (f : ScalarIntertwiner X i j) (a : M j k) :
    g i k (m.right f a) = n.right f (g j k a)

abbrev ScalarBimodule.RespectsEnd (m : ScalarBimodule X M) := m.Respects m

theorem ScalarBimodule.Natural.comp {m : ScalarBimodule X M} {n : ScalarBimodule X N}
    {g : ∀ i j, M i j →ₗ[ℂ] N i j}
    {F : EntryFamily X N V} (h : n.Natural F) (hg : m.Respects n g) :
    m.Natural (fun i j => F i j ∘ₗ g i j) where
  left f a := by rw [LinearMap.comp_apply,hg.left,h.left]; rfl
  right f a := by rw [LinearMap.comp_apply,hg.right,h.right]; rfl

namespace Realization

variable {m : ScalarBimodule X M} {n : ScalarBimodule X N}
    {ρ : RationalRep (O.prod O) V} {σ : RationalRep (O.prod O) W}
    (e : Realization m ρ) (d : Realization n σ)

theorem map_universal {g : ∀ i j, M i j →ₗ[ℂ] N i j}
    (h : m.Universal e.matrix) (hg : m.Respects n g) :
    ∃ f, ρ.Intertwines σ f ∧ FactorsEntries e.matrix (fun i j => d.matrix i j ∘ₗ g i j) f := by
  obtain ⟨f, hf⟩ := h.lifts (d.natural.comp hg)
  refine ⟨f, (h.entriesSpan.maps_iff (fun _ _ => e.mem) f).mpr ?_, hf⟩
  intro i j a
  rw [hf]
  exact d.mem _

def inducedMap {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f)
    (i j : I) : M i j →ₗ[ℂ] N i j :=
  (d.matrixEquiv i j).symm.toLinearMap ∘ₗ mapCoefficients X h i j ∘ₗ
    (e.matrixEquiv i j).toLinearMap

theorem matrix_inducedMap {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) (i j : I) (a : M i j) :
    d.matrix i j (e.inducedMap d h i j a) = Entry.map f (e.matrix i j a) :=
  d.matrix_equiv_symm _

theorem respects_inducedMap {f : V →ₗ[ℂ] W} (h : ρ.Intertwines σ f) :
    m.Respects n (e.inducedMap d h) where
  left f a := d.injective _ _ (by rw [matrix_inducedMap, d.matrix_left, matrix_inducedMap, e.matrix_left, Entry.map_left])
  right f a := d.injective _ _ (by rw [matrix_inducedMap, d.matrix_right, matrix_inducedMap, e.matrix_right, Entry.map_right])

end Realization

theorem ScalarBimodule.Respects.pseudoinverse {m : ScalarBimodule X M} {n : ScalarBimodule X N}
    (r : Reductive O) {g : ∀ i j, M i j →ₗ[ℂ] N i j} (h : m.Respects n g) :
    ∃ p, n.Respects m p ∧ ∀ i j a, g i j (p i j (g i j a)) = g i j a := by
  obtain ⟨_, _, _, _, e, he⟩ := m.exists_realization r
  obtain ⟨_, _, _, _, d, _⟩ := n.exists_realization r
  obtain ⟨f, hf, rf⟩ := e.map_universal d he h
  obtain ⟨q, hq, hfq⟩ := MatrixKernel.pseudoinverse (r.prod r) hf
  refine ⟨d.inducedMap e hq, d.respects_inducedMap e hq, fun i j a => d.injective i j ?_⟩
  specialize rf i j
  simp only [LinearMap.comp_apply] at rf
  rw [← rf, Realization.matrix_inducedMap, ← rf]
  exact Matrix.ext fun _ _ => hfq _

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
