import OAI.RepresentationTheory.Graded.ScalarBimodule

/-!
The coend of a scalar bimodule supplies universal matrix entries. Its universal property induces the
group action, grading and differential.
-/

/-! ## Universal matrix cocones -/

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

abbrev EntryFamily (X : I → MatrixModule O) (M : I → I → Type)
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]
    (V : Type) [AddCommGroup V] [Module ℂ V] :=
  ∀ i j, M i j →ₗ[ℂ] (X i).mats (X j) V

def FactorsEntries (F : EntryFamily X M V) (E : EntryFamily X M W) (f : V →ₗ[ℂ] W) : Prop :=
  ∀ i j a, Entry.map f (F i j a) = E i j a

theorem FactorsEntries.entry {F : EntryFamily X M V} {E : EntryFamily X M W} {f : V →ₗ[ℂ] W}
    (h : FactorsEntries F E f) (a : M i j) (s t) :
    f (F i j a s t) = E i j a s t :=
  congrArg (fun x => x s t) (h i j a)

namespace ScalarBimodule

structure Universal (m : ScalarBimodule X M) (F : EntryFamily X M V) : Prop where
  natural : m.Natural F
  entriesSpan : EntriesSpan X F
  lifts {W : Type} [AddCommGroup W] [Module ℂ W] {E : EntryFamily X M W} :
    m.Natural E → ∃ f, FactorsEntries F E f

def Universal.lift {m : ScalarBimodule X M} {F : EntryFamily X M V} (h : m.Universal F)
    {E : EntryFamily X M W} (e : m.Natural E) : V →ₗ[ℂ] W :=
  (h.lifts e).choose

theorem Universal.factors_lift {m : ScalarBimodule X M} {F : EntryFamily X M V} (h : m.Universal F)
    {E : EntryFamily X M W} (e : m.Natural E) : FactorsEntries F E (h.lift e) :=
  (h.lifts e).choose_spec

theorem Natural.map {m : ScalarBimodule X M} {F : EntryFamily X M V} (h : m.Natural F)
    (f : V →ₗ[ℂ] W) :
    m.Natural (fun i j => Entry.map f ∘ₗ F i j) where
  left g a := by simp only [LinearMap.comp_apply,h.left,Entry.map_left]
  right g a := by simp only [LinearMap.comp_apply,h.right,Entry.map_right]

/-! ## Construction via scalar functionals -/

variable (m : ScalarBimodule X M)

def ScalarFunctional := {F : EntryFamily X M ℂ // m.Natural F}

private def evalEntry (i j : I) (s : (X j).indices) (t : (X i).indices) :
    M i j →ₗ[ℂ] m.ScalarFunctional → ℂ :=
  LinearMap.pi fun p => Matrix.entryLinearMap ℂ ℂ s t ∘ₗ p.1 i j

/-- The two-sided coend, realized by scalar functions. -/
def coend : Submodule ℂ (m.ScalarFunctional → ℂ) :=
  Submodule.span ℂ {v | ∃ i j a s t, m.evalEntry i j s t a = v}

def universalEntries : EntryFamily X M m.coend := fun i j =>
 { toFun a := Matrix.of fun s t =>
    ⟨m.evalEntry i j s t a, Submodule.subset_span ⟨i, j, a, s, t, rfl⟩⟩
   map_add' _ _ := Matrix.ext fun _ _ => Subtype.ext (map_add ..)
   map_smul' _ _ := Matrix.ext fun _ _ => Subtype.ext (map_smul ..) }

private theorem universalEntries_project (p : m.ScalarFunctional) :
    FactorsEntries m.universalEntries p.1 (LinearMap.proj p ∘ₗ m.coend.subtype) := fun _ _ _ => rfl

private theorem ext_universalEntries {A B : (X i).mats (X j) m.coend}
    (h : ∀ p, Entry.map (LinearMap.proj p ∘ₗ m.coend.subtype) A =
        Entry.map (LinearMap.proj p ∘ₗ m.coend.subtype) B) : A = B :=
  Matrix.ext fun s t => Subtype.ext (funext fun p => congrArg (fun z => z s t) (h p))

theorem universal : m.Universal m.universalEntries where
  natural := {
    left f a := by
      apply m.ext_universalEntries; intro p
      rw [m.universalEntries_project p, Entry.map_left, m.universalEntries_project p, p.2.left]
    right f a := by
      apply m.ext_universalEntries; intro p
      rw [m.universalEntries_project p, Entry.map_right, m.universalEntries_project p, p.2.right] }
  entriesSpan := by
    apply top_unique
    intro x _
    let S := Submodule.span ℂ {v | ∃ i j a s t, m.universalEntries i j a s t = v}
    have h : m.coend ≤ S.map m.coend.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, j, a, s, t, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨i, j, a, s, t, rfl⟩, rfl⟩

    obtain ⟨y, yS, e⟩ := h x.2
    have : y = x := Subtype.ext e
    exact this ▸ yS
  lifts {W} _ _ {E} he := by
    let q : Module.Dual ℂ W → m.ScalarFunctional := fun l => ⟨_, he.map l⟩
    let f : m.coend →ₗ[ℂ] Module.Dual ℂ W → ℂ :=
      LinearMap.pi fun l => LinearMap.proj (q l) ∘ₗ m.coend.subtype
    let d : W →ₗ[ℂ] Module.Dual ℂ W → ℂ := LinearMap.pi fun l => l
    obtain ⟨g, hg⟩ := d.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr fun _ _ e => dual_ext fun l => congrFun e l)
    refine ⟨g ∘ₗ f, fun i j a => Matrix.ext fun s t => ?_⟩
    change (g ∘ₗ d) (E i j a s t) = _
    rw [hg, LinearMap.id_apply]

/-! ## Action -/

namespace Universal

variable {m : ScalarBimodule X M} {F : EntryFamily X M V}

private def conj (F : EntryFamily X M V) (g : G × G) : EntryFamily X M V :=
  fun i j => Entry.left ((X j).m g.1⁻¹) ∘ₗ Entry.right ((X i).m g.2) ∘ₗ F i j

variable (h : m.Universal F)
include h

private theorem natural_conj (g : G × G) : m.Natural (conj F g) where
  left f a := by
    simp only [conj, LinearMap.comp_apply, h.natural.left]
    rw [← Entry.left_right, ← Entry.left_mul, ← Entry.left_mul,
      (MatrixModule.mem_scalar ..).mp f.2 _]
  right f a := by
    simp only [conj, LinearMap.comp_apply, h.natural.right]
    conv_rhs => rw [← Entry.left_right]
    rw [← Entry.right_mul, ← Entry.right_mul, (MatrixModule.mem_scalar ..).mp f.2 _]

def groupMap (g : G × G) : V →ₗ[ℂ] V :=
  h.lift (h.natural_conj g)

theorem map_groupMap (g : G × G) (a : M i j) :
    Entry.map (h.groupMap g) (F i j a) =
    Entry.left ((X j).m g.1⁻¹) (Entry.right ((X i).m g.2) (F i j a)) :=
  h.factors_lift (h.natural_conj g) i j a

def action (r : RegularGroup O) : RationalRep (O.prod O) V where
  act := h.groupMap
  one v := by
    have e : h.groupMap 1 = LinearMap.id :=
      h.entriesSpan.ext fun i j a => by
        simp only [map_groupMap, Prod.fst_one, Prod.snd_one, inv_one, MatrixModule.one,
          Entry.left_one, Entry.right_one]; rfl
    rw [e, LinearMap.id_apply]

  mul g g' v := by
    have e : h.groupMap (g*g') = h.groupMap g ∘ₗ h.groupMap g' :=
      h.entriesSpan.ext fun i j a => by
        rw [Entry.map_comp, map_groupMap, map_groupMap, Entry.map_left, Entry.map_right,
            map_groupMap]
        conv_rhs =>
          enter [2]
          rw [← Entry.left_right, ← Entry.right_mul]
        rw [← Entry.left_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, MatrixModule.mul,
            MatrixModule.mul]
    rw [e, LinearMap.comp_apply]
  poly v := by
    induction v using h.entriesSpan.induction with
    | zero =>
      simp only [map_zero]
      exact IsPolynomial.const _
    | add v w ih ih' =>
      simp only [map_add]; exact ih.add ih'
    | entry i j a s t =>
      have h1 : IsPolynomial (O.prod O) (fun g => Entry.map (h.groupMap g) (F i j a)) := by
        simp only [map_groupMap]
        exact ((X j).matrixRep.poly.comp (r.reg_inv.comp IsRegular.fst)).bilinear
          (((X i).matrixRep.poly.comp IsRegular.snd).bilinear (U := (X i).mats (X j) V) (IsPolynomial.const (F i j a)) Entry.right)
          Entry.left
      exact h1.map (Matrix.entryLinearMap ℂ V s t)

theorem mem_equivariantMatrices (r : RegularGroup O) (a : M i j) :
    F i j a ∈ equivariantMatrices X (h.action r) i j :=
  mem_hom.mpr fun g => h.map_groupMap g a

end Universal
end ScalarBimodule

/-! ## Detecting link and equivariance by tests -/

namespace EntriesSpan

variable {F : EntryFamily X M V} (h : EntriesSpan X F)
include h

theorem chainCompatible_iff {f : V →ₗ[ℂ] W} {C : ∀ i j, Complex ℂ (M i j)}
    {D : Complex ℂ V} {E : Complex ℂ W} (hF : ∀ i j, ChainCompatible (C i j) (Entry.cx _ _ D)
        (F i j)) :
    ChainCompatible D E f ↔ ∀ i j, ChainCompatible (C i j) (Entry.cx _ _ E)
      (Entry.map f ∘ₗ F i j) := by
  refine ⟨fun hf i j => (Entry.chainCompatible_map hf).comp (hF i j), fun hf => ⟨?_, ?_⟩⟩
  · rw [graded_iff]
    intro z v
    induction v using h.induction with
    | entry i j a s t =>
      have h₁ := (Entry.chainCompatible_iff.mp (hF i j) s t).grade.scale z a
      change F i j (scale (C i j).toGrading z a) s t = scale _ _ (F i j a s t) at h₁
      rw [← h₁]
      exact (Entry.chainCompatible_iff.mp (hf i j) s t).grade.scale z a
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih']

  · intro v
    induction v using h.induction with
    | entry i j a s t =>
      have h₁ := (Entry.chainCompatible_iff.mp (hF i j) s t).d a
      change F i j ((C i j).d a) s t = D.d (F i j a s t) at h₁
      rw [← h₁]
      exact (Entry.chainCompatible_iff.mp (hf i j) s t).d a
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih']

theorem equivariantComplex {C : ∀ i j, Complex ℂ (M i j)}
    {D : Complex ℂ V} (hF : ∀ i j, ChainCompatible (C i j) (Entry.cx _ _ D) (F i j))
    {ρ : RationalRep (O.prod O) V}
    (hρ : ∀ i j a, F i j a ∈ equivariantMatrices X ρ i j) : EquivariantComplex D ρ := by
  intro g
  rw [h.chainCompatible_iff hF]
  intro i j
  have e : Entry.map (ρ g) ∘ₗ F i j =
      Entry.left ((X j).m g.1⁻¹) ∘ₗ Entry.right ((X i).m g.2) ∘ₗ F i j :=
    LinearMap.ext fun a => mem_hom.mp (hρ i j a) g
  rw [e]
  exact (Entry.chainCompatible_left D _).comp ((Entry.chainCompatible_right D _).comp (hF i j))

theorem comm_iff {ρ : RationalRep (O.prod O) V}
    (hρ : ∀ i j a, F i j a ∈ equivariantMatrices X ρ i j)
    (f : V →ₗ[ℂ] W) (g : G × G) (d : W →ₗ[ℂ] W) :
    (∀ v, f (ρ g v) = d (f v)) ↔
    (∀ i j a, Entry.map d (Entry.map f (F i j a)) =
      Entry.left ((X j).m g.1⁻¹) (Entry.right ((X i).m g.2) (Entry.map f (F i j a)))) := by
  have hs (i j : I) (a : M i j) : Entry.map (ρ g) (F i j a) =
      Entry.left ((X j).m g.1⁻¹) (Entry.right ((X i).m g.2) (F i j a)) :=
    mem_hom.mp (hρ i j a) g
  simp only [← Entry.map_right, ← Entry.map_left, ← hs, ← Entry.map_comp]
  constructor
  · intro hf i j a
    exact Matrix.ext fun s t => (hf _).symm
  · intro hf v
    exact LinearMap.congr_fun (h.ext hf).symm v

theorem maps_iff {ρ : RationalRep (O.prod O) V} {σ : RationalRep (O.prod O) W}
    (hρ : ∀ i j a, F i j a ∈ equivariantMatrices X ρ i j)
    (f : V →ₗ[ℂ] W) :
    ρ.Intertwines σ f ↔ ∀ i j a, Entry.map f (F i j a) ∈ equivariantMatrices X σ i j :=
  ⟨fun hf i j a => mem_hom.mpr fun g => (h.comm_iff hρ f g _).mp (hf g) i j a,
   fun hf g => (h.comm_iff hρ f g _).mpr fun i j a => mem_hom.mp (hf i j a) g⟩

end EntriesSpan

/-! ## Inducing DG structure -/

namespace ScalarBimodule.Universal

variable {m : ScalarBimodule X M} {F : EntryFamily X M V} (h : m.Universal F)
    {C : ∀ i j, Complex ℂ (M i j)} (hc : m.RespectsComplex C)
include h hc

private theorem natural_scale (z : GradingTorus) :
    m.Natural (fun i j => F i j ∘ₗ scale (C i j).toGrading z) where
  left f a := by rw [LinearMap.comp_apply,← (hc.left f).grade.scale,h.natural.left]; rfl
  right f a := by rw [LinearMap.comp_apply,← (hc.right f).grade.scale,h.natural.right]; rfl

private theorem natural_d :
    m.Natural (fun i j => F i j ∘ₗ (C i j).d) where
  left f a := by rw [LinearMap.comp_apply,← (hc.left f).d,h.natural.left]; rfl
  right f a := by rw [LinearMap.comp_apply,← (hc.right f).d,h.natural.right]; rfl

private def gradingAction (z : GradingTorus) : V →ₗ[ℂ] V :=
  h.lift (h.natural_scale hc z)

private theorem gradingAction_entry (z : GradingTorus) (a : M i j) (s t) :
    h.gradingAction hc z (F i j a s t) =
    F i j (scale (C i j).toGrading z a) s t :=
  (h.factors_lift (h.natural_scale hc z)).entry a s t

private def differential : V →ₗ[ℂ] V :=
  h.lift (h.natural_d hc)

private theorem differential_entry (a : M i j) (s t) :
    h.differential hc (F i j a s t) = F i j ((C i j).d a) s t :=
  (h.factors_lift (h.natural_d hc)).entry a s t

private def torusAction : RationalRep torusCoords V where
  act := h.gradingAction hc
  one v := by
    induction v using h.entriesSpan.induction with
    | entry i j a s t => rw [gradingAction_entry,RationalRep.one]
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih']
  mul z z' v := by
    induction v using h.entriesSpan.induction with
    | entry i j a s t => rw [gradingAction_entry,gradingAction_entry,gradingAction_entry,RationalRep.mul]
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih']
  poly v := by
    induction v using h.entriesSpan.induction with
    | entry i j a s t =>
      simp only [gradingAction_entry]
      exact ((scale (C i j).toGrading).poly a).map
        (Matrix.entryLinearMap ℂ V s t ∘ₗ F i j)
    | zero => simp only [map_zero]; exact IsPolynomial.const _
    | add v w ih ih' => simp only [map_add]; exact ih.add ih'

def complex : Complex ℂ V where
  toGrading := install (h.torusAction hc)
  d := h.differential hc
  d_sq v := by
    induction v using h.entriesSpan.induction with
    | entry i j a s t => rw [differential_entry,differential_entry,Complex.d_sq,map_zero]; rfl
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih',add_zero]
  d_mem := by
    change Shift _ _ step (h.differential hc)
    rw [shift_iff, scale_install]
    intro z v
    change h.gradingAction hc z _ = _ • h.differential hc (h.gradingAction hc z v)
    induction v using h.entriesSpan.induction with
    | entry i j a s t =>
      rw [differential_entry, gradingAction_entry, gradingAction_entry, differential_entry, scale_d,
          map_smul]
      simp
    | zero => simp
    | add v w ih ih' => simp only [map_add,ih,ih',smul_add]

theorem chainCompatible (i j : I) :
    ChainCompatible (C i j) (Entry.cx _ _ (h.complex hc)) (F i j) :=
  Entry.chainCompatible_iff.mpr fun s t => {
    grade := by
      rw [graded_iff]
      change (scale _).Intertwines (scale (install (h.torusAction hc))) _
      rw [scale_install]
      exact fun z a => (h.gradingAction_entry hc z a s t).symm
    d := fun a => (h.differential_entry hc a s t).symm
  }

theorem equivariantComplex (r : RegularGroup O) : EquivariantComplex (h.complex hc) (h.action r) :=
  h.entriesSpan.equivariantComplex (h.chainCompatible hc)
    (fun _ _ a => h.mem_equivariantMatrices r a)

end ScalarBimodule.Universal
end MatrixKernel

end

end OAI.RepresentationTheory.Graded
