module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Dense

/-!
# The cofinal diagram of Lie stages

Every level is canonically skew equivalent to a chosen stage. In particular
indexing scenarios can treat the chosen stages as cofinal in any of:

* all levels with skew transitions;
* straight levels with ordinary transitions;
* either of these requiring cofinite retention.

The canonical skew equivalences come from the kernel of the projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections TimeGroup Function
open Filter hiding map

variable {B : Base} (T : Tower B)
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}

/-- The chosen time section has no drift at this level. -/
def Straight (m : PrimeMotion B.P G) : Prop :=
  ∃ f, T.Proj m (map f)

lemma straight_motion (q : LieQuotient T.K) : T.Straight (T.motion q) :=
  ⟨_, T.proj_motion q⟩

variable [T.Valid]

theorem isLevel (q : LieQuotient T.K) : (T.motion q).IsLevel := Valid.level q

theorem retained_cofinite (q : LieQuotient T.K) :
    (T.motion q).retained ∈ Filter.cofinite := Valid.retained_cofinite q

theorem transition {q r : LieQuotient T.K} (h : q ≤ r) :
    (T.motion r).Transition (T.motion q) (map (LieQuotient.projOfLE h)) :=
  Valid.transition h

variable {T}

namespace Proj

variable {f : T.Z →ₜ* TimeGroup G} {g : T.Z →ₜ* TimeGroup H}

/-- Factorization through any sufficiently fine stage. -/
lemma factor_eventually (h : T.Proj m f) :
    ∀ᶠ q in atTop, ∃ u, (T.motion q).Transition m u ∧ u.comp (map q.proj) = f := by
  obtain ⟨r,u,hu,rfl⟩ := h
  filter_upwards [eventually_ge_atTop r] with q h
  refine ⟨_, hu.comp (T.transition h), DFunLike.ext _ _ ?_⟩
  rintro ⟨_,_⟩
  simp

lemma unique [T2Space G] (h : T.Proj m f) {f' : T.Z →ₜ* TimeGroup G}
    (h' : T.Proj m f') : f = f' := by
  obtain ⟨q,⟨u,hu,rfl⟩,v,hv,rfl⟩ := (h.factor_eventually.and h'.factor_eventually).exists
  rw [(T.isLevel _).transition_unique hu hv]

lemma straight_iff [T2Space G] (h : T.Proj m f) :
    T.Straight m ↔ f = map (compactPart f) := by
  constructor
  · rintro ⟨u,hu⟩
    rw [h.unique hu, compactPart_map]
  · exact fun e => ⟨_, e ▸ h⟩

variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

omit [T.Valid] in
lemma surjective (h : T.Proj m f) (hm : m.IsLevel) : Surjective f := by
  obtain ⟨q,u,hu,rfl⟩ := h
  exact (hm.transition_surjective hu).comp
    ((TimePreserving.map _).surjective q.proj_surjective)

/-- Projections detect transitions: these are exactly the factorizations between
the projections. -/
lemma transition_iff [T2Space H] (hf : T.Proj m f) (hg : T.Proj n g)
    (hm : m.IsLevel) (w : TimeGroup G →ₜ* TimeGroup H) :
    m.Transition n w ↔ w.comp f = g := by
  refine ⟨fun h => (hf.trans h).unique hg, ?_⟩
  rintro rfl
  obtain ⟨q,⟨u,hu,rfl⟩,v,hv,ev⟩ := (hf.factor_eventually.and hg.factor_eventually).exists
  have e : v = w.comp u := by
    apply DFunLike.ext
    intro z
    obtain ⟨z,rfl⟩ := (TimePreserving.map _).surjective q.proj_surjective z
    exact DFunLike.congr_fun ev z
  subst v
  exact hu.cancel (hm.transition_surjective hu) hv

lemma exists_transition_iff [T2Space H] (hf : T.Proj m f) (hg : T.Proj n g)
    (hm : m.IsLevel) :
    (∃ w, m.Transition n w) ↔ compactKer f ≤ compactKer g := by
  rw [← hf.timePreserving.factor_iff (hf.surjective hm) hg.timePreserving]
  exact exists_congr fun w =>
    ⟨fun hw => ⟨hw.toTimePreserving, (hf.transition_iff hg hm w).mp hw⟩,
     fun hw => (hf.transition_iff hg hm w).mpr hw.2⟩

end Proj

variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

lemma Straight.transition_eq_map [T2Space H] (hm : T.Straight m)
    (hn : T.Straight n) (hm' : m.IsLevel)
    {w : TimeGroup G →ₜ* TimeGroup H} (hw : m.Transition n w) :
    w = map (compactPart w) := by
  obtain ⟨f,hf⟩ := hm
  obtain ⟨g,hg⟩ := hn
  have e := (hf.trans hw).unique hg
  have e' : (compactPart w).comp f = g := by
    apply_fun compactPart at e
    rwa [(TimePreserving.map f).compactPart_comp, compactPart_map, compactPart_map] at e
  apply DFunLike.ext
  intro z
  obtain ⟨z,rfl⟩ := hf.surjective hm' z
  subst g
  exact DFunLike.congr_fun e z

variable (T)

theorem exists_proj (hm : m.IsLevel) : ∃ f, T.Proj m f := Valid.exists_proj m hm

omit [T.Valid] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
open Classical in
/-- Canonical projection to a level. -/
def proj (m : PrimeMotion B.P G) : T.Z →ₜ* TimeGroup G :=
  if h : ∃ f, T.Proj m f then h.choose else
    map
      { toFun := fun _ => 1
        map_one' := rfl
        map_mul' := fun _ _ => (one_mul _).symm
        continuous_toFun := continuous_const }

theorem proj_proj (hm : m.IsLevel) : T.Proj m (T.proj m) := by
  rw [proj, dite_eq_left (T.exists_proj hm)]
  exact (T.exists_proj hm).choose_spec

omit [T.Valid] [MeasurableSpace G] [BorelSpace G] in
/-- Canonical Lie index associated to a level. -/
def index (m : PrimeMotion B.P G) : LieQuotient T.K :=
  LieQuotient.ofHom (compactPart (T.proj m))

omit [T.Valid] [MeasurableSpace G] [BorelSpace G] in
theorem index_kernel (m : PrimeMotion B.P G) :
    (T.index m).kernel = compactKer (T.proj m) := rfl

@[simp] theorem proj_motion_eq (q : LieQuotient T.K) :
    T.proj (T.motion q) = map q.proj :=
  (T.proj_proj (T.isLevel q)).unique (T.proj_motion q)

@[simp] theorem index_motion (q : LieQuotient T.K) :
    T.index (T.motion q) = q :=
  LieQuotient.ext (by rw [index_kernel, proj_motion_eq, compactKer_map, LieQuotient.ker_proj])

theorem exists_transition_iff
    [MeasurableSpace H] [BorelSpace H] [IsCompactLie H]
    (hm : m.IsLevel) (hn : n.IsLevel) :
    (∃ w, m.Transition n w) ↔ T.index n ≤ T.index m :=
  (T.proj_proj hm).exists_transition_iff (T.proj_proj hn) hm

/-- Cofinality up to skew isomorphism. -/
theorem skew_iso (hm : m.IsLevel) :
    ∃ f g, m.Transition (T.motion (T.index m)) f ∧
      (T.motion (T.index m)).Transition m g ∧
      g.comp f = .id _ ∧ f.comp g = .id _ := by
  have hn := T.isLevel (T.index m)
  obtain ⟨f,hf⟩ := (T.exists_transition_iff hm hn).mpr (by simp)
  obtain ⟨g,hg⟩ := (T.exists_transition_iff hn hm).mpr (by simp)
  exact ⟨f,g,hf,hg,hm.transition_unique (hg.comp hf) (.id _),
    hn.transition_unique (hf.comp hg) (.id _)⟩

/-- Directedness inside a tower. -/
theorem directed
    [MeasurableSpace H] [BorelSpace H] [IsCompactLie H]
    (hm : m.IsLevel) (hn : n.IsLevel) :
    ∃ q f g, (T.motion q).Transition m f ∧ (T.motion q).Transition n g := by
  let q := T.index m ⊔ T.index n
  have hq := T.isLevel q
  obtain ⟨f,hf⟩ := (T.exists_transition_iff hq hm).mpr (by rw [index_motion]; exact le_sup_left)
  obtain ⟨g,hg⟩ := (T.exists_transition_iff hq hn).mpr (by rw [index_motion]; exact le_sup_right)
  exact ⟨q,f,g,hf,hg⟩

/-- If the Lie quotients have finite center (Paper 6 input at application),
then *all* levels are straight. -/
theorem straight_of_finite_centers
    (h : ∀ q : LieQuotient T.K, Finite (Subgroup.center q.G))
    (hm : m.IsLevel) : T.Straight m := by
  let q := T.index m
  obtain ⟨f,g,hf,hg,eg,_⟩ := T.skew_iso hm
  have fs := (T.isLevel q).transition_surjective hf
  have ef := hf.toTimePreserving.eq_map fs
  have eleft := hf.toTimePreserving.compactPart_comp g
  rw [eg] at eleft
  have eg' : g = map (compactPart g) := by
    apply DFunLike.ext
    intro z
    obtain ⟨z,rfl⟩ := fs z
    rw [show g (f z) = z from DFunLike.congr_fun eg z, ef]
    exact Prod.ext rfl (DFunLike.congr_fun eleft z.2)
  rw [eg'] at hg
  exact ⟨(compactPart g).comp q.proj, (T.proj_motion q).trans hg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
