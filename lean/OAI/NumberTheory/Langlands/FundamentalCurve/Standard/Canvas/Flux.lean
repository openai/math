module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Thins.Attain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Fiberwise
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Inflation image including linearizations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shape Sites CategoryTheory
variable {k : Type} [Field k] {C : Canvas k}
    {A : OpenSubgroup C.K}
    {ι : Type} [Fintype ι] [DecidableEq ι]



variable {i j : Shape}

theorem Appears.mono {G : Type} [Group G] [TopologicalSpace G]
    {ρ : A →* G} (h : C.Appears ρ j) (d : ok i j) :
    C.Appears ρ i := by
  obtain ⟨f,h⟩ := h
  exact ⟨f.comp (C.overMap d le_rfl),
    fun x => (congrArg f (C.overMap_on d le_rfl x)).trans (h x)⟩

open scoped Matrix.Norms.Operator in
theorem frameLie : IsLie (FrameGL ι) := by
  have : LocallyCompactSpace (FrameGL ι) := Units.isOpenEmbedding_val.locallyCompactSpace
  have : IsMatrixLie (FrameGL ι) :=
    IsMatrixLie.of_embedding (Units.coeHom _) Units.isOpenEmbedding_val.isEmbedding
  infer_instance

theorem Thins.attain_rep (h : C.Thins) {H : OpenSubgroup C.K}
    (ρ : FrameRep H ι) (T : Cof) :
    ∃ S : Cof, S.val ⊆ T.val ∧ C.Has H (right S) ∧ C.Appears ρ.toMonoidHom (right S) := by
  have := frameLie (ι := ι)
  obtain ⟨R,a,e⟩ := h.attain ρ.toMonoidHom ρ.continuous
  have d : ok (right (R.inter T)) (right R) := Set.inter_subset_left
  exact ⟨_, Set.inter_subset_right, C.has_mono H d a, e.mono d⟩

/-- In the span on the base (no field extension), coefficients are representations
of Band. On a plain node the continuity condition is that the K-action is continuous;
on a right node this is automatic. Inflation preserves and reflects it. -/
theorem continuous_send (d : ok i j) (ρ : FrameRep (C.Band j) ι) :
    Continuous (fun k => ρ (C.send d (C.pi i k))) ↔
      Continuous (fun k => ρ (C.pi j k)) := by simp

/-- Image of inflation to any node from the right: K-action continuous and
kills the retained inertia group. -/
theorem descends_send {S : Cof} (d : ok i (right S)) (ρ : FrameRep (C.Band i) ι) :
    (∃ σ : FrameRep (C.Band (right S)) ι, ρ = σ.comp (C.send d)) ↔
      Continuous (fun k => ρ (C.pi i k)) ∧
      ∀ k ∈ C.D.circles.inertia S.val, ρ (C.pi i k) = 1 := by
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨(continuous_send d σ).mpr (σ.continuous.comp (C.proj S).continuous), ?_⟩
    intro k hk
    have e : C.pi (right S) k = 1 := (C.D.circles.proj_eq_one ..).mpr hk
    exact (congrArg σ ((C.send_pi d k).trans e)).trans (map_one _)
  rintro ⟨c,h⟩
  obtain ⟨σ,e⟩ := C.descend (i := right S)
    ⟨ρ.toMonoidHom.comp (C.pi i), c⟩ (fun k hk => h k ((C.D.circles.proj_eq_one ..).mp hk))
  refine ⟨σ, DFunLike.ext _ _ fun k => ?_⟩
  obtain ⟨k,rfl⟩ := C.onto i k
  exact ((congrArg σ (C.send_pi d k)).trans (e k)).symm

/-- Same with time linearizations on field covers (second factor abstract time):
membership in image is exactly the known criterion on the underlying representation.
Specialize `Appears`: this includes equivalence on the left, exact
inertia criterion for continuous coefficients on the right.
Continuity in the time argument is undisturbed throughout. -/
theorem descends_over_timed {T : Type} [Group T] [TopologicalSpace T]
    (d : ok i j) (ρ : FrameRep (C.over A i × T) ι) :
    (∃ σ : FrameRep (C.over A j × T) ι,
      ρ = σ.comp ((C.overMap d le_rfl).prodMap (.id T))) ↔
      C.Appears ((ρ.comp (.inl _ _)).toMonoidHom.comp (C.on A i)) j := by
  rw [C.appears_map _ d, FrameRep.descends_prod (C.overMap_surjective A d)]
  exact exists_congr fun _ => eq_comm

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

