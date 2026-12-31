module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Profile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Album
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Album.Frames
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.GlobalDescent

/-! Enlargement by a regular block; target `Enlargements`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open WeightMonodromy

open Filter Topology

open Joint LAG Album
open scoped EndTopology

variable {p : ℕ} [Fact p.Prime]
variable (p) in
def leftBlock (B : Type) [Group B] [Finite B] : FRep (QpBar p) B :=
  .of (W := B → QpBar p) {
    toFun := fun b => {
      toFun := fun f x => f (b⁻¹*x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
    map_one' := LinearMap.ext (fun f => funext (fun x => by
      change f ((1 : B)⁻¹*x) = f x; simp))
    map_mul' := fun a b => LinearMap.ext (fun f => funext (fun x => by
      change f ((a*b)⁻¹*x) = f (b⁻¹*(a⁻¹*x)); simp [mul_assoc]))
  }

variable {F : Type} [Field F] [NumberField F]
  {I B : Type} [Finite I] [Group B] [Finite B] [TopologicalSpace B]
  (ι : QpBar p ≃+* ℂ)
  (X : I → FRep (QpBar p) (AbsGal F)) (q : AbsGal F →* B)
variable (K : Subgroup (G1 (compared ι X) none))

abbrev actionGL {B : Type} [Group B] (Z : FRep ℂ B) : B →* (Module.End ℂ Z)ˣ :=
  Z.ρ.asGroupHom

variable (B) in
def lastGL :=
  actionGL ((leftBlock p B).map ι)

/-- Complex monodromy in original monodromy × one GL. -/
abbrev appended :=
  append (rep (compared ι X)) ((lastGL B ι).comp q)

omit [TopologicalSpace B] [NumberField F] in
lemma last_eq :
    (lastGL B ι).comp q =
    actionGL ((((leftBlock p B).comp q).map ι)) :=
  MonoidHom.ext fun _ => Units.ext rfl

variable [PeriodRings]

structure Enlarged (S : Finset (FinPlace F)) : Prop where
  onto : Function.Surjective q
  ct : Continuous q
  unram : ∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, q (v.loc.galMap g) = 1
  geom : ((leftBlock p B).comp q).Geometric
  alg : Preserves (appended ι X q)
  stills : Stills (appended ι X q) K
  extends_types : TakesTypes (film (appended ι X q) K)

/-- One finite quotient, preserving the primes to keep, such that appending
its regular representation allows extension of *all* connected types. -/
def Enlargements : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (X i).Geometric) → (∀ i, (X i).Simple) →
    ∀ K, MaximalCompact K → ∀ S : Finset (FinPlace F), (S : Set _) ⊆ commonGood X →
    ∃ (B : Type) (_ : Group B) (_ : Finite B) (_ : TopologicalSpace B) (_ : DiscreteTopology B)
      (q : AbsGal F →* B), Enlarged ι X q K S

/-- Standing arithmetic input in actionable form. -/
def Ports : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {A : Type} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (f : AbsGal F →* A) (_ : Continuous f) (S : Finset (FinPlace F))
    (_ : ∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, f (v.loc.galMap g) = 1),
    ∃ (B : Type) (_ : Finite B) (_ : Group B) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B) (q : AbsGal F →* B) (i : B →* A),
      Continuous q ∧ Function.Surjective q ∧ (∀ x, i (q x) = f x) ∧
      (∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, q (v.loc.galMap g) = 1) ∧
      ∀ {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
        (π : K →* A), Continuous π → LiftAlong π i

omit [PeriodRings] [TopologicalSpace B] in
lemma lastGL_inj : Function.Injective (lastGL B ι) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro b hb
  have ha : b ∈ ((leftBlock p B).map ι.toRingHom).ρ.ker :=
    congrArg Units.val hb
  rw [FRep.ker_map] at ha
  let f : B → QpBar p := fun x => if x = 1 then 1 else 0
  have e : f (b⁻¹*b) = f b :=
    congrFun (DFunLike.congr_fun (show (leftBlock p B).ρ b = 1 from ha) f) b
  by_contra h
  simp [f, h] at e

section

variable {G Y : Type} [Group G] [Group Y] [Coord ℂ G] [RegularGroup ℂ G]
  [TopologicalSpace G] [TopologicalSpace Y] [IsTopologicalGroup G] [IsTopologicalGroup Y]
  [T2Space G] [T2Space Y] [DiscreteTopology B]
  {D : Subgroup (G × Y)} {H : Subgroup G}

omit [PeriodRings] in
lemma transfer (K : Subgroup H) {i : B →* Pieces G} {e : B →* Y}
    (h : Fibered D i e) (hs : Stills D K)
    (hb : ∀ x, prior K x = 1 ↔ x ∈ connectedComponent 1)
    (hl : LiftAlong (prior K) i) :
    TakesTypes (film D K) := by
  obtain ⟨f, cf, eq⟩ := h.extract K
  have : CompactSpace (film D K) :=
    isCompact_iff_compactSpace.mp hs.max.isCompact
  refine takesTypes_of_liftAlong _ _ (shrink_ct D K) cf ?_ ?_ (fun x => (eq x).2) hl
  · have s : ((prior K).ker : Set K) = connectedComponent 1 := Set.ext hb
    rw [s]
    exact hs.unchanged
  · intro x
    change _ ↔ x ∈ connectedComponent 1
    rw [hs.kernel, Set.mem_preimage, Set.mem_singleton_iff, (eq x).1]
    exact (map_eq_one_iff _ h.emb).symm

end

variable [GeoAPI]

private lemma leftGeom [DiscreteTopology B] (hc : Continuous q) :
    ((leftBlock p B).comp q).Geometric := by
  apply FRep.OpenKer.geometric
  exact (isOpen_discrete ((leftBlock p B).ρ.ker : Set B)).preimage hc

theorem enlarge (hp : Ports) (normal : JointNormalization) (spec : Spectra) : Enlargements := by
  intro F _ _ p _ I _ ι X hg hs K hk S good
  have hc := (normal ι X hg hs).2.2.1
  have prof := (spec ι X hg hs hc K hk).profile
  let : TopologicalSpace (Pieces (G (compared ι X))) := ⊥
  have : DiscreteTopology (Pieces (G (compared ι X))) := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  have ck : Continuous (prior K) :=
    continuous_def.mpr fun s _ =>
      ((piece_clopen s).preimage (continuous_subtype_val.comp continuous_subtype_val)).isOpen
  have cr : Continuous (piece.comp (rep (compared ι X))) := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    exact tendsto_const_nhds.congr' (prof.r_open.mono fun _ h => h.symm)
  have clean (v) (hv : v ∈ S) (g) (hu : g ∈ AbsGal.inertia v.Comp) :
      rep (compared ι X) (v.loc.galMap g) = 1 := by
    change (palette hc K).r _ = _
    simpa using prof.clear (ClosureHom.id F).level v (good hv) g hu
  obtain ⟨B, fin, grp, top, disc, q, i, cq, surj, comm, unram, lift⟩ :=
    hp _ cr S (fun v hv g hu => by rw [MonoidHom.comp_apply, clean v hv g hu, map_one])
  have fib : Fibered (appended ι X q) i (lastGL B ι) :=
    fibered (r := rep _) (p := q) (i := i) (e := _)
      (Joint.zDense _) surj (lastGL_inj _) comm
  have still := fib.stills K zClosed_zClosureGroup.isClosed hk prof.component
  refine ⟨B, grp, fin, top, disc, q, surj, cq, unram, leftGeom q cq, fib.preserves, still, ?_⟩
  exact transfer K fib still prof.component (lift _ ck)
