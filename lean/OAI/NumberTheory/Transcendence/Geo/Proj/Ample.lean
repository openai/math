module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import Mathlib.AlgebraicGeometry.QuasiAffine
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

/-- A line bundle is ample if the scheme is quasi-compact and can be covered
by affine opens cut out by sections of positive powers. -/
structure IsAmple (L : X.Line) : Prop where
  compactSpace : CompactSpace X
  exists_affine (x : X) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw,
      (L ^ n).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)

/-- Very ample (strong sense, immersion into finite trivial projective space). -/
def IsVeryAmple (L : X.Line) (f : X ⟶ S) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι),
    IsImmersion (prod.lift f g) ∧ (g.lineMap (PSpace.O1 ι)).Isomorphic L

def GloballyGenerated (L : X.Line) : Prop :=
  ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x)

variable {L M : X.Line} {ι : Type}

theorem Reg.isAffineHom {s : X.Raw} (h : L.Reg s) :
    IsAffineHom (X.unitOpen s).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨W, hw, hu⟩ := hu.exists_regOn
  obtain ⟨V, ha, hv, hw⟩ := exists_isAffineOpen_mem_and_subset (X := X) hw
  refine ⟨V, hv, ha, ?_⟩
  have hr := (hu.mono hw).frame_iff'.mp (h.regOn _)
  have he := hr.unitOpen_eq
  rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at he
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm, he]
  exact ha.basicOpen _

theorem Reg.isAffineOpen_inf {s : X.Raw} (h : L.Reg s) {U : X.Opens}
    (ha : IsAffineOpen U) : IsAffineOpen (U ⊓ X.unitOpen s) := by
  have := h.isAffineHom
  have := ha.preimage (X.unitOpen s).ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at this

theorem Reg.isCompact [CompactSpace X] {s : X.Raw} (h : L.Reg s) :
    IsCompact (X.unitOpen s : Set X) := by
  have := h.isAffineHom
  exact isCompact_iff_compactSpace.mpr (QuasiCompact.compactSpace_of_compactSpace (X.unitOpen s).ι)

theorem IsAmple.of_isomorphic (h : L.IsAmple) (e : L.Isomorphic M) : M.IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hx, ha⟩ := h.exists_affine x
    obtain ⟨u, hu⟩ := isomorphic_iff.mp (e.pow n)
    refine ⟨n, hn, ?_⟩
    rw [← hu]
    exact ⟨u.val * s, reg_principalLine_mul.mpr hs,
      (Pi.isUnit_iff.mp u.isUnit x).mul hx, by simpa⟩

theorem GloballyGenerated.of_isomorphic (h : L.GloballyGenerated)
    (e : L.Isomorphic M) : M.GloballyGenerated := by
  obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
  intro x
  obtain ⟨s, hs, hx⟩ := h x
  exact ⟨_, reg_principalLine_mul.mpr hs, (Pi.isUnit_iff.mp u.isUnit x).mul hx⟩

theorem IsVeryAmple.of_isomorphic {f : X ⟶ S} (h : L.IsVeryAmple f)
    (e : L.Isomorphic M) : M.IsVeryAmple f :=
  let ⟨_, _, _, i, j⟩ := h
  ⟨_, ‹_›, _, i, j.trans e⟩

theorem Isomorphic.isAmple_iff (e : L.Isomorphic M) : L.IsAmple ↔ M.IsAmple :=
  ⟨fun h => h.of_isomorphic e, fun h => h.of_isomorphic e.symm⟩

theorem Isomorphic.globallyGenerated_iff (e : L.Isomorphic M) :
    L.GloballyGenerated ↔ M.GloballyGenerated :=
  ⟨fun h => h.of_isomorphic e, fun h => h.of_isomorphic e.symm⟩

theorem Isomorphic.isVeryAmple_iff {f : X ⟶ S} (e : L.Isomorphic M) :
    L.IsVeryAmple f ↔ M.IsVeryAmple f :=
  ⟨fun h => h.of_isomorphic e, fun h => h.of_isomorphic e.symm⟩

theorem Generates.globallyGenerated {σ : Type*} {s : σ → X.Raw} (h : L.Generates s) :
    L.GloballyGenerated :=
  fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨_, h.reg i, hi⟩

theorem globallyGenerated_one : (1 : X.Line).GloballyGenerated :=
  fun _ => ⟨1, reg_one _, isUnit_one⟩

theorem GloballyGenerated.pull (h : L.GloballyGenerated) (f : Y ⟶ X) :
    (f.lineMap L).GloballyGenerated :=
  fun y =>
    let ⟨_, hs, hu⟩ := h (f y)
    ⟨_, hs.pull f, hu.map (f.mapOs y)⟩

theorem GloballyGenerated.mul (h : L.GloballyGenerated) (h' : M.GloballyGenerated) :
    (L * M).GloballyGenerated :=
  fun x =>
    let ⟨_, hs, hu⟩ := h x
    let ⟨_, hs', hu'⟩ := h' x
    ⟨_, hs.mul hs', hu.mul hu'⟩

theorem GloballyGenerated.pow (h : L.GloballyGenerated) (n : ℕ) :
    (L ^ n).GloballyGenerated :=
  fun x =>
    let ⟨_, hs, hu⟩ := h x
    ⟨_, hs.pow n, hu.pow n⟩

theorem IsAmple.pull_affine (h : L.IsAmple) (f : Y ⟶ X) [IsAffineHom f] :
    (f.lineMap L).IsAmple where
  compactSpace :=
    have := h.compactSpace
    QuasiCompact.compactSpace_of_compactSpace f
  exists_affine y := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine (f y)
    refine ⟨n, hn, f.rawMap s, ?_, hu.map (f.mapOs y), ?_⟩
    · rw [← map_pow]
      exact hs.pull f
    · rw [← hs.preimage_unitOpen]
      exact ha.preimage f

theorem IsAmple.mul_globallyGenerated (h : L.IsAmple) (h' : M.GloballyGenerated) :
    (L * M).IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
    obtain ⟨t, ht, hv⟩ := h'.pow n x
    refine ⟨n, hn, s * t, ?_, hu.mul hv, ?_⟩
    · rw [mul_pow]
      exact hs.mul ht
    · rw [Scheme.unitOpen_mul]
      exact ht.isAffineOpen_inf ha

theorem IsAmple.pow (h : L.IsAmple) {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
    refine ⟨n, hn, s ^ m, ?_, hu.pow _, ?_⟩
    · rw [pow_right_comm]
      exact hs.pow m
    · rwa [X.unitOpen_pow s hm.ne']

theorem isAmple_pow_iff {m : ℕ} (hm : 0 < m) :
    (L ^ m).IsAmple ↔ L.IsAmple := by
  refine ⟨fun h => ⟨h.compactSpace, fun x => ?_⟩, fun h => h.pow hm⟩
  obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
  exact ⟨m*n, Nat.mul_pos hm hn, s, by rwa [pow_mul], hu, ha⟩

theorem IsAmple.mul (h : L.IsAmple) (h' : M.IsAmple) :
    (L * M).IsAmple where
  compactSpace := h.compactSpace
  exists_affine x := by
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine x
    obtain ⟨m, hm, t, ht, hv, -⟩ := h'.exists_affine x
    refine ⟨n*m, Nat.mul_pos hn hm, s^m * t^n, ?_, (hu.pow _).mul (hv.pow _), ?_⟩
    · rw [mul_pow, pow_mul L, pow_mul' M]
      exact (hs.pow m).mul (ht.pow n)
    · rw [Scheme.unitOpen_mul, X.unitOpen_pow s hm.ne']
      exact (ht.pow n).isAffineOpen_inf ha

private theorem finite_cover [CompactSpace X] (U : X → X.Opens)
    (h : ∀ x, x ∈ U x) : ∃ t : Finset X, ∀ x : X, ∃ i : t, x ∈ U i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, h x⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hx⟩

theorem exists_generates_of_forall [CompactSpace X] (P : X.Raw → Prop)
    (h : ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) ∧ P s) :
    ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      L.Generates s ∧ ∀ i, P (s i) := by
  choose s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  refine ⟨t, inferInstance, fun i => s i, ⟨fun i => hs i, fun x => ?_⟩, fun i => hp i⟩
  obtain ⟨i, hi⟩ := ht x
  exact ⟨i, Scheme.isUnit_of_mem_unitOpen hi⟩

theorem GloballyGenerated.exists_generates [CompactSpace X] (h : L.GloballyGenerated) :
    ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw), L.Generates s := by
  simpa using exists_generates_of_forall (L := L) (fun _ => True) (by simpa [GloballyGenerated] using h)

theorem exists_generates_pow_of_forall [CompactSpace X] (P : X.Opens → Prop)
    (h : ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw,
      (L ^ n).Reg s ∧ IsUnit (s x) ∧ P (X.unitOpen s)) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, P (X.unitOpen (s i)) := by
  choose d hd s hs hu hp using h
  obtain ⟨t, ht⟩ := finite_cover (fun x => X.unitOpen (s x))
    (fun x => (hs x).mem_unitOpen.mpr (hu x))
  let n := ∏ i ∈ t, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  refine ⟨n, hn, exists_generates_of_forall (fun s => P (X.unitOpen s)) fun x => ?_⟩
  obtain ⟨i, hi⟩ := ht x
  obtain ⟨k, hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem d i.property
  have : k ≠ 0 := fun e => hn.ne' (by rw [hk, e, mul_zero])
  exact ⟨s i ^ k, by rw [hk, pow_mul]; exact (hs i).pow k,
    (Scheme.isUnit_of_mem_unitOpen hi).pow k,
    by rw [X.unitOpen_pow _ this]; exact hp i⟩

theorem IsAmple.exists_generates (h : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw),
      (L ^ n).Generates s ∧ ∀ i, IsAffineOpen (X.unitOpen (s i)) :=
  have := h.compactSpace
  exists_generates_pow_of_forall IsAffineOpen h.exists_affine

theorem IsAmple.exists_globallyGenerated (h : L.IsAmple) :
    ∃ n : ℕ, 0 < n ∧ (L ^ n).GloballyGenerated :=
  let ⟨_, hn, _, _, _, g, _⟩ := h.exists_generates
  ⟨_, hn, g.globallyGenerated⟩

theorem IsVeryAmple.globallyGenerated {f : X ⟶ S} (h : L.IsVeryAmple f) :
    L.GloballyGenerated :=
  let ⟨_, _, g, _, e⟩ := h
  (PSpace.generates_pull_X g).globallyGenerated.of_isomorphic e

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

variable (ι : Type) [Finite ι]

instance compactSpace_absolute : CompactSpace (PSpace ι) :=
  QuasiCompact.compactSpace_of_compactSpace (terminal.from _)

instance isSeparated_absolute : (PSpace ι).IsSeparated := ⟨inferInstance⟩

theorem isAmple_O1 : (O1 ι).IsAmple where
  compactSpace := inferInstance
  exists_affine x := by
    obtain ⟨i, hi⟩ := (generates_X ι).exists_isUnit x
    exact ⟨1, Nat.one_pos, X i, by rw [pow_one]; exact reg_X i, hi,
      by rw [unitOpen_X]; exact isAffineOpen_chart i⟩

theorem isVeryAmple_relO1 (S : Scheme.{0}) :
    (relO1 S ι).IsVeryAmple prod.fst :=
  ⟨ι, inferInstance, prod.snd, by rw [prod.lift_fst_snd]; infer_instance, .refl _⟩

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line} {ι : Type}

theorem Generates.isAffineHom_iff {s : ι → X.Raw} (h : L.Generates s) :
    IsAffineHom h.hom ↔ ∀ i, IsAffineOpen (X.unitOpen (s i)) := by
  simp_rw [← h.preimage_chart]
  constructor
  · exact fun _ i => (PSpace.isAffineOpen_chart i).preimage _
  · exact fun ha => isAffineHom_of_forall_exists_isAffineOpen _ fun x =>
      let ⟨i, hi⟩ := PSpace.exists_mem_chart x
      ⟨_, hi, PSpace.isAffineOpen_chart i, ha i⟩

theorem isAmple_iff_affine :
    L.IsAmple ↔ ∃ n : ℕ, 0 < n ∧ ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsAffineHom g ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic (L ^ n) := by
  constructor
  · intro h
    obtain ⟨n, hn, σ, _, _, h, ha⟩ := h.exists_generates
    exact ⟨n, hn, σ, ‹_›, h.hom, h.isAffineHom_iff.mpr ha, h.hom_lineMap⟩
  · rintro ⟨_, hn, σ, _, g, _, e⟩
    exact (isAmple_pow_iff hn).mp (((PSpace.isAmple_O1 σ).pull_affine g).of_isomorphic e)

theorem IsAmple.isSeparated (h : L.IsAmple) : X.IsSeparated := by
  obtain ⟨_, _, _, _, g, _, _⟩ := isAmple_iff_affine.mp h
  constructor
  rw [← terminal.comp_from g]
  infer_instance

theorem isAmple_one_iff :
    (1 : X.Line).IsAmple ↔ X.IsQuasiAffine := by
  constructor
  · intro h
    have := h.compactSpace
    apply Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen
    intro x
    obtain ⟨_, -, s, hs, hx, ha⟩ := h.exists_affine x
    rw [one_pow] at hs
    have e := ((hs.regOn (⊤ : X.Opens)).scheme).unitOpen_eq
    rw [top_inf_eq] at e
    rw [← hs.mem_unitOpen] at hx
    rw [e] at ha hx
    exact ⟨_, ha, hx⟩

  · intro h
    refine ⟨inferInstance, fun x => ?_⟩
    obtain ⟨_, ⟨_, ⟨r, ha, rfl⟩, rfl⟩, hx, -⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open
        (Set.mem_univ x) isOpen_univ
    exact ⟨1, Nat.one_pos, X.rawOf _ r, by rw [pow_one]; exact fun _ =>
        (X.regOn_rawOf _ r _ trivial).line,
      Scheme.isUnit_of_mem_unitOpen (by rwa [Scheme.unitOpen_rawOf]),
      by rwa [Scheme.unitOpen_rawOf]⟩

theorem isAmple_one [X.IsQuasiAffine] : (1 : X.Line).IsAmple :=
  isAmple_one_iff.mpr inferInstance

theorem isVeryAmple_iff {f : X ⟶ S} :
    L.IsVeryAmple f ↔ ∃ (σ : Type) (_ : Finite σ) (s : σ → X.Raw) (h : L.Generates s),
      IsImmersion (prod.lift f h.hom) := by
  constructor
  · rintro ⟨σ, hσ, g, hg, e⟩
    obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
    exact ⟨σ, hσ, _, (PSpace.generates_pull_X g).scale u,
      by rwa [(PSpace.generates_pull_X g).scale_hom u, PSpace.generates_pull_X_hom g]⟩
  · rintro ⟨_, hσ, _, h, hg⟩
    exact ⟨_, hσ, _, hg, h.hom_lineMap⟩

variable {f : X ⟶ S}

theorem IsVeryAmple.isQuasiProjective [QuasiCompact f] (h : L.IsVeryAmple f) :
    IsQuasiProjective f :=
  let ⟨_, hσ, _, hi, _⟩ := h
  ⟨⟨_, hσ, _, hi⟩, inferInstance⟩

theorem IsVeryAmple.exists_closed [IsProper f] (h : L.IsVeryAmple f) :
    ∃ (σ : Type) (_ : Finite σ) (g : X ⟶ PSpace σ),
      IsClosedImmersion (prod.lift f g) ∧ (g.lineMap (PSpace.O1 σ)).Isomorphic L := by
  obtain ⟨_, hσ, g, _, e⟩ := h
  have : IsProper (prod.lift f g) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  exact ⟨_, hσ, g, ⟨⟨(prod.lift f g).isEmbedding,
    (prod.lift f g).isClosedMap.isClosed_range⟩⟩, e⟩

theorem IsVeryAmple.pull_immersion (h : L.IsVeryAmple f) (p : Y ⟶ X) [IsImmersion p] :
    (p.lineMap L).IsVeryAmple (p ≫ f) := by
  obtain ⟨_, hσ, g, _, e⟩ := h
  exact ⟨_, hσ, p ≫ g, by rw [← prod.comp_lift]; infer_instance,
    by rw [Scheme.Hom.comp_lineMap]; exact e.pull p⟩

theorem IsVeryAmple.of_comp {a : X ⟶ Y} (b : Y ⟶ S) (h : L.IsVeryAmple (a ≫ b)) :
    L.IsVeryAmple a := by
  obtain ⟨σ, hσ, g, hg, e⟩ := h
  have : IsImmersion (prod.lift a g ≫ prod.map b (𝟙 _)) := by simpa
  exact ⟨σ, hσ, g, IsImmersion.of_comp _ (prod.map b (𝟙 _)), e⟩

theorem IsVeryAmple.baseChange (h : L.IsVeryAmple f) {f' : Y ⟶ Z} {p : Y ⟶ X} {q : Z ⟶ S}
    (sq : IsPullback p f' f q) : (p.lineMap L).IsVeryAmple f' := by
  obtain ⟨_, hσ, g, hg, e⟩ := h
  exact ⟨_, hσ, p ≫ g, MorphismProperty.of_isPullback
    (isPullback_prodLift_of_isPullback sq g) hg,
    by rw [Scheme.Hom.comp_lineMap]; exact e.pull p⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

theorem IsQuasiProjective.exists_isVeryAmple (f : X ⟶ S) [h : IsQuasiProjective f] :
    ∃ L : X.Line, L.IsVeryAmple f :=
  let ⟨_, hσ, _, hi⟩ := h.embedding
  ⟨_, _, hσ, _, hi, .refl _⟩

theorem IsProjective.exists_isVeryAmple (f : X ⟶ S) [IsProjective f] :
    ∃ L : X.Line, L.IsVeryAmple f :=
  have := IsProjective.isQuasiProjective f
  IsQuasiProjective.exists_isVeryAmple f

end AlgebraicGeometry
