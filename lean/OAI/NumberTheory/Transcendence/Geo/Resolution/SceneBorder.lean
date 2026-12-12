module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Scene
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-!
# Bridge from scenes to strict normal crossings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

lemma map_top_iff {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {φ : R →+* S} [IsLocalHom φ] {I : Ideal R} :
    I.map φ = ⊤ ↔ I = ⊤ := by
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e, Ideal.map_top]⟩
  apply (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  apply top_unique
  rw [← e, Ideal.map_le_iff_le_comap]
  intro x hx
  exact fun u => IsLocalRing.le_maximalIdeal ne hx ((isUnit_map_iff φ x).mp u)

abbrev CleanAt {x : X} (hx : f.SmoothAt x) (I : Ideal (X.Os x)) (c : ℕ) :=
  Clean (P := site hx) I c

lemma clean_of_open [IsOpenImmersion i] {g : Y ⟶ Sp k} (e : i ≫ f = g)
    {I : Ideal (X.Os (i y))} {hx : f.SmoothAt (i y)} {hy : g.SmoothAt y}
    (h : CleanAt hy (I.map (i.mapOs y)) c) :
    CleanAt hx I c := by
  subst g
  intro ne
  have ne' : I.map (i.mapOs y) ≠ ⊤ := fun e => ne (map_top_iff.mp e)
  obtain ⟨t,ht,eq⟩ := h ne'
  have b := i.bijective_mapOs_flat y
  choose z hz using fun j => b.surjective (t j)
  obtain rfl : i.mapOs y ∘ z = t := funext hz
  have hn : f.Coord (i y) z := (Hom.coord_iff_open i y z).mpr ht
  refine ⟨z,hn,?_⟩
  have e' : (gen z).map (i.mapOs y) = I.map (i.mapOs y) := (map_gen ..).trans eq
  exact (Ideal.comap_map_of_bijective _ b).symm.trans
    ((congrArg (Ideal.comap _) e').trans (Ideal.comap_map_of_bijective _ b))

lemma neat_ker [Smooth f] (i : Y ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ f)] (x : X) :
    Neat (P := site (f.smoothAt x)) (i.ker.stalk x) := by
  have h : f.SmoothIdeal i.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨inferInstance,fun _ => f.smoothAt _⟩
  by_cases e : i.ker.stalk x = ⊤
  · rw [e]; exact neat_top
  obtain ⟨_,_,z,hz,eq⟩ := h.coord x ((mem_support_iff_stalk_ne_top _).mpr e)
  rw [eq]
  have h' : (site (f.smoothAt x)).Coord z := hz
  exact h'.clean.neat

lemma clean_closed [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    {hx : f.SmoothAt (i y)} {hy : (i ≫ f).SmoothAt y}
    {I : Ideal (X.Os (i y))} (ne : i.ker.stalk (i y) ≠ ⊤)
    (hc : CleanAt hx (i.ker.stalk (i y)) c)
    (h : CleanAt hx I d)
    (ht : CleanAt hx (i.ker.stalk (i y) ⊔ I) (c+d)) :
    CleanAt hy (I.map (i.mapOs y)) d := by
  by_cases e : I = ⊤
  · rw [e, Ideal.map_top]; exact clean_top
  obtain ⟨z,_,hz⟩ := hc ne
  obtain ⟨w,_,hw⟩ := h e
  have hz' := ht.coord (sup_proper ne e) (z := Sum.elim z w)
    (by rw [gen_elim, hz, hw]; rfl) (by simp)
  have hu : f.Coord (i y) (Sum.elim z w) := hz'
  have hv : (site hy).Coord (i.mapOs y ∘ w) :=
    hu.closed_sum (i.fpAt y) hz.symm
  change gen (R := X.Os (i y)) w = I at hw
  erw [← hw, map_gen]
  exact hv.clean_fin

variable {ι κ : Type} {D : ι → X.IdealSheafData}

lemma clean_snc {x : X} {hx : f.SmoothAt x} [Finite κ]
    (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    CleanAt hx (⨆ i, (D (e i)).stalk x) (Nat.card κ) := by
  rw [← stalk_iSup]
  by_cases eq : (⨆ i, D (e i)).stalk x = ⊤
  · rw [eq]; exact clean_top
  obtain ⟨t,ht,_,eq⟩ := (h.sncAt x).exists_coord_range he
    ((mem_support_iff_stalk_ne_top _).mpr eq)
  rw [eq]
  exact Place.Coord.clean (P := site hx) (z := t) ht

end

lemma gen_eq_iSup_van {R ι : Type} [CommRing R] (z : ι → R) :
    gen z = ⨆ i, van (z i) := by
  apply eq_of_forall_ge_iff
  intro I
  simp_rw [gen_le, iSup_le_iff, van_le]

namespace Scene

variable {X : Scene k} {ι : Type}

lemma cleanAt (X : Scene k) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.wall i).stalk x) T.card :=
  X.clean x T

lemma clean_range (X : Scene k) (x : X.X) [Finite ι]
    {e : ι → ℕ} (he : Function.Injective e) :
    CleanAt (X.π.smoothAt x) (⨆ i, (X.wall (e i)).stalk x) (Nat.card ι) := by
  let := Fintype.ofFinite ι
  have h := X.cleanAt x (Finset.univ.image e)
  rw [Finset.sup_image, Finset.card_image_of_injective _ he] at h
  simpa [Finset.sup_eq_iSup, Nat.card_eq_fintype_card] using h

lemma snc (X : Scene k) [Finite ι] {e : ι → ℕ} (he : Function.Injective e) :
    X.π.SNC (X.wall ∘ e) := by
  refine ⟨inferInstance,inferInstance,fun _ => fg _,fun x => ?_⟩
  let a : Hom.active x (X.wall ∘ e) → ℕ := e ∘ Subtype.val
  have h := X.clean_range x (show Function.Injective a from he.comp Subtype.val_injective)
  have ne : (⨆ i, (X.wall (a i)).stalk x) ≠ ⊤ := by
    apply (le_m_iff (P := X.place x)).mp
    exact iSup_le fun i => le_m ((mem_support_iff_stalk_ne_top _).mp i.property)
  have gen' (i) : ∃ t : X.X.Os x, van t = (X.wall (a i)).stalk x :=
    ((X.border x).clean_wall (a i)).exists_generator
  choose t ht using gen'
  have eq : gen t = (⨆ i, (X.wall (a i)).stalk x) :=
    (gen_eq_iSup_van t).trans (iSup_congr ht)
  exact ⟨t,h.coord ne eq rfl,fun i => (ht i).symm⟩

variable {C : X.X.IdealSheafData}

namespace Center

lemma smooth (h : X.Center ∅ C) : Smooth (C.subschemeι ≫ X.π) :=
  (Hom.smoothIdeal_iff.mp h.smoothIdeal).1

lemma clean (h : X.Center ∅ C) (z : C.subscheme)
    (hz : (C.subschemeι ≫ X.π).SmoothAt z) (T : Finset ℕ) :
    CleanAt hz (T.sup fun i => ((X.wall i).comap C.subschemeι).stalk z) T.card := by
  obtain ⟨c,hc⟩ := h (C.subschemeι z)
  have := C.fg_iff_fp.mp C.fg
  have mem : C.subschemeι z ∈ (C.support : Set X.X) := by
    rw [← C.range_subschemeι]
    exact Set.mem_range_self _
  have hT := X.cleanAt (C.subschemeι z) T
  simp_rw [Finset.sup_eq_iSup, stalk_comap, ← Ideal.map_iSup, ← Finset.sup_eq_iSup]
  apply clean_closed (c := c) (h := hT)
  · rw [C.ker_subschemeι]
    exact (mem_support_iff_stalk_ne_top _).mp mem
  · rw [C.ker_subschemeι]; exact hc.clean
  · rw [C.ker_subschemeι]; exact hc.meets T (by simp)

/-- The induced scene on a transverse center. -/
def scene (h : X.Center ∅ C) : Scene k where
  X := C.subscheme
  π := C.subschemeι ≫ X.π
  smooth := h.smooth
  compact := QuasiCompact.compactSpace_of_compactSpace C.subschemeι
  n := X.n
  wall i := (X.wall i).comap C.subschemeι
  past z i hi := by rw [stalk_comap, X.past _ i hi, Ideal.map_top]
  clean z T := h.clean z _ T

lemma bare_scene (h : X.Center ∅ C) (z : C.subscheme) :
    (h.scene.border z).Bare ↔ (X.border (C.subschemeι z)).Bare := by
  change (∀ i, ((X.wall i).comap C.subschemeι).stalk z = ⊤) ↔ _
  simp only [stalk_comap, map_top_iff]
  rfl

end Center

/-- The condition for adding a new label. -/
def CanAdd (X : Scene k) (K : X.X.IdealSheafData) : Prop :=
  ∀ x, Meets (X.border x) ∅ (K.stalk x) 1

def more (X : Scene k) (K : X.X.IdealSheafData) (i : ℕ) : X.X.IdealSheafData :=
  if i = X.n then K else X.wall i

variable {K : X.X.IdealSheafData}

lemma CanAdd.clean (h : X.CanAdd K) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.more K i).stalk x) T.card := by
  have eq {T : Finset ℕ} (hn : X.n ∉ T) :
      (T.sup fun i => (X.more K i).stalk x) = T.sup fun i => (X.wall i).stalk x :=
    Finset.sup_congr rfl fun i hi => by
      rw [more, ite_eq_right (show i ≠ X.n from fun e => hn (e ▸ hi))]
  by_cases hn : X.n ∈ T
  · rw [← Finset.insert_erase hn, Finset.sup_insert, eq (Finset.notMem_erase _ _),
      Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm _ 1, more, ite_eq_left rfl]
    exact h x _ (by simp)
  · rw [eq hn]; exact X.cleanAt x T

def CanAdd.scene (h : X.CanAdd K) : Scene k where
  X := X.X
  π := X.π
  n := X.n + 1
  wall := X.more K
  past x i hi := by rw [more, ite_eq_right (by omega)]; exact X.past x i (by omega)
  clean x T := h.clean x T

def trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] :
    Scene k where
  X := B
  π := f
  n := 0
  wall _ := ⊤
  past _ _ _ := stalk_top _
  clean x T := by
    change CleanAt (f.smoothAt x)
      (T.sup fun _ => (⊤ : B.IdealSheafData).stalk x) _
    rcases T.eq_empty_or_nonempty with rfl|hne
    · exact clean_bot
    · rw [Finset.sup_const hne, stalk_top]
      exact clean_top

lemma bare_trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] (x : B) :
    ((trivialBorder f).border x).Bare := fun _ => stalk_top _

end Scene

end OAI.NumberTheory.Transcendence.Resolution
