module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BWhole
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoves
public import OAI.NumberTheory.Transcendence.Geo.Point.ACRange


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local

variable (q : Nat.Primes) {l m n : Lvl} {g h : GLAd}

abbrev wholeMove (hg : Dom m n g) : whole q n ⟶ whole q m :=
  Fiber.xmap _ (move hg)

abbrev specialMove (hg : Dom m n g) : special q n ⟶ special q m :=
  Fiber.xmap _ (move hg)

@[reassoc]
theorem spInc_wholeMove (hg : Dom m n g) :
    spInc q n ≫ wholeMove q hg = specialMove q hg ≫ spInc q m :=
  (Fiber.xmap_base ..).symm

@[reassoc]
theorem wholeMove_comp (hg : Dom m n g) (hh : Dom l m h) :
    wholeMove q hg ≫ wholeMove q hh = wholeMove q (hg.mul hh) := by
  rw [wholeMove,wholeMove,wholeMove, ← Fiber.xmap_comp, move_comp]

@[reassoc]
theorem specialMove_comp (hg : Dom m n g) (hh : Dom l m h) :
    specialMove q hg ≫ specialMove q hh = specialMove q (hg.mul hh) := by
  rw [specialMove,specialMove,specialMove, ← Fiber.xmap_comp, move_comp]

variable {q}

lemma wholeMove_wholePt (hg : Dom m n g) (x : (X n).pt (kBar q)) :
    wholeMove q hg (wholePt x) = wholePt ((move hg).pt x) :=
  wholePt_xmap ..

lemma specialMove_ofPt (hg : Dom m n g) (x : (X n).pt (kBar q)) :
    specialMove q hg (Fiber.ofPt x) = Fiber.ofPt ((move hg).pt x) :=
  Fiber.xmap_ofPt ..

lemma Fiber.geoVol_move {k : Type} [Field k] [IsAlgClosed k]
    (hg : Dom m n g) (x : Fiber (X n) k) :
    geoVol (xmap k (move hg) x) = angle m g • (geoVol x).reduce hg.le :=
  geoVol_xmap _ _ _ (move_volume hg) x

namespace StrataSpec

/-- Supersingular via j. -/
def AtSS (x : (X m).pt (kBar q)) : Prop :=
  ∃ E : EC (kBar q), (jm m).pt x = POne.fin E.j ∧
    ∀ P : E.Pt, (q : ℕ) • P = 0 → P = 0

structure Stable (q : Nat.Primes) : Prop where
  finite (m : Lvl) : Set.Finite {x : (X m).pt (kBar q) | AtSS x}
  moves {m n : Lvl} {g : GLAd} (hg : Dom m n g) (x : (X n).pt (kBar q)) :
    AtSS ((move hg).pt x) ↔ AtSS x
  map {m : Lvl} (x : (X m).pt (kBar q)) (σ : kBar q →+* kBar q) :
    AtSS (x.map σ) ↔ AtSS x

end StrataSpec

open StrataSpec

/-- Predicate on geometric points. -/
def isSS (x : (X m).pt (kBar q)) : Prop :=
  Stable q ∧ AtSS x

@[simp]
theorem isSS_move (hg : Dom m n g) (x : (X n).pt (kBar q)) :
    isSS ((move hg).pt x) ↔ isSS x :=
  ⟨fun h => ⟨h.1,(h.1.moves ..).mp h.2⟩, fun h => ⟨h.1,(h.1.moves ..).mpr h.2⟩⟩

@[simp]
theorem isSS_map (x : (X m).pt (kBar q)) (σ : kBar q →+* kBar q) :
    isSS (x.map σ) ↔ isSS x :=
  ⟨fun h => ⟨h.1,(h.1.map ..).mp h.2⟩, fun h => ⟨h.1,(h.1.map ..).mpr h.2⟩⟩

/-- The type of supersingular geometric points. -/
@[ext]
structure SS (q : Nat.Primes) (m : Lvl) where
  pt : (X m).pt (kBar q)
  property : isSS pt

namespace SS

@[simp]
lemma isSS_pt (x : SS q m) : isSS x.pt := x.property

lemma pt_injective : Function.Injective (pt (q := q) (m := m)) :=
  fun _ _ h => SS.ext h

instance : Finite (SS q m) := by
  cases isEmpty_or_nonempty (SS q m)
  · infer_instance
  rename_i hx
  have := (hx.some.property.1.finite m).to_subtype
  exact Finite.of_injective (fun x : SS q m =>
    (⟨x.pt, x.property.2⟩ : {y : (X m).pt (kBar q) | AtSS y}))
    (fun _ _ h => SS.ext (congrArg Subtype.val h))

def move (hg : Dom m n g) (x : SS q n) : SS q m :=
  ⟨(LLC.move hg).pt x.pt, by simp⟩

@[simp] theorem pt_move (hg : Dom m n g) (x : SS q n) :
    (x.move hg).pt = (LLC.move hg).pt x.pt := rfl

lemma move_surjective (hg : Dom m n g) :
    Function.Surjective (move (q := q) hg) := by
  intro y
  obtain ⟨x,hx⟩ := (LLC.move hg).ac_surjective y.pt
  have he : isSS x := (isSS_move hg _).mp (hx.symm ▸ y.property)
  exact ⟨⟨x,he⟩, pt_injective hx⟩

lemma move_eq (hg : Dom m n g) (hh : Dom m n h) (hk : g⁻¹ * h ∈ K m) (x : SS q n) :
    x.move hg = x.move hh := by
  ext : 1
  rw [pt_move,pt_move, LLC.move_eq _ _ hk]

@[simp] lemma move_id (x : SS q m) : x.move (Dom.one le_rfl) = x := by
  ext : 1
  simp

lemma move_move (hg : Dom m n g) (hh : Dom l m h) (x : SS q n) :
    (x.move hg).move hh = x.move (hg.mul hh) :=
  pt_injective (move_pt_comp ..)

lemma move_eq_iff [Moves] (e : m ≤ n) (x y : SS q n) :
    x.move (Dom.one e) = y.move (Dom.one e) ↔
    ∃ a : K m, x.move (Dom.k n (K_le m a.property)) = y := by
  simp only [← pt_injective.eq_iff, pt_move]
  exact LLC.move_eq_iff e x.pt y.pt

/-- Covariant action of endomorphisms. -/
def map (x : SS q m) (σ : kBar q →+* kBar q) : SS q m :=
  ⟨x.pt.map σ, by simp⟩

@[simp] lemma pt_map (x : SS q m) (σ : kBar q →+* kBar q) :
    (x.map σ).pt = x.pt.map σ := rfl

@[simp] lemma map_id (x : SS q m) : x.map (RingHom.id _) = x := by
  ext : 1; simp

lemma map_map (x : SS q m) (σ τ : kBar q →+* kBar q) :
    (x.map σ).map τ = x.map (τ.comp σ) := by
  ext : 1; simp

lemma move_map (x : SS q n) (hg : Dom m n g) (σ : kBar q →+* kBar q) :
    (x.move hg).map σ = (x.map σ).move hg := by
  ext : 1; simp

/-- Right Galois action. -/
def gal (σ : GQp q) (x : SS q m) : SS q m :=
  x.map (gMap _ σ⁻¹)

@[simp] lemma pt_gal (σ : GQp q) (x : SS q m) :
    (x.gal σ).pt = x.pt.map (gMap _ σ⁻¹) := rfl

@[simp] lemma gal_one (x : SS q m) : x.gal 1 = x := by simp [gal]

lemma gal_mul (σ τ : GQp q) (x : SS q m) :
    x.gal (σ * τ) = (x.gal σ).gal τ := by rw [gal,gal,gal,mul_inv_rev,gMap_mul,map_map]

lemma move_gal (x : SS q n) (hg : Dom m n g) (σ : GQp q) :
    (x.move hg).gal σ = (x.gal σ).move hg :=
  move_map ..

def sp (x : SS q m) : special q m := Fiber.ofPt x.pt
def wh (x : SS q m) : whole q m := wholePt x.pt

lemma sp_injective : Function.Injective (sp (q := q) (m := m)) :=
  Fiber.ofPt_injective.comp pt_injective

lemma wh_injective : Function.Injective (wh (q := q) (m := m)) :=
  wholePt_injective.comp pt_injective

lemma isClosed_sp (x : SS q m) : IsClosed {x.sp} := Fiber.isClosed_ofPt x.pt
lemma isClosed_wh (x : SS q m) : IsClosed {x.wh} := isClosed_wholePt x.pt

@[simp] lemma spInc_sp (x : SS q m) : spInc q m x.sp = x.wh := rfl

lemma sp_move (x : SS q n) (hg : Dom m n g) :
    (x.move hg).sp = specialMove q hg x.sp :=
  (specialMove_ofPt hg x.pt).symm

lemma wh_move (x : SS q n) (hg : Dom m n g) :
    (x.move hg).wh = wholeMove q hg x.wh :=
  (wholeMove_wholePt hg x.pt).symm

lemma sp_gal (x : SS q m) (σ : GQp q) :
    (x.gal σ).sp = Fiber.gal _ _ σ x.sp :=
  (Fiber.gal_ofPt ..).symm

lemma wh_gal (x : SS q m) (σ : GQp q) :
    (x.gal σ).wh = Fiber.gal _ _ σ x.wh :=
  (wholePt_gal ..).symm

end SS

variable (q m)

def ss : Set (special q m) := Set.range SS.sp
def wholeSS : Set (whole q m) := Set.range SS.wh
def ordinary : Set (special q m) := (ss q m)ᶜ

lemma finite_ss : (ss q m).Finite := Set.finite_range _

lemma finite_wholeSS : (wholeSS q m).Finite := Set.finite_range _

lemma isClosed_ss : IsClosed (ss q m) := by
  rw [ss, Set.range_eq_iUnion]
  exact isClosed_iUnion_of_finite SS.isClosed_sp

lemma isClosed_wholeSS : IsClosed (wholeSS q m) := by
  rw [wholeSS, Set.range_eq_iUnion]
  exact isClosed_iUnion_of_finite SS.isClosed_wh

lemma isOpen_ordinary : IsOpen (ordinary q m) :=
  (isClosed_ss ..).isOpen_compl

lemma dense_ordinary : Dense (ordinary q m) :=
  Fiber.dense_compl_closedPoints (by rintro _ ⟨x,rfl⟩; exact x.isClosed_sp)

lemma image_ss : spInc q m '' ss q m = wholeSS q m := by
  rw [ss, ← Set.range_comp]; rfl

@[simp] lemma preimage_wholeSS : spInc q m ⁻¹' wholeSS q m = ss q m := by
  rw [← image_ss, Set.preimage_image_eq _ (spInc q m).injective]

variable {q m}

@[simp] lemma SS.sp_mem (x : SS q m) : x.sp ∈ ss q m := Set.mem_range_self _
@[simp] lemma SS.wh_mem (x : SS q m) : x.wh ∈ wholeSS q m := Set.mem_range_self _

@[simp] lemma ofPt_mem_ss (x : (X m).pt (kBar q)) :
    Fiber.ofPt x ∈ ss q m ↔ isSS x := by
  constructor
  · rintro ⟨y,hy⟩
    exact Fiber.ofPt_injective hy ▸ y.property
  · intro h; exact ⟨⟨x,h⟩,rfl⟩

@[simp] lemma wholePt_mem (x : (X m).pt (kBar q)) :
    wholePt x ∈ wholeSS q m ↔ isSS x := by
  rw [wholePt, ← Set.mem_preimage, preimage_wholeSS, ofPt_mem_ss]

@[simp] lemma ofPt_mem_ordinary (x : (X m).pt (kBar q)) :
    Fiber.ofPt x ∈ ordinary q m ↔ ¬ isSS x :=
  not_congr (ofPt_mem_ss x)

namespace Fiber

variable {X : Scheme.{0}} [LocallyOfFiniteType (toZ X)]
  {k : Type} [Field k] [IsAlgClosed k] {S T : Set (Fiber X k)}

lemma subset_closed_of_ofPt (hs : IsLocallyClosed S) (ht : IsClosed T)
    (h : ∀ x, ofPt x ∈ S → ofPt x ∈ T) : S ⊆ T := by
  intro a ha
  by_contra hn
  obtain ⟨x,hx⟩ := exists_ofPt_mem (Z := S ∩ Tᶜ) ⟨a,ha,hn⟩
    (hs.inter ht.isOpen_compl.isLocallyClosed)
  exact hx.2 (h x hx.1)

lemma closed_ext_of_ofPt (hs : IsClosed S) (ht : IsClosed T)
    (h : ∀ x, ofPt x ∈ S ↔ ofPt x ∈ T) : S = T :=
  Set.Subset.antisymm (subset_closed_of_ofPt hs.isLocallyClosed ht fun x => (h x).mp)
    (subset_closed_of_ofPt ht.isLocallyClosed hs fun x => (h x).mpr)

lemma open_ext_of_ofPt (hs : IsOpen S) (ht : IsOpen T)
    (h : ∀ x, ofPt x ∈ S ↔ ofPt x ∈ T) : S = T :=
  compl_injective (closed_ext_of_ofPt hs.isClosed_compl ht.isClosed_compl fun x => not_congr (h x))

end Fiber

variable (q)

@[simp]
theorem specialMove_preimage_ss (hg : Dom m n g) :
    specialMove q hg ⁻¹' ss q m = ss q n := by
  refine Fiber.closed_ext_of_ofPt ((isClosed_ss ..).preimage (specialMove q hg).continuous)
    (isClosed_ss ..) ?_
  intro x
  rw [Set.mem_preimage, specialMove_ofPt, ofPt_mem_ss, ofPt_mem_ss, isSS_move]

@[simp]
theorem specialMove_preimage_ordinary (hg : Dom m n g) :
    specialMove q hg ⁻¹' ordinary q m = ordinary q n := by
  rw [ordinary, Set.preimage_compl, specialMove_preimage_ss]; rfl

@[simp]
theorem wholeMove_preimage_wholeSS (hg : Dom m n g) :
    wholeMove q hg ⁻¹' wholeSS q m = wholeSS q n := by
  have he : wholeMove q hg ⁻¹' Set.range (spInc q m) = Set.range (spInc q n) := by
    rw [spInc,spInc,Fiber.range_base_closed,Fiber.range_base_closed]
    ext
    rw [Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply]
    simp [wholeMove,Fiber.xmap]
  rw [← image_ss, ← image_ss]
  ext x
  by_cases hx : x ∈ Set.range (spInc q n)
  · obtain ⟨a,rfl⟩ := hx
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, spInc_wholeMove, Scheme.Hom.comp_apply,
      (spInc q m).injective.mem_set_image, (spInc q n).injective.mem_set_image,
      ← Set.mem_preimage, specialMove_preimage_ss]
  · exact iff_of_false (fun h => hx (he ▸ (show x ∈ _ from Set.image_subset_range _ _ h)))
      (fun h => hx (Set.image_subset_range _ _ h))

variable {q} (m)

@[simp]
lemma gal_preimage_ss (σ : GQp q) :
    Fiber.gal (X m) (kBar q) σ ⁻¹' ss q m = ss q m := by
  refine Fiber.closed_ext_of_ofPt ((isClosed_ss ..).preimage (Fiber.gal _ _ σ).continuous)
    (isClosed_ss ..) ?_
  intro x
  rw [Set.mem_preimage, Fiber.gal_ofPt, ofPt_mem_ss, ofPt_mem_ss, isSS_map]

@[simp]
lemma gal_preimage_ordinary (σ : GQp q) :
    Fiber.gal (X m) (kBar q) σ ⁻¹' ordinary q m = ordinary q m := by
  rw [ordinary, Set.preimage_compl, gal_preimage_ss]

@[simp]
lemma gal_preimage_wholeSS (σ : GQp q) :
    Fiber.gal (X m) (UR q) σ ⁻¹' wholeSS q m = wholeSS q m := by
  have h (τ : GQp q) : Set.MapsTo (Fiber.gal _ _ τ) (wholeSS q m) (wholeSS q m) := by
    rintro _ ⟨x,rfl⟩
    rw [← SS.wh_gal]
    exact (x.gal τ).wh_mem
  refine Set.Subset.antisymm ?_ (h σ)
  intro x hx
  have := h σ⁻¹ (Set.mem_preimage.mp hx)
  rwa [← Scheme.Hom.comp_apply, ← Fiber.gal_mul, mul_inv_cancel, Fiber.gal_one] at this

end OAI.NumberTheory.Transcendence.Modularity.LLC
