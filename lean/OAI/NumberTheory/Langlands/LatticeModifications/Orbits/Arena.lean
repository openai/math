module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Band
public import OAI.NumberTheory.Langlands.AG.SceneAffine

/-! # Dimension calculus on matrix lattices

Constructible spaces (of k-points) obtained by truncating lattices
in Lie coordinates. Change-of-lattice formulas via fiber dimension,
using translation along fibers.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {A B : CommAlgCat.{0} k}
    {z u : ℤ} {lo hi : Entries n E → ℤ}

abbrev Mat (p n : ℕ) (E k : Type) [Fact p.Prime]
    [CommRing k] [ZeroCast k p] [PerfectRing k p] :=
  MatFamily n E (Laurent p k)

def base [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) : Mat p n E A →+* Mat p n E B :=
  MatFamily.map (Laurent.map φ.hom.toRingHom)

/-- Sufficient algebraicity criterion. -/
def Law (F : Mat p n E k → Mat p n E k) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (X : Mat p n E A),
    ∃ Y, ∀ φ : A ⟶ CommAlgCat.of k k,
      F (base φ X) = base φ Y

namespace Law

lemma self : Law (fun X : Mat p n E k => X) := fun {_} _ X => ⟨X, fun _ => rfl⟩

lemma frob (σ : Equiv.Perm E) : Law (MatFamily.F (p := p) (R := k) (n := n) σ) :=
  fun {_} _ X => ⟨MatFamily.F σ X, fun _ => MatFamily.F_map ..⟩

lemma const (C : Mat p n E k) : Law (fun _ => C) := by
  intro A _ X
  refine ⟨base (ground A) C, fun φ => ?_⟩
  funext i
  ext r s : 1
  change C i r s = Laurent.map φ.hom.toRingHom (Laurent.map (ground A).hom.toRingHom _)
  apply Laurent.ext_digit
  intro t
  rw [Laurent.digit_map,Laurent.digit_map]
  change _ = (ground A ≫ φ).hom _
  rw [ground_comp,ground_id]
  rfl

variable {F G : Mat p n E k → Mat p n E k}

lemma add (h : Law F) (g : Law G) : Law (fun X => F X + G X) := by
  intro A _ X; obtain ⟨Y,e⟩ := h X; obtain ⟨Z,d⟩ := g X
  exact ⟨Y + Z, fun φ => by rw [map_add,← e,← d]⟩

lemma sub (h : Law F) (g : Law G) : Law (fun X => F X - G X) := by
  intro A _ X; obtain ⟨Y,e⟩ := h X; obtain ⟨Z,d⟩ := g X
  exact ⟨Y - Z, fun φ => by rw [map_sub,← e,← d]⟩

lemma mul (h : Law F) (g : Law G) : Law (fun X => F X * G X) := by
  intro A _ X; obtain ⟨Y,e⟩ := h X; obtain ⟨Z,d⟩ := g X
  exact ⟨Y * Z, fun φ => by rw [map_mul,← e,← d]⟩

variable (C : Gauge n E (Laurent p k))

lemma ad_symm : Law (ad C).symm := ((const _).mul self).mul (const _)

lemma lang (σ : Equiv.Perm E) : Law (L σ C) :=
  self.sub (((const _).mul (frob σ)).mul (const _))

end Law

variable (lo hi)

/-- Digit coordinates as a k-point. -/
def readBand (X : Mat p n E k) : (pad p k (Band lo hi)).BasePts :=
  pad.point p (scan lo hi X)

lemma readBand_eq {X Y : Mat p n E k} (hX : X ∈ box lo) (hY : Y ∈ box lo) :
    readBand lo hi X = readBand lo hi Y ↔ X - Y ∈ box hi :=
  (pad.point p).injective.eq_iff.trans (scan_eq lo hi hX hY)

lemma readBand_surj (x : (pad p k (Band lo hi)).BasePts) :
    ∃ X ∈ box lo, readBand lo hi X = x := by
  obtain ⟨y,rfl⟩ := (pad.point p).surjective x
  exact ⟨_,writeBand_mem p y, by rw [readBand,scan_writeBand]⟩

abbrev Strip (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) (E : Type) (z u : ℤ) :=
  pad p k (Band (n := n) (E := E) (fun _ => z) (fun _ => u))

def ink [PerfectRing A p] (x : Strip p k n E z u A) : Mat p n E A :=
  writeBand p (pad.coords x)

lemma ink_fil [PerfectRing A p] (x : Strip p k n E z u A) : (ink x).Fil z :=
  box_const.mp (writeBand_mem _ _)

lemma ink_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    (x : Strip p k n E z u A) :
    ink ((Strip ..).map φ x) = base φ (ink x) := by
  rw [ink,pad.coords_map]
  exact writeBand_map _ _ φ.hom.toRingHom

def shadow (z u : ℤ) (X : Mat p n E k) : (Strip p k n E z u).BasePts :=
  readBand _ _ X

lemma shadow_eq (u : ℤ) {X Y : Mat p n E k} (hX : X.Fil z) (hY : Y.Fil z) :
    shadow z u X = shadow z u Y ↔ (X-Y).Fil u :=
  (readBand_eq _ _ (box_const.mpr hX) (box_const.mpr hY)).trans box_const

@[simp] lemma shadow_ink (x : (Strip p k n E z u).BasePts) : shadow z u (ink x) = x := by
  apply pad.bijective.1
  rw [shadow,readBand,pad.coords_point,ink,scan_writeBand]

lemma ink_sub (u : ℤ) {X : Mat p n E k} (hX : X.Fil z) :
    (ink (shadow z u X) - X).Fil u := (shadow_eq u (ink_fil (shadow z u X)) hX).mp (shadow_ink _)

lemma Law.read {F : Mat p n E k → Mat p n E k} (h : Law F) (z u : ℤ) :
    ∃ f : Strip p k n E z u ⟶ pad p k (Band lo hi),
      ∀ x : (Strip p k n E z u).BasePts, f.app x = readBand lo hi (F (ink x)) := by
  let R (x : (Strip p k n E z u).BasePts) := readBand lo hi (F (ink x))
  obtain ⟨f,e⟩ := pad.regular R (by
    intro A _ x
    obtain ⟨Y,d⟩ := h (ink x)
    refine ⟨pad.point p (scan _ _ Y), fun φ => pad.bijective.1 ?_⟩
    simp only [R,readBand,pad.coords_map,pad.coords_point,ink_map,d]
    exact scan_map _ _ _ φ.hom.toRingHom)
  exact ⟨f,congrFun e.symm⟩

lemma Law.write {F : Mat p n E k → Mat p n E k} (h : Law F) (z u z' u' : ℤ) :
    ∃ f : Strip p k n E z u ⟶ Strip p k n E z' u',
      ∀ x : (Strip p k n E z u).BasePts, f.app x = shadow z' u' (F (ink x)) :=
  h.read _ _ _ _

lemma shift_map (u : ℤ) {X : Mat p n E k} (hx : X.Fil z) :
    ∃ f : Strip p k n E z u ⟶ Strip p k n E z u, ∀ Y : Mat p n E k, Y.Fil z →
      f.app (shadow z u Y) = shadow z u (Y+X) := by
  obtain ⟨f,e⟩ := (Law.self.add (Law.const X)).write z u z u
  refine ⟨f, fun Y hy => ?_⟩
  rw [e, shadow_eq _ ((ink_fil (shadow z u Y)).add hx) (hy.add hx),
    add_sub_add_right_eq_sub]
  exact ink_sub _ hy

variable (z u)
variable (S : AddSubgroup (Mat p n E k))

/-- Truncated lattice on Lie coordinates. -/
def arena : Set (Strip p k n E z u).BasePts := shadow z u '' (S : Set _)

structure RangeOK : Prop where
  low (X : Mat p n E k) : X ∈ S → X.Fil z
  high (X : Mat p n E k) : X.Fil u → X ∈ S

structure Packed : Prop extends RangeOK z u S where
  good : KSet (arena z u S)

lemma arena_nonempty : (arena z u S).Nonempty := ⟨_,0,S.zero_mem,rfl⟩

variable {lo hi z u S}

lemma RangeOK.ink_mem (h : RangeOK z u S) {X} (hx : X ∈ S) :
    ink (shadow z u X) ∈ S := by
  simpa using S.add_mem (h.high _ (ink_sub u (h.low _ hx))) hx

lemma RangeOK.eq_arena (h : RangeOK z u S) :
    arena z u S = {x : (Strip p k n E z u).BasePts | ink x ∈ S} :=
  Set.ext fun _ => ⟨by rintro ⟨X,hX,rfl⟩; exact h.ink_mem hX,
    fun hx => ⟨_,hx,shadow_ink _⟩⟩

variable [Finite E] [PadDimAPI p k]

lemma Law.pack {F : Mat p n E k → Mat p n E k} (h : Law F)
    (hs : RangeOK z u S) (m : ∀ X, X ∈ S ↔ F X ∈ box lo) :
    Packed z u S := by
  let κ := (a : Entries n E) × Set.Iio (lo a)
  let r (x : (Strip p k n E z u).BasePts) (i : κ) := (entries (F (ink x)) i.1).digit i.2
  have eq : arena z u S = {x | r x = 0} := by
    rw [hs.eq_arena]
    ext x
    rw [Set.mem_ofPred,m]
    exact ⟨fun hx => funext fun i => hx _ _ i.2.property, fun hx a i hi => congrFun hx ⟨a,i,hi⟩⟩
  refine ⟨hs, ?_⟩
  rw [eq]
  exact pad.zero_kSet _ (by
    intro A _ x; obtain ⟨Y,e⟩ := h (ink x)
    refine ⟨fun i => (entries Y i.1).digit i.2, fun φ => funext fun i => ?_⟩
    dsimp only [r]; rw [ink_map,e]; exact Laurent.digit_map ..)

variable [SceneAPI k]

lemma Packed.measure (hs : Packed z u S) {T : AddSubgroup (Mat p n E k)} (sub : T ≤ S)
    (high : ∀ X : Mat p n E k, X.Fil u → X ∈ T)
    {Z : Space k} [Scene Z] (F : Mat p n E k → Z.BasePts)
    (regular : ∃ f : Strip p k n E z u ⟶ Z,
      ∀ x : (Strip p k n E z u).BasePts, f.app x = F (ink x))
    (kernel : ∀ X ∈ S, ∀ Y ∈ S, F X = F Y ↔ X-Y ∈ T) :
    Packed z u T ∧
    kdim (arena z u S) = kdim (F '' (S : Set _)) + kdim (arena z u T) := by
  obtain ⟨f,e⟩ := regular
  have comm (X) (hX : X ∈ S) : f.app (shadow z u X) = F X := by
    rw [e,kernel _ (hs.ink_mem hX) _ hX]
    exact high _ (ink_sub _ (hs.low _ hX))
  have eq (X) (hX : X ∈ S) : F X = F 0 ↔ X ∈ T := by
    rw [kernel _ hX _ S.zero_mem,sub_zero]
  have ker : arena z u S ∩ f.app ⁻¹' {F 0} = arena z u T := by
    ext
    constructor
    · rintro ⟨⟨X,hX,rfl⟩,hx⟩
      exact ⟨_,(eq _ hX).mp ((comm X hX).symm.trans hx),rfl⟩
    · rintro ⟨X,hX,rfl⟩
      exact ⟨⟨_,sub hX,rfl⟩,(comm X (sub hX)).trans ((eq _ (sub hX)).mpr hX)⟩
  have ht : KSet (arena z u T) := by
    rw [← ker]
    exact hs.good.inter (.preimage _ (.one _))
  refine ⟨⟨⟨fun X hX => hs.low _ (sub hX), high⟩,ht⟩, ?_⟩
  have im : f.app '' arena z u S = F '' (S : Set _) := by
    rw [arena,Set.image_image]
    exact Set.EqOn.image_eq fun X => comm X
  rw [← im]
  apply hs.good.count
  rintro _ ⟨X,hX,rfl⟩
  rw [comm _ hX]
  obtain ⟨g,d⟩ := shift_map u (hs.low _ hX)
  apply ht.bij g
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨Y,hY,rfl⟩
    have ha := S.add_mem (sub hY) hX
    rw [d Y (hs.low _ (sub hY))]
    refine ⟨⟨_,ha,rfl⟩,?_⟩
    rw [Set.mem_preimage,comm _ ha,Set.mem_singleton_iff,kernel _ ha _ hX,add_sub_cancel_right]
    exact hY
  · rintro _ ⟨Y,hY,rfl⟩ _ ⟨W,hW,rfl⟩
    have fy := hs.low _ (sub hY)
    have fw := hs.low _ (sub hW)
    have fx := hs.low _ hX
    rw [d _ fy,d _ fw, shadow_eq _ (fy.add fx) (fw.add fx),
      add_sub_add_right_eq_sub, shadow_eq _ fy fw]
    exact id
  · rintro _ ⟨⟨Y,hY,rfl⟩,e⟩
    rw [Set.mem_preimage,comm _ hY,Set.mem_singleton_iff,kernel _ hY _ hX] at e
    exact ⟨_,⟨_,e,rfl⟩,by rw [d _ (hs.low _ (sub e)), sub_add_cancel]⟩

omit [SceneAPI k] in
lemma packed_rect {H : Gauge n E (Laurent p k)}
    (h : RangeOK z u (rectangle H lo)) : Packed z u (rectangle H lo) :=
  (Law.ad_symm H).pack (lo := lo) h fun _ => Iff.rfl

lemma arena_rectangles {H : Gauge n E (Laurent p k)} (le : lo ≤ hi)
    (hs : Packed z u (rectangle H lo))
    (high : ∀ X : Mat p n E k, X.Fil u → X ∈ rectangle H hi) :
    kdim (arena z u (rectangle H lo)) =
      (Nat.card (Band lo hi) : WithBot ℕ∞) + kdim (arena z u (rectangle H hi)) := by
  let F := fun X => readBand lo hi ((ad H).symm X)
  have m := hs.measure (rect_mono le) high F ((Law.ad_symm H).read ..)
    (by
      intro X hX Y hY
      change readBand .. = _ ↔ (ad H).symm (X-Y) ∈ box hi
      rw [map_sub]; exact readBand_eq lo hi hX hY)
  have im : F '' (rectangle H lo : Set _) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨Y,hY,rfl⟩ := readBand_surj lo hi x
    refine ⟨ad H Y, ?_, ?_⟩
    · change (ad H).symm _ ∈ box lo
      rwa [AddEquiv.symm_apply_apply]
    · dsimp only [F]
      rw [AddEquiv.symm_apply_apply]
  rw [m.2,im,kdim_univ,PadDimAPI.dimension]

abbrev filBox (p n : ℕ) (E k : Type) [Fact p.Prime] [Field k] [ZeroCast k p] [PerfectRing k p]
    (l : ℤ) : AddSubgroup (Mat p n E k) := box (fun _ => l)

lemma arena_level {l} (hs : Packed z u (filBox p n E k l)) :
    kdim (arena z u (filBox p n E k l)) =
      Nat.card (Band (n := n) (E := E) (fun _ => l) (fun _ => u)) := by
  rw [← PadDimAPI.dimension (p := p) (k := k), ← kdim_univ]
  obtain ⟨f,e⟩ := Law.self.write (p := p) (k := k) (n := n) (E := E) z u l u
  have d (X) (hX : X ∈ filBox p n E k l) :
      f.app (shadow z u X) = shadow l u X := by
    rw [e]
    exact (shadow_eq _ (box_const.mp (hs.ink_mem hX)) (box_const.mp hX)).mpr (ink_sub _ (hs.low _ hX))
  symm
  apply hs.good.bij f
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    rw [d _ hX,d _ hY,shadow_eq _ (box_const.mp hX) (box_const.mp hY),
      shadow_eq _ (hs.low _ hX) (hs.low _ hY)]
    exact id
  · intro x _
    obtain ⟨X,hX,rfl⟩ := readBand_surj _ _ x
    exact ⟨_,⟨_,hX,rfl⟩,d _ hX⟩

lemma Packed.raise {l} (hs : Packed z u S) (le : l ≤ u)
    (high : filBox p n E k l ≤ S) :
    kdim (arena z u S) = kdim (arena z l S) +
      Nat.card (Band (n := n) (E := E) (fun _ => l) (fun _ => u)) := by
  obtain ⟨h,m⟩ := hs.measure high (fun _ h => box_const.mpr (h.weaken le))
    (shadow z l) (Law.self.write ..)
    (fun _ hX _ hY => (shadow_eq _ (hs.low _ hX) (hs.low _ hY)).trans box_const.symm)
  rw [m,arena_level h]
  rfl

/-- The additive congruence stabilizer inside a chosen domain lattice. -/
def buffer (S : AddSubgroup (Mat p n E k))
    (σ : Equiv.Perm E) (C : Gauge n E (Laurent p k)) (l : ℤ) :=
  S ⊓ (filBox p n E k l).comap (L σ C)

lemma buffer_count {C H : Gauge n E (Laurent p k)}
    (le : lo ≤ hi) {l} (hlu : l ≤ u)
    (low : ∀ X ∈ rectangle H lo, X.Fil z)
    (high : ∀ X : Mat p n E k, X.Fil l → X ∈ rectangle H hi)
    (lang : L σ C '' (rectangle H hi : Set _) = rectangle H lo)
    (deep : ∀ X : Mat p n E k, X.Fil u → (L σ C X).Fil l) :
    Packed z u (buffer (rectangle H hi) σ C l) ∧
    kdim (arena z u (buffer (rectangle H hi) σ C l)) +
      Nat.card (Band lo hi) =
      Nat.card (Band (n := n) (E := E) (fun _ => l) (fun _ => u)) := by
  have hs : Packed z u (rectangle H hi) := packed_rect
    ⟨fun X hX => low _ (rect_mono le hX), fun X hX => high _ (hX.weaken hlu)⟩
  have ht : Packed z l (rectangle H lo) := packed_rect ⟨low,fun X hX => rect_mono le (high _ hX)⟩
  have m (X) (hX : X ∈ rectangle H hi) : (L σ C X).Fil z := low _ (by
    change _ ∈ (rectangle H lo : Set (Mat p n E k))
    rw [← lang]
    exact ⟨_,hX,rfl⟩)
  obtain ⟨hb,e⟩ := hs.measure (T := buffer (rectangle H hi) σ C l)
    inf_le_left (fun _ hX => ⟨hs.high _ hX, box_const.mpr (deep _ hX)⟩)
    (fun X => shadow z l (L σ C X)) ((Law.lang C σ).write ..)
    (fun X hX Y hY => by
      rw [shadow_eq _ (m _ hX) (m _ hY), ← map_sub]
      exact ⟨fun h => ⟨(rectangle H hi).sub_mem hX hY,box_const.mpr h⟩, fun h => box_const.mp h.2⟩)
  refine ⟨hb,?_⟩
  rw [← Set.image_image,lang, ← arena,arena_rectangles le ht high,
    hs.raise hlu (fun _ h => high _ (box_const.mp h))] at e
  apply kdim_cancel (arena_nonempty z l (rectangle H hi))
  rw [add_assoc,add_comm,← e,add_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
