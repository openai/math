module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualRational

/-!
# Boundary calculations under good reduction

One §J.1, boundary map via a concrete cocycle presentation of
the class. Main lemmas on `ModGood`:

* `fiber_bij`, `boundary_bij`: comparison via reduction. We
  use integral point lifting to characteristic zero; hence this
  is for points downstairs in `G.pts ℤp` (not asserting lifting
  of all mod-p points downstairs). On boundary classes both
  descriptions use cocycles on `GQp`, so the comparison includes
  inflation for residual coefficients. Thus these are the usual
  unramified boundary classes as computed on the special fiber:
  we take **all** lifts, hence all cocycles of the class (also
  `boundary_class` etc.). For surjectivity onto the residue Galois
  group itself see `residueAction_surjective` elsewhere in the library.
* `boundary_eq_iff`, `boundary_mul`, `boundary_Z`, etc.
* `star_iff_frob`, `star_iff_residue`: membership in G* iff a residual
  rational lift exists.
* `index_le`: index bound.

No use of Hensel or smooth integral models; no need here for
surjectivity of Lang boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Cover

open Groups Matrix Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Model n} {c : Cover G} {p : Nat.Primes}

local notation "GLm" => GeneralLinearGroup.map
local notation "j" => GLm (Zp_Qpbar p)

/-- Cocycles computed by a lift. -/
def delta (y : GL n (Qpbar p)) (g : GQp p) : GL n (Qpbar p) :=
  y⁻¹ * GLm g.toRingHom y

lemma delta_cocycle (y : GL n (Qpbar p)) (g g' : GQp p) :
    delta y (g*g') = delta y g * GLm g.toRingHom (delta y g') := by
  unfold delta
  rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rfl

lemma continuous_delta (y : GL n (Qpbar p)) : Continuous (delta y) := by
  unfold delta
  apply continuous_const.mul
  rw [continuous_GL_iff]
  intro i
  simp only [glEntries_map, Function.comp_apply]
  exact continuous_id.smul continuous_const

lemma mem_boundary {x : GL n ℤ_[p]} {a : GQp p → GL (Fin c.m) (Qpbar p)} :
    a ∈ c.boundary p x ↔ ∃ y ∈ c.fiber (j x), delta y = a := Iff.rfl

lemma boundary_cocycle {x : GL n ℤ_[p]} {a : GQp p → GL (Fin c.m) (Qpbar p)}
    (ha : a ∈ c.boundary p x) (g g' : GQp p) :
    a (g*g') = a g * GLm g.toRingHom (a g') := by
  obtain ⟨y,-,rfl⟩ := mem_boundary.mp ha
  exact delta_cocycle ..

lemma boundary_continuous {x : GL n ℤ_[p]} {a : GQp p → GL (Fin c.m) (Qpbar p)}
    (ha : a ∈ c.boundary p x) : Continuous a := by
  obtain ⟨y,-,rfl⟩ := mem_boundary.mp ha
  exact continuous_delta y

/-! ## Galois-fixed lifts -/

lemma gal_Zp (x : GL n ℤ_[p]) (g : GQp p) :
    GLm g.toRingHom (j x) = j x :=
  Units.ext (Matrix.ext fun _ _ => g.commutes _)

lemma delta_Zp (x : GL n ℤ_[p]) : delta (j x) = 1 :=
  funext fun g => (inv_mul_eq_one.mpr (gal_Zp x g).symm)

lemma of_delta_one {y : GL n (Qpbar p)} (hi : IsInt y) (hy : delta y = 1) :
    ∃ x, j x = y := by
  refine exists_GL_map _ (Zp_Qpbar_injective p) y fun i => ?_
  have fixed (g : GQp p) : g (glEntries y i) = glEntries y i := by
    have he : y = GLm g.toRingHom y := inv_mul_eq_one.mp (congrFun hy g)
    exact (congrFun ((glEntries_map ..).symm.trans (congrArg glEntries he.symm)) i)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  have hxi := hi.norm_le i
  rw [← hx, norm_algebraMap, norm_one, mul_one] at hxi
  exact ⟨⟨x,hxi⟩, hx⟩

/-! ## Fibers and kernel -/

namespace IsHom

variable {R S : Type} [CommRing R] [CommRing S]
variable (h : c.IsHom R)
include h
variable {x x' : GL n R} {y y' z : GL (Fin c.m) R}

lemma one_Z : (1 : GL (Fin c.m) R) ∈ c.Z R := ⟨h.source.one_mem, h.q_one⟩

lemma mul_fiber (hy : y ∈ c.fiber x) (hy' : y' ∈ c.fiber x') :
    y*y' ∈ c.fiber (x*x') :=
  ⟨h.source.mul_mem hy.1 hy'.1, by rw [h.q_mul hy.1 hy'.1, hy.2, hy'.2]⟩

lemma inv_fiber (hy : y ∈ c.fiber x) :
    y⁻¹ ∈ c.fiber x⁻¹ :=
  ⟨h.source.inv_mem hy.1, by rw [h.q_inv hy.1, hy.2]⟩

lemma mul_Z_fiber (hy : y ∈ c.fiber x) (hz : z ∈ c.Z R) :
    y*z ∈ c.fiber x := by
  rw [← mul_one x]
  exact h.mul_fiber hy hz

lemma inv_mul_Z (hy : y ∈ c.fiber x) (hy' : y' ∈ c.fiber x) :
    y⁻¹*y' ∈ c.Z R := by
  have := h.mul_fiber (h.inv_fiber hy) hy'
  rw [inv_mul_cancel] at this
  exact this

lemma map_fiber (f : R →+* S) (hy : y ∈ c.fiber x) :
    GLm f y ∈ c.fiber (GLm f x) :=
  ⟨c.H.map_mem f hy.1, by rw [h.q_map _ hy.1, hy.2]⟩

lemma map_fiber_iff (f : R →+* S) (hf : Function.Injective f) :
    GLm f y ∈ c.fiber (GLm f x) ↔ y ∈ c.fiber x := by
  refine ⟨fun ⟨hy,hq⟩ => ?_, h.map_fiber f⟩
  rw [c.H.map_mem_iff f hf] at hy
  rw [h.q_map _ hy] at hq
  exact ⟨hy, GLmap_injective f hf hq⟩

end IsHom

namespace ModGood
variable (h : c.ModGood p)
include h

lemma charZero : c.Isogeny (Qpbar p) := h.isogeny _
lemma zp : c.IsHom ℤ_[p] := h.good.isHom_Zp p

variable {x x' : GL n ℤ_[p]} {y y' : GL (Fin c.m) (Qpbar p)}
variable {a a' : GQp p → GL (Fin c.m) (Qpbar p)}

lemma nonempty_fiber_iff :
    (c.fiber (j x)).Nonempty ↔ x ∈ G.pts ℤ_[p] := by
  rw [← G.map_mem_iff _ (Zp_Qpbar_injective p)]
  exact ⟨fun hy => h.charZero.star_subset hy, fun hx => h.charZero.surj hx⟩

lemma fiber_gal (hy : y ∈ c.fiber (j x)) (g : GQp p) :
    GLm g.toRingHom y ∈ c.fiber (j x) := by
  rw [← gal_Zp x g]
  exact h.charZero.map_fiber _ hy

lemma delta_Z (hy : y ∈ c.fiber (j x)) (g : GQp p) :
    delta y g ∈ c.Z (Qpbar p) :=
  h.charZero.inv_mul_Z hy (h.fiber_gal hy g)

lemma fiber_int (hy : y ∈ c.fiber (j x)) : IsInt y :=
  h.integral hy.1 (by rw [hy.2]; exact isInt_Zp_Qpbar p x)

lemma Z_int (hy : y ∈ c.Z (Qpbar p)) : IsInt y :=
  h.integral hy.1 (by rw [hy.2]; exact isInt_one)

lemma fiber_red (hy : y ∈ c.fiber (j x)) :
    reduceGL p y ∈ c.fiber (red p x) :=
  let hi := h.fiber_int hy
  ⟨c.H.reduceGL_mem hi hy.1, by
    rw [h.charZero.q_reduceGL hi hy.1, hy.2]
    exact reduceGL_Zp_Qpbar p x⟩

/-- For an **integral point downstairs**, reduction identifies the fibers. -/
theorem fiber_bij (hx : x ∈ G.pts ℤ_[p]) :
    Set.BijOn (reduceGL p) (c.fiber (j x)) (c.fiber (red p x)) := by
  refine ⟨fun _ => h.fiber_red, ?_, ?_⟩
  · intro y hy y' hy' he
    apply inv_mul_eq_one.mp
    apply h.reduce_Z.injOn (h.charZero.inv_mul_Z hy hy') h.charZero.one_Z
    rw [reduceGL_mul (h.fiber_int hy).inv (h.fiber_int hy'), reduceGL_inv (h.fiber_int hy),
      he, inv_mul_cancel, reduceGL_one]
  · intro z hz
    obtain ⟨y,hy⟩ := h.nonempty_fiber_iff.mpr hx
    obtain ⟨u,hu,he⟩ := h.reduce_Z.surjOn (h.iso.inv_mul_Z (h.fiber_red hy) hz)
    refine ⟨_, h.charZero.mul_Z_fiber hy hu, ?_⟩
    rw [reduceGL_mul (h.fiber_int hy) (h.Z_int hu), he, mul_inv_cancel_left]

theorem Z_inertia (hy : y ∈ c.Z (Qpbar p)) {g : GQp p} (hg : g ∈ inertia p) :
    GLm g.toRingHom y = y :=
  h.reduce_Z.injOn (h.charZero.map_mem_Z _ hy) hy (reduceGL_inertia hg (h.Z_int hy))

/-! ## Boundary classes -/

lemma boundary_nonempty (hx : x ∈ G.pts ℤ_[p]) : (c.boundary p x).Nonempty :=
  (h.nonempty_fiber_iff.mpr hx).image _

lemma boundary_Z (ha : a ∈ c.boundary p x) (g : GQp p) : a g ∈ c.Z (Qpbar p) := by
  obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
  exact h.delta_Z hy g

lemma boundary_inertia (ha : a ∈ c.boundary p x) {g : GQp p} (hg : g ∈ inertia p) :
    a g = 1 := by
  apply h.reduce_Z.injOn (h.boundary_Z ha g) h.charZero.one_Z
  obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
  have hi := h.fiber_int hy
  erw [delta, reduceGL_mul hi.inv (hi.gal g), reduceGL_inv hi,
    reduceGL_inertia hg hi, inv_mul_cancel, reduceGL_one]

lemma delta_reduce (hy : y ∈ c.fiber (j x)) (g : GQp p) :
    reduceGL p (delta y g) =
      (reduceGL p y)⁻¹ * GLm (MulSemiringAction.toRingHom _ _ g) (reduceGL p y) := by
  have hi := h.fiber_int hy
  erw [delta, reduceGL_mul hi.inv (hi.gal g), reduceGL_inv hi, reduceGL_gal g hi]

/-- Compatibility with the boundary via reduction (then inflation). -/
theorem boundary_bij (hx : x ∈ G.pts ℤ_[p]) :
    Set.BijOn (fun a => reduceGL p ∘ a) (c.boundary p x) (c.residualBoundary p x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
    exact ⟨_, h.fiber_red hy, funext fun g => (h.delta_reduce hy g).symm⟩
  · intro a ha a' ha' he
    exact funext fun g =>
      h.reduce_Z.injOn (h.boundary_Z ha g) (h.boundary_Z ha' g) (congrFun he g)
  · rintro a ⟨y,hy,rfl⟩
    obtain ⟨y,hy',rfl⟩ := (h.fiber_bij hx).surjOn hy
    exact ⟨_, ⟨y,hy',rfl⟩, funext (h.delta_reduce hy')⟩

lemma delta_mul (hy : y ∈ c.fiber (j x)) (hy' : y' ∈ c.H.pts (Qpbar p)) :
    delta (y*y') = delta y * delta y' := by
  funext g
  have he := h.charZero.central (h.delta_Z hy g) hy'
  rw [delta, _root_.mul_inv_rev, map_mul, ← mul_assoc, mul_assoc _ y⁻¹, ← delta,
    he.symm.inv_left.eq, mul_assoc]
  rfl

/-- Exactness of our cocycle presentation: all representatives, related
precisely by kernel coboundaries. -/
theorem boundary_class (ha : a ∈ c.boundary p x) :
    a' ∈ c.boundary p x ↔ ∃ z ∈ c.Z (Qpbar p), a * delta z = a' := by
  obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
  rw [mem_boundary]
  constructor
  · rintro ⟨y',hy',rfl⟩
    have hz := h.charZero.inv_mul_Z hy hy'
    exact ⟨_, hz, by rw [← h.delta_mul hy hz.1, mul_inv_cancel_left]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, h.charZero.mul_Z_fiber hy hz, h.delta_mul hy hz.1⟩

lemma boundary_eq_of_mem (ha : a ∈ c.boundary p x) (ha' : a ∈ c.boundary p x') :
    c.boundary p x = c.boundary p x' :=
  Set.ext fun _ => (h.boundary_class ha).trans (h.boundary_class ha').symm

lemma boundary_mul (ha : a ∈ c.boundary p x) (ha' : a' ∈ c.boundary p x') :
    a * a' ∈ c.boundary p (x*x') := by
  obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
  obtain ⟨y',hy',rfl⟩ := mem_boundary.mp ha'
  rw [mem_boundary, map_mul]
  exact ⟨_, h.charZero.mul_fiber hy hy', h.delta_mul hy hy'.1⟩

lemma boundary_inv (ha : a ∈ c.boundary p x) : a⁻¹ ∈ c.boundary p x⁻¹ := by
  obtain ⟨y,hy,rfl⟩ := mem_boundary.mp ha
  rw [mem_boundary, map_inv]
  have hi := h.charZero.inv_fiber hy
  refine ⟨_, hi, ?_⟩
  apply mul_left_cancel (a := delta y)
  rw [← h.delta_mul hy hi.1, mul_inv_cancel, mul_inv_cancel]
  simpa only [map_one] using delta_Zp (p := p) (n := Fin c.m) 1

theorem one_mem_boundary_iff (x : GL n ℤ_[p]) :
    1 ∈ c.boundary p x ↔ x ∈ c.star ℤ_[p] := by
  rw [mem_boundary]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,rfl⟩ := of_delta_one (h.fiber_int hy) he
    exact ⟨_, (h.zp.map_fiber_iff _ (Zp_Qpbar_injective p)).mp hy⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_, h.zp.map_fiber _ ⟨hy,rfl⟩, delta_Zp y⟩

theorem boundary_eq_iff (hx : x ∈ G.pts ℤ_[p]) :
    c.boundary p x = c.boundary p x' ↔ x⁻¹*x' ∈ c.star ℤ_[p] := by
  obtain ⟨a,ha⟩ := h.boundary_nonempty hx
  rw [← h.one_mem_boundary_iff]
  constructor
  · intro he
    rw [← inv_mul_cancel a]
    exact h.boundary_mul (h.boundary_inv ha) (he ▸ ha)
  · intro he
    apply h.boundary_eq_of_mem ha
    simpa only [mul_one,mul_inv_cancel_left] using h.boundary_mul ha he

theorem boundary_eq_of_red (hx : x ∈ G.pts ℤ_[p]) (hx' : x' ∈ G.pts ℤ_[p])
    (he : red p x = red p x') : c.boundary p x = c.boundary p x' := by
  obtain ⟨a,ha⟩ := h.boundary_nonempty hx
  have hb := (h.boundary_bij hx).mapsTo ha
  rw [residualBoundary, he, ← residualBoundary] at hb
  obtain ⟨a',ha',he'⟩ := (h.boundary_bij hx').surjOn hb
  have e : a' = a :=
    funext fun g => h.reduce_Z.injOn (h.boundary_Z ha' g) (h.boundary_Z ha g) (congrFun he' g)
  exact h.boundary_eq_of_mem ha (e ▸ ha')

/-! ## Frobenius-fixed residual lifts -/

open Residual

local notation "resGL" => GLm (PadicInt.toZMod (p := p.val))
local notation "inc" => castFp (K := kbar p) p.val

omit h in
lemma red_fr (x : GL n ℤ_[p]) : fr p.val (red p x) = red p x := by
  rw [fr, red, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp]
  congr 2
  exact Zp_charP_unique p _ _

/-- The `star` criterion over the prime field. -/
theorem star_iff_residue (hx : x ∈ G.pts ℤ_[p]) :
    x ∈ c.star ℤ_[p] ↔ resGL x ∈ c.star (ZMod p.val) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_, h.zp.map_fiber _ ⟨hy,rfl⟩⟩
  · rintro ⟨y,hy⟩
    rw [← h.one_mem_boundary_iff, mem_boundary]
    have hb := h.fiber_bij hx
    have hfy : GLm inc y ∈ c.fiber (red p x) :=
      (h.iso.of_injective inc (inc).injective).map_fiber inc hy
    obtain ⟨z,hz,hzy⟩ := hb.surjOn hfy
    refine ⟨z,hz,?_⟩
    funext g
    apply inv_mul_eq_one.mpr
    apply hb.injOn hz (h.fiber_gal hz g)
    erw [reduceGL_gal g (h.fiber_int hz), hzy, ← MonoidHom.comp_apply,
      ← GeneralLinearGroup.map_comp]
    congr 2
    exact Subsingleton.elim _ _

/-- The `star` criterion over `kbar`. -/
theorem star_iff_frob (hx : x ∈ G.pts ℤ_[p]) :
    x ∈ c.star ℤ_[p] ↔ ∃ y ∈ c.H.pts (kbar p),
      c.q y = red p x ∧ GLm (frobenius _ p.val) y = y := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨red p y, c.H.map_mem _ hy, h.zp.q_map _ hy, red_fr y⟩
  · rintro ⟨y,hy,hq,hf⟩
    have hyFp i := (mem_range_castFp p.val).mpr
      (grid_entries p.val ((mem_fixed _).mpr hf) i)
    obtain ⟨z,rfl⟩ := exists_GL_map inc (inc).injective y hyFp
    have hz := h.iso.of_injective inc (inc).injective
    rw [h.star_iff_residue hx]
    exact ⟨z, (hz.map_fiber_iff _ (inc).injective).mp ⟨hy,hq⟩⟩

theorem star_iff_projHom (hx : x ∈ G.pts ℤ_[p]) :
    x ∈ c.star ℤ_[p] ↔ red p x ∈ (projHom p.val h.iso.toIsHom).range := by
  rw [h.star_iff_frob hx, mem_projHom_range]
  exact exists_congr (fun _ => and_congr_right fun _ => and_comm)

/-! ## Index bound -/

lemma ncard_Z : (c.Z (kbar p)).ncard = (c.Z qbar).ncard := by
  let i : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  rw [← h.reduce_Z.ncard_eq, (h.bijOn_Z i).ncard_eq]

lemma frob_tag (hx : x ∈ G.pts ℤ_[p]) :
    ∃ z ∈ c.Z (kbar p), ∃ y ∈ c.fiber (red p x), fr p.val y = z*y := by
  obtain ⟨y,hy,he⟩ := h.iso.surj (G.map_mem (Zp_kbar p) hx)
  have hf := red_fr x
  unfold red at hf
  rw [← he] at hf
  obtain ⟨z,hz,hf'⟩ := fr_lift _ h.iso.toIsHom hy hf
  exact ⟨z,hz,y,⟨hy,he⟩,hf'.trans (h.iso.central hz hy).symm.eq⟩

lemma star_of_tag (hx : x ∈ G.pts ℤ_[p]) (hx' : x' ∈ G.pts ℤ_[p]) {z}
    (ht : ∃ y ∈ c.fiber (red p x), fr p.val y = z*y)
    (ht' : ∃ y ∈ c.fiber (red p x'), fr p.val y = z*y) :
    x⁻¹*x' ∈ c.star ℤ_[p] := by
  obtain ⟨y,hy,hf⟩ := ht
  obtain ⟨y',hy',hf'⟩ := ht'
  rw [h.star_iff_frob (h.zp.target.mul_mem (h.zp.target.inv_mem hx) hx'), map_mul, map_inv]
  have hw := h.iso.mul_fiber (h.iso.inv_fiber hy) hy'
  refine ⟨_, hw.1, hw.2, ?_⟩
  unfold fr at hf hf'
  rw [map_mul, map_inv, hf, hf', _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Index is at most the cardinality of the kernel. -/
lemma index_le {ι : Type*} {f : ι → GL n ℤ_[p]} (hs : ∀ i, f i ∈ G.pts ℤ_[p])
    (hd : Pairwise (fun i k => (f i)⁻¹*f k ∉ c.star ℤ_[p])) :
    Finite ι ∧ Nat.card ι ≤ (c.Z qbar).ncard := by
  choose z hz ht using fun i => h.frob_tag (hs i)
  have hi : Function.Injective (fun i => (⟨z i,hz i⟩ : c.Z (kbar p))) := by
    intro i k e
    have e' : z i = z k := congrArg Subtype.val e
    by_contra ne
    exact hd ne (h.star_of_tag (hs i) (hs k) (ht i) (e'.symm ▸ ht k))
  have := h.iso.finite.to_subtype
  rw [← h.ncard_Z, ← Nat.card_coe_set_eq]
  exact ⟨Finite.of_injective _ hi, Nat.card_le_card_of_injective _ hi⟩

lemma ncard_le {s : Set (GL n ℤ_[p])} (hs : s ⊆ G.pts ℤ_[p])
    (hd : s.Pairwise (fun x y => x⁻¹*y ∉ c.star ℤ_[p])) :
    s.ncard ≤ (c.Z qbar).ncard := by
  rw [← Nat.card_coe_set_eq]
  exact (h.index_le (fun i : s => hs i.property) hd.subtype).2

end ModGood
end OAI.NumberTheory.Transcendence.MumfordTate.J.Cover
