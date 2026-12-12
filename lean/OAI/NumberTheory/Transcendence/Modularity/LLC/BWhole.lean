module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TURSp


@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local

variable (q : Nat.Primes) (m : Lvl)

abbrev whole := Fiber (X m) (UR q)
abbrev special := Fiber (X m) (kBar q)

/-- Special fiber inclusion. -/
abbrev spInc : special q m ⟶ whole q m := Fiber.base _ _ _

variable {q m}

/-- Closed point in the whole model. -/
def wholePt (x : (X m).pt (kBar q)) : whole q m :=
  spInc q m (Fiber.ofPt x)

theorem wholePt_eq (x : (X m).pt (kBar q)) :
    wholePt x = (Fiber.point x (algebraMap (UR q) (kBar q))).support := by
  simp [wholePt, spInc, Fiber.base, Fiber.bmap, Fiber.ofPt, ← Scheme.pt.support_pt]

theorem wholePt_injective :
    Function.Injective (wholePt (m := m) (q := q)) :=
  (spInc q m).isClosedEmbedding.injective.comp Fiber.ofPt_injective

lemma spInc_ofPt (x : (X m).pt (kBar q)) :
    spInc q m (Fiber.ofPt x) = wholePt x := rfl

theorem isClosed_wholePt (x : (X m).pt (kBar q)) : IsClosed {wholePt x} := by
  rw [wholePt, ← Set.image_singleton]
  exact (spInc q m).isClosedMap _ (Fiber.isClosed_ofPt x)

open IsLocalRing

lemma exists_wholePt {x : whole q m} (hx : IsClosed {x}) :
    ∃ p, wholePt p = x := by
  let f := Fiber.snd (X m) (UR q)
  have : IsClosed {f x} := Set.image_singleton .. ▸ f.isClosedMap _ hx
  have he : f x = closedPoint (UR q) :=
    PrimeSpectrum.ext (eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp this))
  have : x ∈ Set.range (spInc q m) := by
    rw [spInc,Fiber.range_base_closed]; exact he
  obtain ⟨y,rfl⟩ := this
  have hy : IsClosed {y} := by
    exact preimage_closedPoints_subset (spInc q m).injective (spInc q m).continuous hx
  obtain ⟨p,rfl⟩ := Fiber.exists_ofPt hy
  exact ⟨_, rfl⟩

lemma wholePt_gal (x : (X m).pt (kBar q)) (σ : GQp q) :
    Fiber.gal (X m) (UR q) σ (wholePt x) =
      wholePt (x.map (gMap (kBar q) σ⁻¹)) := by
  rw [wholePt, wholePt, spInc, ← Scheme.Hom.comp_apply, Fiber.base_gal,
    Scheme.Hom.comp_apply, Fiber.gal_ofPt]

lemma wholePt_xmap {n : Lvl} (f : X m ⟶ X n) (x : (X m).pt (kBar q)) :
    Fiber.xmap (UR q) f (wholePt x) = wholePt (f.pt x) := by
  rw [wholePt, spInc, ← Scheme.Hom.comp_apply, ← Fiber.xmap_base,
    Scheme.Hom.comp_apply, Fiber.xmap_ofPt]
  rfl

lemma fst_wholePt (x : (X m).pt (kBar q)) :
    Fiber.fst (X m) (UR q) (wholePt x) = x.support := by
  rw [wholePt_eq, ← Scheme.pt.support_pt, Fiber.fst_point]

lemma exists_isClosed_singleton_of_isClosed {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T0Space T] {S : Set T} (hn : S.Nonempty) (h : IsClosed S) :
    ∃ x ∈ S, IsClosed {x} := by
  obtain ⟨V,hV,⟨x,hx⟩,hc,hmin⟩ := h.exists_minimal_nonempty_closed_subset hn
  refine ⟨x,hV hx, closure_subset_iff_isClosed.mp ?_⟩
  intro y hy
  have hxy := specializes_iff_mem_closure.mpr hy
  have := hmin (closure {y}) (closure_minimal
    (Set.singleton_subset_iff.mpr (hxy.mem_closed hc hx)) hc)
    (Set.singleton_nonempty _).closure isClosed_closure
  exact (hxy.antisymm (specializes_iff_mem_closure.mpr (this.symm ▸ hx))).eq.symm

lemma clearWholePt (U : Set (whole q m)) (hU : IsOpen U)
    (h : ∀ p, wholePt p ∈ U) : U = Set.univ := by
  by_contra hn
  obtain ⟨x,hx,hc⟩ := exists_isClosed_singleton_of_isClosed
    (Set.nonempty_compl.mpr hn) hU.isClosed_compl
  obtain ⟨p,rfl⟩ := exists_wholePt hc
  exact hx (h p)

lemma baseUR (q : Nat.Primes) :
    ModelSpec.Base q (algebraMap (UR q) (kBar q)) :=
  ⟨maximalIdeal_UR q, surjective_UR_kBar q⟩

lemma Models.regular (hm : Safe q m) {x : (X m).pt (kBar q)} {α}
    (hx : Models x α) :
    IsRegularLocalRing ((whole q m).Os (wholePt x)) := by
  rw [wholePt_eq]
  exact (baseUR q).regular hm hx

lemma coheight_whole (x : whole q m) : Order.coheight x ≤ 2 :=
  coheight_finite (lineBase _ (jm m)) x

lemma coheight_wholePt (x : (X m).pt (kBar q)) :
    Order.coheight (wholePt x) = 2 :=
  dim_closed _ (isClosed_wholePt x)

lemma dim_wholePt (x : (X m).pt (kBar q)) :
    ringKrullDim ((whole q m).Os (wholePt x)) = 2 := by
  refine (ringKrullDim_stalk_eq_coheight _).trans ?_
  rw [coheight_wholePt]; rfl

namespace Fiber

lemma dim_fiber {k : Type} [Field k] (x : Fiber (X m) k) :
    Order.height x + Order.coheight x = 1 :=
  dim_finite (lineBase _ (jm m)) x

lemma coheight_closed_fiber {k : Type} [Field k] (x : Fiber (X m) k)
    (hx : IsClosed {x}) : Order.coheight x = 1 := by
  have := dim_fiber x
  have h : IsMin x := by
    intro y hy
    have e := Specializes.mem_closed (show x ⤳ y from hy) hx (Set.mem_singleton _)
    change y = x at e
    exact e.ge
  rwa [Order.height_eq_zero.mpr h, zero_add] at this

end Fiber

/-! ## Volume on geometric fibers -/

instance (R : Type) [CommRing R] : Flat (Fiber.xmap R (volume m)) :=
  Fiber.xmap_property @Flat _ _ inferInstance

instance (R : Type) [CommRing R] : IsProper (Fiber.xmap R (volume m)) :=
  Fiber.xmap_property @IsProper _ _ inferInstance

namespace Vol

variable {n : ℕ} {k : Type} [Field k]

instance : IsLocallyArtinian (Fiber (Sp (Cyclo n)) k) :=
  .of_locallyQuasiFinite (Fiber.snd _ _)

def ofVol (ε : Vol n k) : Fiber (Sp (Cyclo n)) k :=
  Fiber.ofPt ε.pt

lemma ofVol_injective :
    Function.Injective (ofVol (n := n) (k := k)) :=
  Fiber.ofPt_injective.comp ((Function.LeftInverse.injective (g := ofPt) ofPt_pt))

lemma ofVol_surjective [IsAlgClosed k] :
    Function.Surjective (ofVol (n := n) (k := k)) := by
  intro x
  obtain ⟨a,rfl⟩ := Fiber.exists_ofPt (x := x) (isClosed_discrete _)
  exact ⟨ofPt a, by rw [ofVol,pt_ofPt]⟩

lemma xmap_power {m : ℕ} [NeZero n] [NeZero m]
    (h : m ∣ n) (a : (ZMod m)ˣ) (ε : Vol n k) :
    Fiber.xmap k (power h a) ε.ofVol = (a • ε.reduce h).ofVol := by
  rw [ofVol, ofVol, Fiber.xmap_ofPt,Vol.power_pt]

lemma bmap {l : Type} [Field l] (σ : k →+* l) (ε : Vol n k) :
    Fiber.bmap _ σ (ε.map σ).ofVol = ε.ofVol := by
  rw [ofVol,← Vol.pt_map,Fiber.bmap_ofPt_map]; rfl

end Vol

namespace Fiber

variable {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]

/-- Volume of an underlying point, as a root of unity. -/
def geoVol (x : Fiber (X m) k) : Vol m k :=
  (Vol.ofVol_surjective (Fiber.xmap k (volume m) x)).choose

lemma volume_eq (x : Fiber (X m) k) :
    xmap k (volume m) x = (geoVol x).ofVol :=
  (Vol.ofVol_surjective _).choose_spec.symm

@[simp]
lemma geoVol_ofPt (x : (X m).pt k) : geoVol (ofPt x) = LLC.vol x := by
  rw [← Vol.ofVol_injective.eq_iff, ← volume_eq, xmap_ofPt, Vol.ofVol, pt_vol]

lemma geoVol_surjective [Model] :
    Function.Surjective (geoVol (m := m) (k := k)) := by
  intro ε
  obtain ⟨x,hx⟩ := (xmap k (volume m)).surjective ε.ofVol
  rw [volume_eq] at hx
  exact ⟨_,Vol.ofVol_injective hx⟩

lemma geoVol_locallyConstant :
    IsLocallyConstant (geoVol (m := m) (k := k)) := by
  intro s
  have e : geoVol ⁻¹' s = xmap k (volume m) ⁻¹' (Vol.ofVol '' s) := by
    ext x
    simp [volume_eq, Vol.ofVol_injective.eq_iff]
  rw [e]
  exact (isOpen_discrete _).preimage (xmap _ _).continuous

lemma geoVol_bmap (f : k →+* l) (x : Fiber (X m) l) :
    (geoVol (bmap _ f x)).map f = geoVol x := by
  obtain ⟨ε,hε⟩ := Vol.map_surjective f (geoVol x)
  suffices geoVol (bmap _ f x) = ε by rw [this,hε]
  apply Vol.ofVol_injective
  rw [← volume_eq, ← Scheme.Hom.comp_apply, bmap_xmap, ← xmap_bmap,
    Scheme.Hom.comp_apply, volume_eq, ← hε, Vol.bmap]

lemma geoVol_gal [MulSemiringAction (GQp q) k]
    (σ : GQp q) (x : Fiber (X m) k) :
    geoVol (gal _ _ σ x) = (geoVol x).map (gMap _ σ⁻¹) := by
  rw [← geoVol_bmap (gMap _ σ) x, Vol.map_map, ← gMap_mul,
    inv_mul_cancel, gMap_one, Vol.map_id, gal]

lemma geoVol_xmap {n : Lvl} (f : X n ⟶ X m)
    (h : m.val ∣ n.val) (a : (ZMod m)ˣ)
    (hf : f ≫ volume m = volume n ≫ Vol.power h a)
    (x : Fiber (X n) k) :
    geoVol (xmap k f x) = a • (geoVol x).reduce h := by
  apply Vol.ofVol_injective
  rw [← volume_eq, ← Scheme.Hom.comp_apply,
    ← xmap_comp, hf, xmap_comp, Scheme.Hom.comp_apply,
    volume_eq, Vol.xmap_power]

end Fiber

lemma vol_surjective {k : Type} [Field k] [IsAlgClosed k] [Model] :
    Function.Surjective (vol (m := m) (R := k)) := by
  intro ε
  obtain ⟨x,hx⟩ := Fiber.geoVol_surjective ε
  obtain ⟨p,hp⟩ := Fiber.exists_ofPt_mem
    (Z := Fiber.geoVol ⁻¹' {ε}) ⟨x,hx⟩
    (Fiber.geoVol_locallyConstant _).isLocallyClosed
  exact ⟨p, (Fiber.geoVol_ofPt p).symm.trans hp⟩

namespace Vol

instance regularUR {n : ℕ} [NeZero n] (x : Fiber (Sp (Cyclo n)) (UR q)) :
    IsRegularLocalRing ((Fiber (Sp (Cyclo n)) (UR q)).Os x) := by
  rcases dvr_cases (Fiber.snd _ _ x) with h|h
  · let := (fiber_generic x h).toField
    infer_instance
  · obtain ⟨_,_⟩ := fiber_special x q (h.trans (maximalIdeal_UR q))
    infer_instance

end Vol

lemma Fiber.dense_compl_closedPoints {k : Type} [Field k]
    {S : Set (Fiber (X m) k)} (hc : S ⊆ closedPoints _) :
    Dense Sᶜ := by
  intro x
  by_cases hx : x ∈ S
  · have hnm : ¬ IsMax x := by
      rw [← Order.coheight_eq_zero, coheight_closed_fiber _ (hc hx)]
      simp
    obtain ⟨y,hy⟩ := not_isMax_iff.mp hnm
    have s : y ⤳ x := hy.le
    have hn : y ∈ Sᶜ := fun he => hy.ne (s.mem_closed (hc he) (Set.mem_singleton _))
    exact s.mem_closed isClosed_closure (subset_closure hn)
  · exact subset_closure hx

end OAI.NumberTheory.Transcendence.Modularity.LLC
