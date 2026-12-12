module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Pull
public import OAI.NumberTheory.Transcendence.Geo.Spectral.Tower
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity

/-!
# Continuity on valuation spaces

Both `O` and `O/n` cohomology on `over S` commute with directed colimits of
pairs `(K,S)` of a field and a subset.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Set

variable {I : Type} [Preorder I] {K : Type} [Field K]

structure Presentation (I : Type) [Preorder I] (S : Set K) where
  F : I → Type
  [field : ∀ i, Field (F i)]
  subset : ∀ i, Set (F i)
  map : ∀ ⦃i j⦄, i ≤ j → F i →+* F j
  map_subset : ∀ ⦃i j⦄ (h : i ≤ j), MapsTo (map h) (subset i) (subset j)
  ι : ∀ i, F i →+* K
  ι_subset : ∀ i, MapsTo (ι i) (subset i) S
  comm : ∀ ⦃i j⦄ (h : i ≤ j), (ι j).comp (map h) = ι i
  cover : ∀ a : K, ∃ i, a ∈ range (ι i)
  cover_subset : ∀ a ∈ S, ∃ i, a ∈ ι i '' subset i

namespace Presentation

attribute [instance] field

variable {S : Set K} (P : Presentation I S) {i j k : I}

@[simp] theorem ι_map (h : i ≤ j) (a : P.F i) :
    P.ι j (P.map h a) = P.ι i a := DFunLike.congr_fun (P.comm h) a

theorem map_refl (i : I) :
    P.map (le_refl i) = .id _ :=
  RingHom.ext fun a => (P.ι i).injective (P.ι_map _ a)

theorem map_trans (h : i ≤ j) (g : j ≤ k) :
    P.map (h.trans g) = (P.map g).comp (P.map h) :=
  RingHom.ext fun _ => (P.ι k).injective (by simp)

abbrev step (h : i ≤ j) : OverMap (P.subset i) (P.subset j) :=
  .ofHom (P.map h) (P.map_subset h)

abbrev proj (i : I) : OverMap (P.subset i) S :=
  .ofHom (P.ι i) (P.ι_subset i)

@[simp] theorem step_refl (i : I) :
    P.step (le_refl i) = .id _ :=
  OverMap.ext (congrArg Place.ofHom (P.map_refl i))

theorem step_trans (h : i ≤ j) (g : j ≤ k) :
    P.step (h.trans g) = (P.step g).comp (P.step h) := by
  apply OverMap.ext
  simp only [step, OverMap.comp_place, OverMap.ofHom_place, ← Place.ofHom_comp]
  rw [P.map_trans h g]

theorem step_proj (h : i ≤ j) :
    (P.proj j).comp (P.step h) = P.proj i := by
  apply OverMap.ext
  simp [step, proj, ← Place.ofHom_comp, P.comm]

abbrev tower : TopTower I where
  obj i := space (P.subset i)
  tip := space S
  step h := (P.step h).map
  proj i := (P.proj i).map
  step_refl i := congrArg OverMap.map (P.step_refl i)
  step_trans h g := congrArg OverMap.map (P.step_trans h g)
  step_proj h := congrArg OverMap.map (P.step_proj h)

theorem points [Nonempty I] [IsDirectedOrder I]
    (x : ∀ i, space (P.subset i))
    (hx : ∀ ⦃i j⦄ (h : i ≤ j), (P.step h).map (x j) = x i) :
    ∃ y, ∀ i, (P.proj i).map y = x i := by
  have mem {i j} (h : i ≤ j) (a : P.F i) :
      P.map h a ∈ (x j).1.1 ↔ a ∈ (x i).1.1 := by
    rw [← hx h]
    rfl
  let W i := (x i).1.1.toSubring.map (P.ι i)
  have mono : Monotone W := by
    rintro i j h _ ⟨a,ha,rfl⟩
    exact ⟨_,(mem h a).mpr ha,P.ι_map h a⟩
  have mem' {i} (a : P.F i) :
      P.ι i a ∈ ⨆ i, W i ↔ a ∈ (x i).1.1 := by
    rw [Subring.mem_iSup_of_directed mono.directed_le]
    refine ⟨?_, fun ha => ⟨i,a,ha,rfl⟩⟩
    rintro ⟨j,b,hb,e⟩
    obtain ⟨k,h,g⟩ := exists_ge_ge i j
    have : P.map g b = P.map h a := (P.ι k).injective (by simpa)
    rw [← mem h, ← this, mem]
    exact hb
  have hv (a : K) : a ∈ ⨆ i, W i ∨ a⁻¹ ∈ ⨆ i, W i := by
    obtain ⟨i,b,rfl⟩ := P.cover a
    rw [mem', ← map_inv₀, mem']
    exact (x i).1.1.mem_or_inv_mem _
  let v : RZ K := ⟨⟨_,hv⟩⟩
  have hs : v ∈ over S := by
    intro a ha
    obtain ⟨i,b,hb,rfl⟩ := P.cover_subset a ha
    exact (mem' b).mpr ((x i).2 hb)
  exact ⟨⟨v,hs⟩, fun i => Subtype.ext (equiv.injective (SetLike.ext mem'))⟩

theorem isSpectralLimit [Nonempty I] [IsDirectedOrder I] :
    P.tower.IsSpectralLimit where
  obj _ := inferInstanceAs (SpectralSpace (space _))
  tip := inferInstanceAs (SpectralSpace (space S))
  step h := (P.step h).spectral
  proj i := (P.proj i).spectral
  points := P.points
  detect := by
    intro x y h
    refine Topology.IsInducing.subtypeVal.specializes_iff.mp
      (specializes_iff.mpr (fun a ha => ?_))
    obtain ⟨i,b,rfl⟩ := P.cover a
    exact specializes_iff.mp ((h i).map continuous_subtype_val) (x := b) ha

open SiteTower

private theorem continuity_monic [Nonempty I] [IsDirectedOrder I]
    (T : SiteTower.{0,0} I) (h : IsContinuous.{0,0,0,0,0} T)
    {A : ∀ i, AbSh.{0,0} (T.obj i)} {B : AbSh.{0,0} T.tip}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Arrow (A j)) (g : ∀ i, (A i).Arrow B)
    (hf : ∀ {i j} (h : i ≤ j), (f h).base = T.step h)
    (hg : ∀ i, (g i).base = T.proj i)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (inj : ∀ p i, Function.Injective ((g i).app p))
    (surj : ∀ p y, ∃ i x, (g i).app p x = y) (n : ℤ) :
    IsDirectLimit.Add (fun _ _ r => (f r).H n) (fun i => (g i).H n) := by
  refine h.arrow (fun _ _ r => (f r).single 0) (fun i => (g i).single 0)
    hf hg (fun i => congrArg (AbSh.Arrow.single 0) (refl i))
    (fun r s => congrArg (AbSh.Arrow.single 0) (trans r s))
    (fun r => congrArg (AbSh.Arrow.single 0) (comm r))
    0 (fun _ => AbSh.single.isGE _ _) (AbSh.single.isGE _ _) ?_ n
  intro p
  have hs (q : ∀ i, (T.obj i).pt) (hq : ∀ i, (g i).base p = q i)
      (hq' : ∀ {i j} (r : i ≤ j), (f r).base (q j) = q i) :
      Cx.IsHColim (fun _ _ r => ((f r).single 0).appAt (hq' r))
        (fun i => ((g i).single 0).appAt (hq i)) := by
    obtain rfl : q = fun i => (g i).base p := funext fun i => (hq i).symm
    refine Cx.IsEColim.isHColim (fun m => ⟨?_,?_,?_,?_,?_⟩)
    · intro i x
      exact Cx.Hom.congr_f (CxSh.Arrow.congr_appAt (h' := rfl)
        (congrArg (AbSh.Arrow.single 0) (refl i))) x
    · intro i j k r s x
      exact Cx.Hom.congr_f ((CxSh.Arrow.congr_appAt
        (congrArg (AbSh.Arrow.single 0) (trans r s))).trans
          (CxSh.Arrow.appAt_comp ((f r).single 0) ((f s).single 0) (hq' r) (hq' s))) x
    · intro i j r x
      exact Cx.Hom.congr_f ((CxSh.Arrow.appAt_comp ((f r).single 0) ((g j).single 0)
        (hq' r) rfl).symm.trans (CxSh.Arrow.congr_appAt
          (congrArg (AbSh.Arrow.single 0) (comm r)))) x
    · intro z
      obtain ⟨i,x,hx⟩ := surj p (Cx.single.val z)
      by_cases hm : m = 0
      · subst m; exact ⟨i, Cx.single.mk 0 x, Cx.single.ext hx⟩
      · exact ⟨i, 0, (Cx.single.subsingleton hm).elim _ _⟩
    · intro i x y e
      obtain rfl := Cx.single.map_f_injective 0 m _ (inj p i) e
      exact ⟨i,le_rfl,rfl⟩
  exact hs (fun i => T.proj i p) (fun i => by rw [hg])
    (fun r => by rw [hf,T.step_proj_apply])

theorem proj_inj (x : space S) (i : I) :
    Function.Injective ((P.proj i).arrow.app x) := by
  intro a b e
  exact Subtype.ext ((P.ι i).injective (congrArg Subtype.val e))

theorem proj_cover (x : space S) (y : x.1.1) :
    ∃ i a, (P.proj i).arrow.app x a = y := by
  obtain ⟨i,b,hb⟩ := P.cover y
  have h : P.ι i b ∈ x.1.1 := hb.symm ▸ y.2
  exact ⟨i,⟨b,h⟩,Subtype.ext hb⟩

theorem proj_mod_inj (n : ℕ) (x : space S) (i : I) :
    Function.Injective (((P.proj i).arrowMod n).app x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let v := (P.proj i).map x
  obtain ⟨b,rfl⟩ := (structureRing (P.subset i)).mkMod_surjective n v a
  have h : (n : x.1.1) ∣ (P.proj i).lift x b :=
    ((structureRing S).mkMod_eq_zero n x _).mp ha
  apply ((structureRing (P.subset i)).mkMod_eq_zero _ _ _).mpr
  by_cases hn : (n : P.F i) = 0
  · have hn' : (n : x.1.1) = 0 :=
      Subtype.ext (by simpa using congrArg (P.ι i) hn)
    rw [hn',zero_dvd_iff] at h
    obtain rfl : b = 0 := P.proj_inj x i (h.trans (map_zero _).symm)
    exact dvd_zero _
  · apply (natCast_dvd_iff v.1.1 _ hn b).mpr
    change P.ι i _ ∈ x.1.1
    rw [map_div₀, map_natCast]
    exact (natCast_dvd_iff _ _ (by simpa using (map_ne_zero (P.ι i)).mpr hn) _).mp h

theorem proj_mod_cover (n : ℕ) (x : space S) (y : (Omod S n).stalk x) :
    ∃ i a, ((P.proj i).arrowMod n).app x a = y := by
  obtain ⟨z,rfl⟩ := (structureRing S).mkMod_surjective n x y
  obtain ⟨i,a,rfl⟩ := P.proj_cover x z
  exact ⟨i,(structureRing _).mkMod n ((P.proj i).map x) a,rfl⟩

variable [Nonempty I] [IsDirectedOrder I] [Continuity.{0,0,0,0,0}]

theorem continuous (m : ℤ) :
    IsDirectLimit.Add (fun _ _ h => (P.step h).pull m) (fun i => (P.proj i).pull m) :=
  continuity_monic P.tower.siteTower
    (Continuity.continuous P.isSpectralLimit.coherent)
    (A := fun i => O (P.subset i)) (B := O S)
    (fun _ _ h => (P.step h).arrow) (fun i => (P.proj i).arrow)
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp)
    (fun h g => by rw [P.step_trans h g, OverMap.comp_arrow])
    (fun h => by rw [← OverMap.comp_arrow, P.step_proj])
    P.proj_inj P.proj_cover m

theorem continuous_mod (n : ℕ) (m : ℤ) :
    IsDirectLimit.Add (fun _ _ h => (P.step h).pullMod n m) (fun i => (P.proj i).pullMod n m) :=
  continuity_monic P.tower.siteTower
    (Continuity.continuous P.isSpectralLimit.coherent)
    (A := fun i => Omod (P.subset i) n) (B := Omod S n)
    (fun _ _ h => (P.step h).arrowMod n) (fun i => (P.proj i).arrowMod n)
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by simp)
    (fun h g => by rw [P.step_trans h g, OverMap.comp_arrowMod])
    (fun h => by rw [← OverMap.comp_arrowMod, P.step_proj])
    (P.proj_mod_inj n) (P.proj_mod_cover n) m

end Presentation

open OverMap SiteTower

/-- Presentation by increasing subsets. -/
abbrev subsetPresentation [Nonempty I] (A : I → Set K) (S : Set K)
    (ma : Monotone A) (h : ⋃ i, A i = S) :
    Presentation I S where
  F _ := K
  subset := A
  map _ _ _ := RingHom.id K
  map_subset _ _ r := ma r
  ι _ := RingHom.id K
  ι_subset i := h ▸ subset_iUnion A i
  comm _ _ _ := rfl
  cover a := ⟨Classical.ofNonempty,a,rfl⟩
  cover_subset a ha := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.symm ▸ ha)
    exact ⟨i,a,hi,rfl⟩

theorem continuous_subset [Nonempty I] [IsDirectedOrder I] [Continuity.{0,0,0,0,0}]
    (A : I → Set K) (ma : Monotone A) (S : Set K) (h : ⋃ i, A i = S) (m : ℤ) :
    IsDirectLimit.Add (fun _ _ r => (res (ma r)).pull m)
      (fun i => (res (show A i ⊆ S from h ▸ subset_iUnion A i)).pull m) :=
  (subsetPresentation A S ma h).continuous m

section

variable [Nonempty I] {k : Type} [Field k] (f : k →+* K)
  (F : I → Type) [∀ i, Field (F i)] (g : ∀ i, k →+* F i)
  (j : ∀ i, F i →+* K) (hj : ∀ i, (j i).comp (g i) = f)
  (t : ∀ ⦃a b⦄, a ≤ b → F a →+* F b)
  (ht : ∀ ⦃a b⦄ (h : a ≤ b), (j b).comp (t h) = j a)
  (cover : ∀ x, ∃ i, x ∈ range (j i))

include ht hj cover in
/-- Presentation by field extensions over a fixed base. -/
@[implicit_reducible]
def extensionPresentation (A : Set k) : Presentation I (transport f A) where
  F := F
  subset i := transport (g i) A
  map := t
  map_subset := by
    rintro a b h _ ⟨x,hx,rfl⟩
    refine ⟨_,hx,(j b).injective ?_⟩
    exact (DFunLike.congr_fun (hj b) x).trans
      ((DFunLike.congr_fun (hj a) x).symm.trans (DFunLike.congr_fun (ht h) _).symm)
  ι := j
  ι_subset := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨_, hx, (DFunLike.congr_fun (hj i) x).symm⟩
  comm := ht
  cover := cover
  cover_subset := by
    rintro _ ⟨x,hx,rfl⟩
    let i : I := Classical.ofNonempty
    exact ⟨i,_,⟨_,hx,rfl⟩,DFunLike.congr_fun (hj i) x⟩

variable [IsDirectedOrder I] [Continuity.{0,0,0,0,0}]

include ht hj cover

theorem exists_pullMod (A : Set k) (n : ℕ) (m : ℤ)
    (x : (Omod (transport f A) n).H m) :
    ∃ i a, (overHom A (j i) (hj i)).pullMod n m a = x :=
  ((extensionPresentation f F g j hj t ht cover A).continuous_mod n m).surj x

theorem rigid_of_cover (V : ValuationSubring k)
    (n : ℕ) (hn : (n : k) ≠ 0) (h : ∀ i, Rigid (g i) V n) :
    Rigid f V n := by
  refine rigid_of_surjective f V n hn fun m x => ?_
  obtain ⟨i,a,rfl⟩ := exists_pullMod f F g j hj t ht cover V n m x
  obtain ⟨b,rfl⟩ := (h i m).2 a
  let u : OverMap (transported (g i) V) (transported f V) :=
    overHom _ (j i) (hj i)
  have e (z) : u.place.Maps (g i z) (f z) := DFunLike.congr_fun (hj i) z
  exact ⟨b, (u.pullMod_baseMap e n m b).symm⟩

end

end OAI.NumberTheory.Transcendence.RZ
