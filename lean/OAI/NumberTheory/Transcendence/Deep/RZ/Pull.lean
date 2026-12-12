module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Rigidity
public import OAI.NumberTheory.Transcendence.Deep.RZ.Place

/-!
# Functoriality of RZ cohomology

For fields `K` and subsets `S`, we consider the Riemann–Zariski space
`over S` with its structure sheaf `O`. An `OverMap S T` is a place whose
pullback sends valuations over `T` to valuations over `S`. This determines
a canonical map on cohomology, both for `O` and `O/n`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Set

variable {K L M N : Type} [Field K] [Field L] [Field M] [Field N]
  {S : Set K} {T : Set L} {U : Set M}

abbrev space (S : Set K) : Type := ↥(over S)

abbrev site (S : Set K) := TopSite (space S)

abbrev structureRing (S : Set K) : RingSh (site S) := sheaf (incl (over S))

abbrev O (S : Set K) : AbSh (site S) := (structureRing S).toAbSh

abbrev Omod (S : Set K) (n : ℕ) : AbSh (site S) := ((structureRing S).mod n).toAbSh

/-- We carry the induced point and stalk maps as fields to facilitate rewriting. -/
structure OverMap (S : Set K) (T : Set L) where
  place : Place K L
  map : C(space T, space S)
  point (x) : (map x).1 = place.rz x.1
  lift (x) : (map x).1.1 →+* x.1.1
  maps (x) (a : (map x).1.1) : place.Maps a (lift x a)

namespace OverMap

theorem ext {f g : OverMap S T} (h : f.place = g.place) : f = g := by
  rcases f with ⟨p,m,e,l,b⟩
  rcases g with ⟨q,m',e',l',b'⟩
  change p = q at h
  subst q
  obtain rfl : m = m' := ContinuousMap.ext fun x => Subtype.ext ((e x).trans (e' x).symm)
  obtain rfl : l = l' := funext fun x => RingHom.ext fun a =>
    Subtype.ext ((b x a).unique (b' x a))
  rfl

abbrev geom (f : OverMap S T) : Geom (site T) (site S) :=
  TopSite.map f.map

theorem spectral (f : OverMap S T) : IsSpectralMap f.geom := by
  apply Spectral.isSpectralMap_of_comp (show Topology.IsInducing
    (Subtype.val : space S → RZ K) from .subtypeVal)
  rw [show Subtype.val ∘ f.geom = f.place.rz ∘ Subtype.val from funext f.point]
  exact f.place.comap_isSpectralMap.comp (isPatchClosed_over T).isSpectralMap

@[implicit_reducible]
def id (S : Set K) : OverMap S S where
  place := .id K
  map := .id _
  point _ := by rw [Place.id, Place.rz_ofHom, restrict_id]; rfl
  lift _ := RingHom.id _
  maps _ _ := rfl

@[implicit_reducible]
def comp (g : OverMap T U) (f : OverMap S T) : OverMap S U where
  place := g.place.comp f.place
  map := f.map.comp g.map
  point x := by simp [Place.rz_comp, f.point, g.point]
  lift x := (g.lift x).comp (f.lift _)
  maps _ _ := (f.maps _ _).trans (g.maps _ _)

@[simp] theorem id_place (S : Set K) : (id S).place = .id K := rfl

@[simp] theorem comp_place (g : OverMap T U) (f : OverMap S T) :
    (g.comp f).place = g.place.comp f.place := rfl

@[simp] theorem id_comp (f : OverMap S T) : (id T).comp f = f :=
  ext (Place.id_comp _)

@[simp] theorem comp_id (f : OverMap S T) : f.comp (id S) = f :=
  ext (Place.comp_id _)

theorem comp_assoc {W : Set N} (h : OverMap U W) (g : OverMap T U) (f : OverMap S T) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext (Place.comp_assoc ..)

@[implicit_reducible]
def ofPlace (p : Place K L) (h : MapsTo p.rz (over T) (over S)) :
    OverMap S T where
  place := p
  map := ⟨MapsTo.restrict p.rz _ _ h, (p.rz.continuous.comp continuous_subtype_val).subtype_mk _⟩
  point _ := rfl
  lift _ := p.hom le_rfl
  maps _ _ := p.maps_hom _ _

@[simp] theorem ofPlace_place (p : Place K L) (h : MapsTo p.rz (over T) (over S)) :
    (ofPlace p h).place = p := rfl

def ofMaps (p : Place K L) (h : ∀ x ∈ S, ∃ y ∈ T, p.Maps x y) : OverMap S T :=
  ofPlace p (by
    intro w hw x hx
    obtain ⟨y, hy, e⟩ := h x hx
    exact (e.mem_comap _).mpr (hw hy))

@[simp] theorem ofMaps_place (p : Place K L) (h : ∀ x ∈ S, ∃ y ∈ T, p.Maps x y) :
    (ofMaps p h).place = p := rfl

@[implicit_reducible]
def ofHom (g : K →+* L) (h : MapsTo g S T) : OverMap S T where
  place := .ofHom g
  map := RZ.map g h
  point _ := by rw [Place.rz_ofHom]; rfl
  lift _ := valuationMap g le_rfl
  maps _ _ := rfl

@[simp] theorem ofHom_place (g : K →+* L) (h : MapsTo g S T) :
    (ofHom g h).place = .ofHom g := rfl

section
variable {S' : Set K}

@[implicit_reducible]
def restriction (h : over S' ⊆ over S) : OverMap S S' where
  place := .id K
  map := ⟨inclusion h, continuous_inclusion _⟩
  point _ := by rw [Place.id, Place.rz_ofHom, restrict_id]; rfl
  lift _ := RingHom.id _
  maps _ _ := rfl

abbrev res (h : S ⊆ S') : OverMap S S' :=
  restriction (over_anti h)

@[simp] theorem restriction_place (h : over S' ⊆ over S) :
    (restriction h).place = .id K := rfl

@[simp] theorem res_place (h : S ⊆ S') :
    (res h).place = .id K := rfl

end

/-- The map of structure sheaves. -/
def ringMap (f : OverMap S T) :
    RingSh.Map f.geom (structureRing S) (structureRing T) where
  stalk := f.lift
  good := Sheets.map_pull_iff.mpr fun y _ h =>
    (regAt_iff _).mpr <|
      ((f.map.continuous.tendsto y).eventually ((regAt_iff _).mp h)).mono
        fun z e => (f.maps z _).unique (e.symm ▸ f.maps y _)

@[implicit_reducible]
def arrow (f : OverMap S T) : (O S).Arrow (O T) where
  base := f.geom
  app x := (f.lift x).toAddMonoidHom
  map := f.ringMap.good

@[implicit_reducible]
def arrowMod (f : OverMap S T) (n : ℕ) :
    (Omod S n).Arrow (Omod T n) where
  base := f.geom
  app x := ((f.ringMap.mapModNat n).stalk x).toAddMonoidHom
  map := (f.ringMap.mapModNat n).good

@[simp] theorem arrowMod_mk (f : OverMap S T) (n : ℕ) (x : space T) (a : (f.map x).1.1) :
    (f.arrowMod n).app x ((structureRing S).mkMod n (f.map x) a) =
      (structureRing T).mkMod n x (f.lift x a) := rfl

attribute [local implicit_reducible] Geom.id Geom.comp Sh.const

@[simp] theorem id_arrow (S : Set K) : (id S).arrow = .id _ :=
  AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) (fun _ => .refl _)

theorem comp_arrow (g : OverMap T U) (f : OverMap S T) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) (fun _ => .refl _)

@[simp] theorem id_arrowMod (S : Set K) (n : ℕ) : (id S).arrowMod n = .id _ := by
  refine AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
    (fun x => heq_of_eq (AddMonoidHom.ext fun a => ?_))
  obtain ⟨a,rfl⟩ := (structureRing S).mkMod_surjective n x a
  rfl

theorem comp_arrowMod (g : OverMap T U) (f : OverMap S T) (n : ℕ) :
    (g.comp f).arrowMod n = (g.arrowMod n).comp (f.arrowMod n) := by
  refine AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl)
    (fun x => heq_of_eq (AddMonoidHom.ext fun a => ?_))
  obtain ⟨a,rfl⟩ := (structureRing S).mkMod_surjective n (f.map (g.map x)) a
  rfl

theorem restriction_arrowMod_app {S' : Set K} (h : over S' ⊆ over S) (n : ℕ) (x : space S') :
    ((restriction h).arrowMod n).app x = .id _ := by
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨a,rfl⟩ := (structureRing S').mkMod_surjective n x a
  rfl

/-- Pullback on `O` cohomology. -/
def pull (f : OverMap S T) (i : ℤ) :
    (O S).H i →+ (O T).H i := f.arrow.H i

/-- Pullback on `O/n` cohomology. -/
def pullMod (f : OverMap S T) (n : ℕ) (i : ℤ) :
    (Omod S n).H i →+ (Omod T n).H i := (f.arrowMod n).H i

@[simp] theorem id_pull (S : Set K) (i : ℤ) :
    (id S).pull i = .id _ := by simp [pull]

@[simp] theorem id_pullMod (S : Set K) (n : ℕ) (i : ℤ) :
    (id S).pullMod n i = .id _ := by simp [pullMod]

theorem comp_pull (g : OverMap T U) (f : OverMap S T) (i : ℤ) :
    (g.comp f).pull i = (g.pull i).comp (f.pull i) := by
  rw [pull, comp_arrow, AbSh.Arrow.comp_H]; rfl

theorem comp_pullMod (g : OverMap T U) (f : OverMap S T) (n : ℕ) (i : ℤ) :
    (g.comp f).pullMod n i = (g.pullMod n i).comp (f.pullMod n i) := by
  rw [pullMod, comp_arrowMod, AbSh.Arrow.comp_H]; rfl

@[simp] theorem pull_pull (g : OverMap T U) (f : OverMap S T) (i : ℤ) (x) :
    g.pull i (f.pull i x) = (g.comp f).pull i x := by
  rw [comp_pull, AddMonoidHom.comp_apply]

@[simp] theorem pullMod_pullMod (g : OverMap T U) (f : OverMap S T)
    (n : ℕ) (i : ℤ) (x) :
    g.pullMod n i (f.pullMod n i x) = (g.comp f).pullMod n i x := by
  rw [comp_pullMod, AddMonoidHom.comp_apply]

theorem pull_hZero (f : OverMap S T) (s : (O S).Sections) :
    f.pull 0 ((O S).hZero s) = (O T).hZero (f.ringMap.sections s) :=
  f.arrow.H_hZero s

theorem pullMod_hZero (f : OverMap S T) (n : ℕ) (s : (Omod S n).Sections) :
    f.pullMod n 0 ((Omod S n).hZero s) =
      (Omod T n).hZero ((f.ringMap.mapModNat n).sections s) :=
  (f.arrowMod n).H_hZero s

end OverMap

/-- Identify `H⁰(O)` with the integral closure. -/
def regularEquiv (S : Set K) : regular (over S) ≃+ (O S).H 0 :=
  (AddEquiv.ofBijective (sectionsOn (over S)) (sectionsOn_bijective _)).trans (O S).hZero

theorem OverMap.pull_regularEquiv (f : OverMap S T)
    (a : regular (over S)) (b : regular (over T)) (h : f.place.Maps a b) :
    f.pull 0 (regularEquiv S a) = regularEquiv T b := by
  refine (f.pull_hZero (sectionsOn (over S) a)).trans (congrArg (O T).hZero ?_)
  exact Sheets.Hom.ext (funext fun x => funext fun _ =>
    Subtype.ext ((f.maps x _).unique h))

variable {k : Type} [Field k] {f : k →+* K} {g : k →+* L}

/-- Image of a subset under a field hom. -/
abbrev transport (f : k →+* K) (A : Set k) : Set K := f '' A

abbrev transported (f : k →+* K) (V : ValuationSubring k) :=
  transport f (V : Set k)

/-- The rigidity property for a particular `f`, base valuation `V` and modulus. -/
def Rigid (f : k →+* K) (V : ValuationSubring k) (n : ℕ) : Prop :=
  (baseMap f V n).Qiso

theorem rigid_iff (f : k →+* K) (V : ValuationSubring k) (n : ℕ) :
    Rigid f V n ↔
      (Omod (transported f V) n).Acyclic ∧ Function.Bijective (baseMod f V n) :=
  qiso_baseMap_iff f V n

namespace OverMap

/-- Extend an embedding over the base. -/
abbrev overHom (A : Set k) (j : K →+* L) (h : j.comp f = g) :
    OverMap (transport f A) (transport g A) :=
  ofHom j (by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha,DFunLike.congr_fun h.symm a⟩)

@[simp] theorem overHom_place (A : Set k) (j : K →+* L) (h : j.comp f = g) :
    (overHom A j h).place = .ofHom j := rfl

/-- Extend an arbitrary place over the base. -/
def overPlace (A : Set k) (p : Place K L) (h : ∀ a, p.Maps (f a) (g a)) :
    OverMap (transport f A) (transport g A) :=
  ofMaps p (by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_, ⟨a,ha,rfl⟩, h a⟩)

@[simp] theorem overPlace_place (A : Set k) (p : Place K L)
    (h : ∀ a, p.Maps (f a) (g a)) :
    (overPlace A p h).place = p := rfl

variable {V : ValuationSubring k}
  (u : OverMap (transported f V) (transported g V))
  (h : ∀ a, u.place.Maps (f a) (g a))

include h

theorem sections_base (a : V) :
    u.ringMap.sections (base f V a) = base g V a :=
  Sheets.Hom.ext (funext fun _ => funext fun _ =>
    Subtype.ext ((u.maps _ _).unique (h a)))

theorem sections_baseMod (n : ℕ) (a) :
    (u.ringMap.mapModNat n).sections (baseMod f V n a) = baseMod g V n a := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [baseMod_mk, baseMod_mk, ← u.sections_base h]
  rfl

theorem baseMap_natural (n : ℕ) :
    ((u.arrowMod n).single 0).rg.comp (baseMap f V n) = baseMap g V n := by
  rw [baseMap, AbSh.Arrow.fromSections, baseMap]
  congr 1
  exact AddMonoidHom.ext fun a => u.sections_baseMod h n a

end OverMap

theorem baseMap_injective (f : k →+* K) (V : ValuationSubring k)
    (n : ℕ) (hn : (n : k) ≠ 0) (i : ℤ) :
    Function.Injective ((baseMap f V n).H i) := by
  by_cases hi : i = 0
  · subst i
    rw [baseMap]
    intro x y h
    obtain ⟨a,rfl⟩ := (Cx.single.HEquiv _ _).symm.surjective x
    obtain ⟨b,rfl⟩ := (Cx.single.HEquiv _ _).symm.surjective y
    rw [AbSh.fromSections_H, AbSh.fromSections_H] at h
    exact congrArg _ (baseMod_injective f V n hn
      (((Omod (transported f V) n).sectionEquiv 0).injective h))
  · have := Cx.single.subsingleton (A := V ⧸ Ideal.span {(n : V)}) hi
    exact fun _ _ _ => Subsingleton.elim _ _

theorem rigid_of_surjective (f : k →+* K) (V : ValuationSubring k)
    (n : ℕ) (hn : (n : k) ≠ 0)
    (hs : ∀ i, Function.Surjective ((baseMap f V n).H i)) :
    Rigid f V n :=
  fun i => ⟨baseMap_injective _ _ _ hn i, hs i⟩

theorem OverMap.pullMod_baseMap {V : ValuationSubring k}
    (u : OverMap (transported f V) (transported g V))
    (h : ∀ a, u.place.Maps (f a) (g a))
    (n : ℕ) (i : ℤ) (a) :
    u.pullMod n i ((baseMap f V n).H i a) = (baseMap g V n).H i a := by
  rw [← u.baseMap_natural h, Cx.Hom.comp_H]
  rfl

theorem OverMap.rigid_of_surjective {V : ValuationSubring k}
    (u : OverMap (transported f V) (transported g V))
    (h : ∀ a, u.place.Maps (f a) (g a)) {n : ℕ} (hn : (n : k) ≠ 0)
    (hf : Rigid f V n)
    (hs : ∀ i, Function.Surjective (u.pullMod n i)) :
    Rigid g V n := by
  refine RZ.rigid_of_surjective g V n hn fun i x => ?_
  obtain ⟨y, rfl⟩ := hs i x
  obtain ⟨a, rfl⟩ := (hf i).2 y
  exact ⟨a, (u.pullMod_baseMap h n i a).symm⟩

end OAI.NumberTheory.Transcendence.RZ
