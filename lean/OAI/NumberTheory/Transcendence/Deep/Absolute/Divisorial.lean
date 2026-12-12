module

public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Units and groupification of divisorial log

If the distinguished open is locally principal, the groupification
sections are exactly the units on that open. We allow zero divisors here.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

/-- Open locally principal in the ambient scheme. -/
def PrincipallyOpen (X : Scheme.{0}) (U : Set X) : Prop :=
  ∀ x : X, ∃ f, X.RegAt x f ∧ ∀ᶠ y in 𝓝 x, y ∈ U ↔ IsUnit (f y)

namespace PrincipallyOpen

variable {U V : Set X} {x : X} {a b : X.Raw}

lemma univ (X : Scheme.{0}) : PrincipallyOpen X Set.univ :=
  fun x => ⟨1, by simp, by simp⟩

lemma inter (h : PrincipallyOpen X U) (h' : PrincipallyOpen X V) :
    PrincipallyOpen X (U ∩ V) := by
  intro x
  obtain ⟨f,hf,e⟩ := h x
  obtain ⟨g,hg,d⟩ := h' x
  exact ⟨f*g, hf.mul hg, (e.and d).mono fun _ k =>
    (and_congr k.1 k.2).trans IsUnit.mul_iff.symm⟩

lemma iInter {ι : Type*} [Finite ι] {W : ι → Set X} (h : ∀ i, PrincipallyOpen X (W i)) :
    PrincipallyOpen X (⋂ i, W i) := by
  classical
  have key (s : Finset ι) : PrincipallyOpen X (⋂ i ∈ s, W i) := by
    induction s using Finset.induction_on with
    | empty => simpa using univ X
    | insert i s _ ih => rw [Finset.set_biInter_insert]; exact inter (h i) ih
  let := Fintype.ofFinite ι
  simpa using key Finset.univ

lemma preimage (h : PrincipallyOpen X U) (f : Y ⟶ X) : PrincipallyOpen Y (f ⁻¹' U) := by
  intro y
  obtain ⟨g,hg,d⟩ := h (f y)
  exact ⟨_, hg.map f y, ((f.continuous.tendsto y).eventually d).mono fun _ k =>
    k.trans (f.isUnit_rawMap ..).symm⟩

lemma isOpen (h : PrincipallyOpen X U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨f,hf,e⟩ := h x
  exact (e.and (hf.eventually_isUnit (e.self_of_nhds.mp hx))).mono fun _ k => k.1.mpr k.2

lemma basic (h : PrincipallyOpen X U) {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (W : X.Opens) (f : Γ(X, W)), IsAffineOpen W ∧ x ∈ W ∧
      (∀ y ∈ W, P y) ∧ (∀ y ∈ W, y ∈ U ↔ y ∈ X.basicOpen f) := by
  obtain ⟨a, ha, e⟩ := h x
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, hs⟩ :=
    X.isBasis_affineOpens.mem_nhds_iff.mp ((ha.eventually.and e).and hp)
  have ha : X.RegOn W a := fun _ hy => (hs hy).1.1
  exact ⟨W, ha.sectionOf, hW, hx, fun _ hy => (hs hy).2, fun y hy => by
    rw [(hs hy).1.2, X.mem_basicOpen _ y hy]
    exact (ha.germOs_sectionOf y hy) ▸ Iff.rfl⟩

lemma germ_basic {W : X.Opens} (f : Γ(X, W)) (hx : x ∈ X.basicOpen f) (a : Γ(X, W)) :
    X.germOs _ x hx (algebraMap _ _ a) = X.germOs W x (X.basicOpen_le f hx) a :=
  X.germOs_res (homOfLE (X.basicOpen_le f)) x hx a

lemma clear_eq (h : PrincipallyOpen X U) (ha : X.RegAt x a) (hb : X.RegAt x b)
    (he : ∀ᶠ y in 𝓝 x, y ∈ U → a y = b y) :
    ∃ d, X.RegAt x d ∧ (∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (d y)) ∧ d x * a x = d x * b x := by
  obtain ⟨W, f, hW, hx, hp, hw⟩ := h.basic ((ha.eventually.and hb.eventually).and he)
  have h₁ : X.RegOn W a := fun y hy => (hp y hy).1.1
  have h₂ : X.RegOn W b := fun y hy => (hp y hy).1.2
  have := hW.isLocalization_basicOpen f
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Γ(X, X.basicOpen f))
    (a := h₁.sectionOf) (b := h₂.sectionOf) f (X.germOs_ext (fun y hy => by
      have hy' := X.basicOpen_le f hy
      rw [germ_basic, germ_basic, h₁.germOs_sectionOf, h₂.germOs_sectionOf]
      exact (hp y hy').2 ((hw y hy').mpr hy)))
  refine ⟨_, X.regOn_rawOf W (f ^ n) x hx,
    (W.2.eventually_mem hx).mono (fun y hy hu => ?_), ?_⟩
  · rw [X.rawOf_apply _ hy, map_pow]
    exact ((X.mem_basicOpen f y hy).mp ((hw y hy).mp hu)).pow _
  · rw [X.rawOf_apply _ hx, ← h₁.germOs_sectionOf x hx, ← h₂.germOs_sectionOf x hx,
      ← map_mul, ← map_mul, hn]

lemma clear (h : PrincipallyOpen X U) (x : X)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ U → X.RegAt y a) :
    ∃ b d, X.RegAt x b ∧ X.RegAt x d ∧
      ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (d y) ∧ a y * d y = b y := by
  obtain ⟨W, f, hW, hx, hp, hw⟩ := h.basic ha
  have h₁ : X.RegOn (X.basicOpen f) a := fun y hy =>
    hp y (X.basicOpen_le f hy) ((hw y (X.basicOpen_le f hy)).mpr hy)
  have := hW.isLocalization_basicOpen f
  obtain ⟨n, b, he⟩ := IsLocalization.Away.surj f h₁.sectionOf
  refine ⟨_, _, X.regOn_rawOf W b x hx, X.regOn_rawOf W (f ^ n) x hx,
    (W.2.eventually_mem hx).mono (fun y hy hu => ?_)⟩
  have hy' := (hw y hy).mp hu
  rw [X.rawOf_apply _ hy, X.rawOf_apply _ hy]
  constructor
  · rw [map_pow]
    exact ((X.mem_basicOpen f y hy).mp hy').pow _
  · rw [← germ_basic f hy', ← germ_basic f hy' b,
      ← h₁.germOs_sectionOf y hy', map_pow (algebraMap _ _), ← map_mul, he]

end PrincipallyOpen

lemma Sheets.RegAt.group_div {X : Type} [TopologicalSpace X] {A : X → Type*}
    [∀ x, Group (A x)] {a : TopSheets A} [a.HasMul]
    {x : X} {s t : ∀ x, A x} (hs : a.RegAt x s) (ht : a.RegAt x t) :
    a.RegAt x (s / t) :=
  (show a.Map₂ a a (fun _ => (· / ·)) from fun _ _ _ hu hv => hu.group_div hv).regAt hs ht

namespace LogSch

variable (L : LogSch)

/-- Unit value of a groupification element at a trivial-log point. -/
def gValue {x : L.X} (hx : L.TrivialAt x) : L.log.G x →* (L.X.Os x)ˣ :=
  (L.log.stalk x).gToUnits (RingHom.id _) hx

lemma gValue_ι {x : L.X} (hx : L.TrivialAt x) (m) :
    (L.gValue hx (L.log.ι x m)).val = L.α x m :=
  congrArg Units.val ((L.log.stalk x).gToUnits_ι (RingHom.id _) hx m)

lemma gValue_injective {x : L.X} (hx : L.TrivialAt x) : Function.Injective (L.gValue hx) :=
  (L.log.stalk x).gToUnits_injective _ _ (fun m _ => (L.isLog x).inj (hx m))

lemma gValue_map {K L : LogSch} (f : K ⟶ L) {y : K.X} (hy : K.TrivialAt y) (z) :
    (K.gValue hy (f.log.gMap y z)).val =
      f.hom.mapOs y (L.gValue (f.trivialAt hy) z).val :=
  congrArg Units.val <|
    (L.log.stalk (f.hom y)).gToUnits_natural (RingHom.id _) (f.trivialAt hy)
      (f.log.stalk y) (RingHom.id _) (f.hom.mapOs y) hy (fun _ => rfl) z

end LogSch

namespace PrincipallyOpen

open LogSch

abbrev D := LogSch.divisorial

variable {U : Set X} {x : X}

lemma eq_of_eqOn (h : PrincipallyOpen X U) {z z' : (D X U).log.GRaw}
    (hz : (D X U).log.gSheets.RegAt x z) (hz' : (D X U).log.gSheets.RegAt x z')
    (he : ∀ᶠ y in 𝓝 x, y ∈ U → z y = z' y) :
    z x = z' x := by
  let L := D X U
  obtain ⟨s, t, e⟩ := (L.log.stalk x).ι_surj (z x / z' x)
  obtain ⟨a, ha, rfl⟩ := L.log.exists_regAt s
  obtain ⟨b, hb, rfl⟩ := L.log.exists_regAt t
  obtain ⟨d, hd, hu, hd'⟩ := h.clear_eq (X.regAt_𝒪.mp (PrelogSh.raw_regAt ha))
    (X.regAt_𝒪.mp (PrelogSh.raw_regAt hb)) (by
      filter_upwards [he, (hz.group_div hz').eventuallyEq
        ((L.log.good_ι.regAt ha).group_div (L.log.good_ι.regAt hb)) e] with y hy ey hu
      have ht := trivialAt_divisorial X hu
      change z y / z' y = _ / _ at ey
      rw [div_eq_one.mpr (hy hu)] at ey
      exact (L.gValue_ι ht (a y)).symm.trans ((congrArg (fun z => (L.gValue ht z).val) (div_eq_one.mp ey.symm)).trans
        (L.gValue_ι ht (b y))))
  rw [← div_eq_one, e, div_eq_one, Prelog.ι_eq]
  exact ⟨⟨d x, (mem_divisorialSub X U hd).mpr hu⟩, Subtype.ext hd'⟩

lemma exists_local (h : PrincipallyOpen X U) (a : X.Raw)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ U → X.RegAt y a ∧ IsUnit (a y)) :
    ∃ z : (D X U).log.GRaw, (D X U).log.gSheets.RegAt x z ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
        ((D X U).gValue (trivialAt_divisorial X hy) (z y)).val = a y := by
  let L := D X U
  obtain ⟨b, d, hb, hd, he⟩ := h.clear x (ha.mono fun _ hy hu => (hy hu).1)
  obtain ⟨m, hm, em⟩ := L.log.exists_regAt (x := x) ⟨_, (mem_divisorialSub X U hb).mpr (by
    filter_upwards [ha, he] with y hay hey hu
    rw [← (hey hu).2]
    exact (hay hu).2.mul (hey hu).1)⟩
  obtain ⟨n, hn, en⟩ := L.log.exists_regAt (x := x) ⟨_, (mem_divisorialSub X U hd).mpr
    (he.mono fun _ hy hu => (hy hu).1)⟩
  refine ⟨_, (L.log.good_ι.regAt hm).group_div (L.log.good_ι.regAt hn), ?_⟩
  filter_upwards [he, (X.regAt_𝒪.mp (PrelogSh.raw_regAt hm)).eventuallyEq hb
    (congrArg (L.α x) em), (X.regAt_𝒪.mp (PrelogSh.raw_regAt hn)).eventuallyEq hd
      (congrArg (L.α x) en)] with y hey ey fy hy
  let ht : L.TrivialAt y := trivialAt_divisorial X hy
  have hm' := (L.gValue_ι ht (m y)).trans ey
  have hn' := (L.gValue_ι ht (n y)).trans fy
  change (L.gValue ht (_ / _)).val = _
  rw [map_div]
  apply (L.gValue ht (L.log.ι y (n y))).isUnit.mul_left_inj.mp
  rw [← Units.val_mul, div_mul_cancel, hm', hn', (hey hy).2]

lemma exists_global (h : PrincipallyOpen X U) (a : X.Raw)
    (ha : X.RegOn U a) (hu : ∀ y ∈ U, IsUnit (a y)) :
    ∃ z : (D X U).log.GRaw, (D X U).log.gGlobal z ∧
      ∀ y (hy : y ∈ U), ((D X U).gValue (trivialAt_divisorial X hy) (z y)).val = a y := by
  choose z hz he using fun x => h.exists_local (x := x) a
    (Eventually.of_forall fun y hy => ⟨ha y hy, hu y hy⟩)
  refine ⟨fun x => z x x, Sheets.global_iff_regAt.mpr (fun x => (hz x).congr ?_),
    fun x => (he x).self_of_nhds⟩
  filter_upwards [(hz x).eventually, eventually_eventually_nhds.mpr (he x)] with y hy hey
  apply h.eq_of_eqOn hy (hz y)
  filter_upwards [hey, he y] with w hx hy hw
  exact (D X U).gValue_injective (trivialAt_divisorial X hw)
    (Units.ext ((hx hw).trans (hy hw).symm))

lemma unique_global (h : PrincipallyOpen X U) {z z' : (D X U).log.GRaw}
    (hz : (D X U).log.gGlobal z) (hz' : (D X U).log.gGlobal z')
    (he : ∀ y (hy : y ∈ U),
      (D X U).gValue (trivialAt_divisorial X hy) (z y) =
        (D X U).gValue (trivialAt_divisorial X hy) (z' y)) :
    z = z' :=
  funext fun x => h.eq_of_eqOn (Sheets.global_iff_regAt.mp hz x)
    (Sheets.global_iff_regAt.mp hz' x)
    (Eventually.of_forall fun y hy => (D X U).gValue_injective _ (he y hy))

variable (j : LogSch.units Y ⟶ D X U) [IsOpenImmersion j.hom]

/-- Extend a unit across an open immersion. -/
lemma extend_unit (h : PrincipallyOpen X U) (hr : Set.range j.hom = U)
    (u : ∀ y : Y, (Y.Os y)ˣ)
    (hu : Y.RegOn Set.univ (fun y => (u y).val)) :
    ∃ z : (D X U).log.GRaw, (D X U).log.gGlobal z ∧
      j.log.gRawMap z = (LogSch.units Y).log.rawι u := by
  obtain ⟨a, ha⟩ := j.hom.rawMap_surjective (fun y => (u y).val)
  have ha' := (j.hom.regOn_rawMap_iff Set.univ a).mp (ha.symm ▸ hu)
  rw [Set.image_univ, hr] at ha'
  obtain ⟨z, hz, he⟩ := h.exists_global a ha' (by
    rw [← hr]
    rintro _ ⟨y, rfl⟩
    rw [← j.hom.isUnit_rawMap, ha]
    exact (u y).isUnit)
  exact ⟨z, hz, funext fun y => (LogSch.units Y).gValue_injective
    (trivialAt_units Y y) (Units.ext <| by
      rw [PrelogSh.Map.gRawMap_apply, gValue_map, he _ (Set.ext_iff.mp hr _ |>.mp ⟨y, rfl⟩)]
      exact (congrFun ha y).trans ((LogSch.units Y).gValue_ι (trivialAt_units Y y) (u y)).symm)⟩

lemma unique_extend (h : PrincipallyOpen X U) (hr : Set.range j.hom = U)
    {z z' : (D X U).log.GRaw} (hz : (D X U).log.gGlobal z) (hz' : (D X U).log.gGlobal z')
    (he : j.log.gRawMap z = j.log.gRawMap z') :
    z = z' := by
  refine h.unique_global hz hz' (fun x hx => Units.ext ?_)
  obtain ⟨y, rfl⟩ := (Set.ext_iff.mp hr x).mpr hx
  apply (j.hom.bijective_mapOs y).injective
  rw [← gValue_map j (trivialAt_units Y y), ← gValue_map j (trivialAt_units Y y)]
  exact congrArg (fun s => ((LogSch.units Y).gValue (trivialAt_units Y y) s).val) (congrFun he y)

end PrincipallyOpen

end OAI.NumberTheory.Transcendence
