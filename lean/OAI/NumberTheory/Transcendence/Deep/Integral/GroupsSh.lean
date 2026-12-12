module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Groups
public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-!
# Groupification of log structures (sheaves)

`P.gSheets`: sheaf of groupifications of `P : PrelogSh A`. Explicit quotient.
`P.gAb`: additive version of the same. `A.unitsAb` for units in a ring
sheaf. `invUnits`: the sheaf pre-log of all elements mapping to units.

`P.gGlobal : P.GRaw → Prop` tests being a global section; APIs favor raw
sections with this hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets

/-! Multiplicative groups -/

variable {G : X.pt → Type*} {g : Sheets G}
variable {U : X.Obj}

lemma Good.group_inv [∀ p, Group (G p)] [g.HasMul] {s : X.Fam G U}
    (hs : g.Good s) : g.Good s⁻¹ := by
  refine g.locality fun p x => ?_
  obtain ⟨V,y,i,rfl,t,ht,h⟩ := g.exists_good_over x (s p x)⁻¹
  obtain ⟨W,z,j,rfl,e⟩ := g.local_eq (ht.mul (hs.res i)) (g.good_one V) y
    (by change t p y * _ = 1; rw [h]; exact inv_mul_cancel _)
  refine ⟨W,z,j ≫ i,X.map_comp ..,(ht.res j).congr fun q w => ?_⟩
  rw [X.map_comp]
  exact eq_inv_of_mul_eq_one_left (e q w)

lemma Good.group_div [∀ p, Group (G p)] [g.HasMul] {s t : X.Fam G U}
    (hs : g.Good s) (ht : g.Good t) : g.Good (s / t) := by
  rw [div_eq_mul_inv]
  exact hs.mul ht.group_inv

lemma Global.group_inv [∀ p, Group (G p)] [g.HasMul] {s : ∀ p, G p} (hs : g.Global s) :
    g.Global s⁻¹ :=
  fun _ => (hs _).group_inv

lemma Global.group_div [∀ p, Group (G p)] [g.HasMul] {s t : ∀ p, G p}
    (hs : g.Global s) (ht : g.Global t) : g.Global (s / t) :=
  fun _ => (hs _).group_div (ht _)

/-- Additive version of a multiplicative group sheaf. -/
@[implicit_reducible]
def asAdd [∀ p, CommGroup (G p)] (g : Sheets G) [gm : g.HasMul] : AbSh X where
  stalk p := AddCommGrpCat.of (_root_.Additive (G p))
  sheets := g
  additive := {
    zero := gm.one
    add := gm.mul
    neg := fun _ _ h => Good.group_inv (G := G) h }

end Sheets

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

/-! ## Unit sheaves -/

namespace RingSh

/-- The sheaf of units, additively. -/
@[implicit_reducible]
def unitsAb (A : RingSh X) : AbSh X :=
  Sheets.asAdd (G := fun p => (A p)ˣ) (PrelogSh.units A).sheets

def Map.unitsAb (a : RingSh.Map f A B) : (f.pullAb A.unitsAb).Hom B.unitsAb where
  app p := (MonoidHom.toAdditive (Units.map (a p)) : Additive (A (f p))ˣ →+ Additive (B p)ˣ)
  map := (PrelogSh.unitsMap a).good

@[simp] lemma Map.unitsAb_app (a : RingSh.Map f A B) (p : Y.pt) :
    a.unitsAb.app p = MonoidHom.toAdditive (Units.map (a p)) := rfl

variable (A)

/-- Criterion for being a section of the units sheaf. -/
lemma unitsAb_good {U : X.Obj} (s : X.Fam (fun p => Additive (A p)ˣ) U) :
    A.unitsAb.sheets.Good s ↔ A.Good (fun p x => (s p x).toMul.val) := Iff.rfl

variable {D : X.pt → Type*} (d : Sheets D)

/-- On sections, units of the ring of sections. -/
def unitsAbOver : Additive (A.Over d)ˣ ≃+ d.Hom A.unitsAb.sheets where
  toFun u := {
    app p x := .ofMul (Units.map (A.eval d p x) u.toMul)
    map := u.toMul.val.map }
  invFun s := .ofMul {
    val := ⟨fun p x => (Additive.toMul (s p x)).val, s.map⟩
    inv := ⟨fun p x => (Additive.toMul ((-s) p x)).val, (-s).map⟩
    val_inv := Sheets.Hom.ext (funext fun p => funext fun x => (Additive.toMul (s p x)).val_inv)
    inv_val := Sheets.Hom.ext (funext fun p => funext fun x => (Additive.toMul (s p x)).inv_val) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma unitsAbOver_app (u : Additive (A.Over d)ˣ) (p : X.pt) (x : D p) :
    A.unitsAbOver d u p x = Additive.ofMul (Units.map (A.eval d p x) u.toMul) := rfl

end RingSh

/-! ## Full inverse-units log -/

namespace PrelogSh

variable (P : PrelogSh A) {Q : PrelogSh B} {R : PrelogSh C}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}

section InvUnits

variable {A' : RingSh X} {B' : RingSh Y}
variable (i : A.Hom A') (j : B.Hom B')

lemma open_invUnits : IsOpenSub (A := A) (fun p => Prelog.invUnitsMonoid (i p)) := by
  intro p x h
  change IsUnit (i p x) at h
  obtain ⟨U,w,s,hs,hw⟩ := A.sheets.exists_good x
  have e : (units A').α p h.unit = i p (s p w) := hw.symm ▸ h.unit_spec
  obtain ⟨V,y,k,rfl,t,_,_,eq⟩ := (units A').good.local_lift (i.good hs) e
  refine ⟨V,y,_,hs.res k,hw,fun q z => ?_⟩
  change IsUnit (i q (s q _))
  beta_reduce at eq
  rw [← eq q z]
  exact (t q z).isUnit

/-- All elements mapping to units. -/
@[implicit_reducible]
def invUnits : PrelogSh A := submonoid _ (open_invUnits i)

lemma invUnits_stalk (p : X.pt) : (invUnits i).stalk p = Prelog.invUnits (i p) := rfl

lemma invUnits_isLog : (invUnits i).IsLog := fun _ => Prelog.invUnits_isLog _

lemma invUnits_injective : (invUnits i).Injective := fun _ => Subtype.val_injective

lemma invUnits_unit (p : X.pt) (m : (invUnits i).M p) :
    IsUnit (i p ((invUnits i).α p m)) :=
  m.property

def toInvUnits (a : RingSh.Map f A B) (j : B.Hom B')
    (h : ∀ p m, IsUnit (j p (a p (P.α (f p) m)))) :
    P.Map (invUnits j) a :=
  .ofInj a (fun p m => ⟨_,h p m⟩) (fun _ _ => rfl) (invUnits_injective _)

def invUnitsMap (a : RingSh.Map f A B) (b : RingSh.Map f A' B')
    (h : ∀ p x, j p (a p x) = b p (i (f p) x)) :
    (invUnits i).Map (invUnits j) a :=
  toInvUnits _ a j fun p m => by rw [h]; exact (invUnits_unit i _ m).map (b p)

end InvUnits

/-! ## Groupification as a sheaf -/

abbrev G (p : X.pt) := (P.stalk p).G
abbrev ι (p : X.pt) := (P.stalk p).ι

def ratio (p : X.pt) (m : P.M p × P.M p) : P.G p :=
  P.ι p m.1 / P.ι p m.2

lemma ratio_surjective (p : X.pt) : Surjective (P.ratio p) := by
  intro x
  obtain ⟨m,n,e⟩ := (P.stalk p).ι_surj x
  exact ⟨(m,n),e.symm⟩

lemma ratio_eq (p : X.pt) (x y : P.M p × P.M p) :
    P.ratio p x = P.ratio p y ↔ ∃ c, c * (x.1 * y.2) = c * (y.1 * x.2) := by
  rw [ratio, ratio, div_eq_div_iff_mul_eq_mul, ← map_mul, ← map_mul]
  exact (P.stalk p).ι_eq

lemma kernel_ratio : (P.sheets.prod P.sheets).KernelPairOpen P.ratio := by
  intro U s t hs ht p x h
  obtain ⟨c,e⟩ := (P.ratio_eq p ..).mp h
  obtain ⟨V,y,i,rfl,c,hc,rfl⟩ := P.sheets.exists_good_over x c
  obtain ⟨W,z,j,rfl,w⟩ := P.sheets.local_eq
    (hc.mul ((hs.1.mul ht.2).res i)) (hc.mul ((ht.1.mul hs.2).res i)) y e
  exact ⟨W,z,j ≫ i,X.map_comp ..,fun q k => by
    rw [X.map_comp, P.ratio_eq]
    exact ⟨_,w q k⟩⟩

/-- The sheaf of groupifications. -/
def gSheets : Sheets P.G :=
  (P.sheets.prod P.sheets).quotient _ P.kernel_ratio P.ratio_surjective

lemma good_ratio : (P.sheets.prod P.sheets).Map P.gSheets P.ratio :=
  Sheets.map_quotient ..

lemma good_ι : P.sheets.Map P.gSheets (fun p => P.ι p) := by
  intro U s hs
  refine (P.good_ratio (hs.pair (P.sheets.good_one _))).congr (fun p x => ?_)
  simp [ratio]

instance : P.gSheets.HasMul where
  one U := (P.good_ι (P.sheets.good_one _)).congr fun p _ => map_one (P.ι p)
  mul := by
    refine Sheets.Map₂.of_surjective P.good_ratio P.ratio_surjective
      P.good_ratio P.ratio_surjective ?_
    intro U s t hs ht
    refine (P.good_ratio ((hs.1.mul ht.1).pair (hs.2.mul ht.2))).congr (fun p x => ?_)
    simp [ratio, div_mul_div_comm]

/-- The sheaf of groupifications, additively. -/
@[implicit_reducible]
def gAb : AbSh X :=
  P.gSheets.asAdd

section

variable {H : Y.pt → Type*}

/-- Morphism criterion for the groupification. -/
lemma gMap_iff [∀ p, Group (H p)] {h : Sheets H} [h.HasMul]
    (a : ∀ p, P.G (f p) →* H p) :
    (f.pullSheets P.gSheets).Map h (fun p => a p) ↔
    (f.pullSheets P.sheets).Map h (fun p m => a p (P.ι _ m)) := by
  refine ⟨fun ha => ha.comp (f.pull_map P.good_ι),fun ha => ?_⟩
  refine Sheets.Map.of_surjective (f.pull_map P.good_ratio)
    (fun p => P.ratio_surjective (f p)) ?_
  rw [Geom.pull_prod]
  intro U s hs
  exact ((ha hs.1).group_div (ha hs.2)).congr fun p x => (map_div (a p) ..).symm

lemma gMap_add_iff [∀ p, AddCommGroup (H p)] {h : Sheets H} [h.Additive]
    (a : ∀ p, Additive (P.G (f p)) →+ H p) :
    (f.pullSheets P.gAb.sheets).Map h (fun p => a p) ↔
    (f.pullSheets P.sheets).Map h (fun p m => a p (.ofMul (P.ι _ m))) := by
  refine ⟨fun ha => ha.comp (f.pull_map P.good_ι),fun ha => ?_⟩
  refine Sheets.Map.of_surjective (f.pull_map P.good_ratio)
    (fun p => P.ratio_surjective (f p)) ?_
  rw [Geom.pull_prod]
  intro U s hs
  exact ((ha hs.1).sub (ha hs.2)).congr fun p x => (map_sub (a p) ..).symm

end

lemma gMap_iff' {H : X.pt → Type*} [∀ p, Group (H p)] {h : Sheets H} [h.HasMul]
    (a : ∀ p, P.G p →* H p) :
    P.gSheets.Map h (fun p => a p) ↔
    P.sheets.Map h (fun p m => a p (P.ι _ m)) := by
  simpa only [Geom.pull_id] using! P.gMap_iff (f := Geom.id X) (h := h) a

lemma gMap_add_iff' {H : X.pt → Type*} [∀ p, AddCommGroup (H p)] {h : Sheets H} [h.Additive]
    (a : ∀ p, Additive (P.G p) →+ H p) :
    P.gAb.sheets.Map h (fun p => a p) ↔
    P.sheets.Map h (fun p m => a p (.ofMul (P.ι _ m))) := by
  simpa only [Geom.pull_id] using! P.gMap_add_iff (f := Geom.id X) (h := h) a

abbrev GRaw := ∀ p, P.G p

abbrev gGlobal := P.gSheets.Global

def rawι : P.Raw →* P.GRaw where
  toFun s p := P.ι p (s p)
  map_one' := funext fun p => map_one (P.ι p)
  map_mul' _ _ := funext fun p => map_mul (P.ι p) _ _

lemma rawι_surj (x : P.GRaw) : ∃ m n, x = P.rawι m / P.rawι n := by
  choose m n h using fun p => (P.stalk p).ι_surj (x p)
  exact ⟨m,n,funext h⟩

lemma gGlobal_rawι {s : P.Raw} (h : P.sheets.Global s) : P.gGlobal (P.rawι s) :=
  P.good_ι.global h

/-! ## Functoriality -/

variable {P}
namespace Map
variable (φ : P.Map Q a) (ψ : Q.Map R b)

abbrev gMap (p : Y.pt) := (φ.stalk p).gMap

lemma good_gMap : (f.pullSheets P.gSheets).Map Q.gSheets (fun p => φ.gMap p) := by
  rw [P.gMap_iff]
  intro U s hs
  exact (Q.good_ι (φ.good hs)).congr fun p _ => ((φ.stalk p).gMap_ι _).symm

def gAb : (f.pullAb P.gAb).Hom Q.gAb where
  app p := (MonoidHom.toAdditive (φ.gMap p) :
    Additive (P.G (f p)) →+ Additive (Q.G p))
  map := φ.good_gMap

def gRawMap : P.GRaw →* Q.GRaw where
  toFun s p := φ.gMap p (s (f p))
  map_one' := funext fun p => map_one (φ.gMap p)
  map_mul' _ _ := funext fun p => map_mul (φ.gMap p) _ _

lemma gRawMap_apply (x) (p) : φ.gRawMap x p = φ.gMap p (x (f p)) := rfl

lemma global_gRawMap {x : P.GRaw} (h : P.gGlobal x) :
    Q.gGlobal (φ.gRawMap x) :=
  φ.good_gMap.global (f.pull_global h)

@[simp] lemma gRawMap_rawι (m) : φ.gRawMap (P.rawι m) = Q.rawι (φ.rawMap m) :=
  funext fun p => (φ.stalk p).gMap_ι _

lemma gRawMap_apply' (x) (p : Y.pt) (q : X.pt) (h : f p = q) :
    φ.gRawMap x p = (φ.stalk' p q h).gMap (x q) := by subst q; rfl

lemma gRawMap_eq {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ' : P.Map Q a') (h : ∀ m, φ.rawMap m = φ'.rawMap m) (x) :
    φ.gRawMap x = φ'.gRawMap x := by
  obtain ⟨m,n,rfl⟩ := P.rawι_surj x
  simp [h]

@[simp] lemma id_gRawMap : (id P).gRawMap = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨m,n,rfl⟩ := P.rawι_surj x
  simp

@[simp] lemma comp_gRawMap_apply (x) :
    (ψ.comp φ).gRawMap x = ψ.gRawMap (φ.gRawMap x) := by
  obtain ⟨m,n,rfl⟩ := P.rawι_surj x
  simp

end Map

lemma IsLog.good_gUnit (h : P.IsLog) :
    (units A).sheets.Map P.gSheets (fun p => (h p).gUnit) :=
  P.good_ι.comp h.good_unit

def IsLog.unitAb (h : P.IsLog) : A.unitsAb.Hom P.gAb where
  app p := (MonoidHom.toAdditive (h p).gUnit : Additive (A p)ˣ →+ Additive (P.G p))
  map := h.good_gUnit

/-! ## Descriptions and evaluation of sections -/

/-- A global section is a tuple of elements that can locally all be
represented by single fractions of sections. -/
lemma gGlobal_iff (x : P.GRaw) :
    P.gGlobal x ↔
    ∀ p, ∃ (U : X.Obj) (_ : X.ptOver U p) (s t : P.Fam U),
      P.Good s ∧ P.Good t ∧
      ∀ q z, x q = P.ι q (s q z) / P.ι q (t q z) := by
  refine ⟨fun hx p => ?_,fun h U => ?_⟩
  · obtain ⟨U,⟨w⟩⟩ := X.inhabited p
    obtain ⟨V,y,i,_,t,ht,e⟩ := P.good_ratio.local_surj P.ratio_surjective (hx U) w
    exact ⟨V,y,_,_,ht.1,ht.2,fun q z => (e q z).symm⟩
  · refine P.gSheets.locality fun p w => ?_
    obtain ⟨V,y,s,t,hs,ht,e⟩ := h p
    obtain ⟨W,z,i,j,rfl,_⟩ := X.refine_pair w y
    exact ⟨W,z,i,rfl,((P.good_ratio (hs.pair ht)).res j).congr fun q _ => (e q _).symm⟩

/-- Evaluate global sections in a common ring at two points. If evaluations
of ring sections agree (e.g., under generization), so do evaluations
of log sections. -/
lemma gToUnits_eq_of_global {x : P.GRaw} (hx : P.gGlobal x)
    (p q : X.pt) {R : Type*} [CommRing R] (a : A p →+* R) (b : A q →+* R)
    (ha : ∀ m, IsUnit (a (P.α p m))) (hb : ∀ m, IsUnit (b (P.α q m)))
    (h : ∀ (U : X.Obj) (z : X.ptOver U p), ∃ w : X.ptOver U q,
      ∀ s : A.Fam U, A.Good s → a (s p z) = b (s q w)) :
    (P.stalk p).gToUnits a ha (x p) = (P.stalk q).gToUnits b hb (x q) := by
  obtain ⟨U,z,s,t,hs,ht,e⟩ := (gGlobal_iff x).mp hx p
  obtain ⟨w,hw⟩ := h U z
  rw [e p z, e q w, map_div, map_div]
  simp only [ι, Prelog.gToUnits_ι]
  exact congrArg₂ (· / ·) (Units.ext (hw _ (P.good hs))) (Units.ext (hw _ (P.good ht)))

section

variable (P a)

def toUnits (hu : ∀ p m, IsUnit (a p (P.α (f p) m))) :
    P.Map (units B) a :=
  .ofInj a (fun p m => (hu p m).unit) (fun p m => (hu p m).unit_spec) (units_injective B)

lemma good_gToUnits (hu : ∀ p m, IsUnit (a p (P.α (f p) m))) :
    (f.pullSheets P.gSheets).Map (units B).sheets
      (fun p => (P.stalk (f p)).gToUnits (a p) (hu p)) := by
  refine (P.gMap_iff (H := fun p => (B p)ˣ) _).mpr ?_
  intro U s hs
  exact ((P.toUnits a hu).good hs).congr fun p _ => ((P.stalk _).gToUnits_ι ..).symm

end

section

variable {A' : RingSh X} (i : A.Hom A')

/-- Unit evaluation for inverse-unit logs. -/
def gInvEval (p : X.pt) : (invUnits i).G p →* (A' p)ˣ :=
  ((invUnits i).stalk p).gToUnits (i p) (invUnits_unit i p)

@[simp] lemma gInvEval_ι (p : X.pt) (m : (invUnits i).M p) :
    gInvEval i p ((invUnits i).ι p m) = (invUnits_unit i p m).unit :=
  ((invUnits i).stalk p).gToUnits_ι ..

lemma good_gInvEval : (invUnits i).gSheets.Map (units A').sheets (fun p => gInvEval i p) := by
  refine ((invUnits i).gMap_iff' (H := fun p => (A' p)ˣ) _).mpr ?_
  intro U s hs
  refine (units A').good.reflect (units_injective A') ?_
  exact (i.good ((invUnits i).good hs)).congr fun p x => by
    change i.stalk p _ = (gInvEval i p ((invUnits i).ι p (s p x))).val
    rw [gInvEval_ι]
    exact (invUnits_unit i p _).unit_spec.symm

lemma gInvEval_injective (p : X.pt) (hi : Function.Injective (i p)) :
    Function.Injective (gInvEval i p) :=
  ((invUnits i).stalk p).gToUnits_injective _ _ (hi.comp (invUnits_injective i p))

lemma gInvEval_bijective (p : X.pt) (hi : Function.Injective (i p))
    (hs : ∀ u : (A' p)ˣ, ∃ x y, IsUnit (i p y) ∧ i p x = u * i p y) :
    Bijective (gInvEval i p) :=
  Prelog.invUnits_gToUnits_bijective _ hi hs

lemma gGlobal_invUnits_iff (hi : ∀ p, Function.Injective (i p)) (x : (invUnits i).GRaw) :
    (invUnits i).gGlobal x ↔ A'.sheets.Global (fun p => (gInvEval i p (x p)).val) :=
  ⟨fun hx => (good_gInvEval i).global hx,
    fun hx U => (good_gInvEval i).reflect (fun p => gInvEval_injective i p (hi p)) (hx U)⟩

lemma gInvEval_natural {B' : RingSh Y} (j : B.Hom B')
    (φ : (invUnits i).Map (invUnits j) a) (p : Y.pt) (b : A' (f p) →+* B' p)
    (h : ∀ m, j p (a p m) = b (i (f p) m)) (x) :
    gInvEval j p (φ.gMap p x) = Units.map b (gInvEval i (f p) x) :=
  Prelog.gToUnits_natural _ _ _ (φ.stalk p) _ b _ h x

end

end PrelogSh
end OAI.NumberTheory.Transcendence
