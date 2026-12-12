module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Operations
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Total
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Path transport for local systems

Local systems on a topological space are the sheaves whose total spaces are coverings.
Thus we have `Sheets.IsLocal.tr`, transport along paths, using the actual
monodromy of the covering. Also the map to finite paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}

namespace Sheets

section Covering

variable {U : Opens X} {ι : Type*}

/-- A frame identifies the covering over an open with a product. -/
def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e : a.Frame U ι) :
    (Total.base (a := a) ⁻¹' (U : Set X)) ≃ₜ U × ι where
  toFun z := (⟨z.1.base, z.2⟩, (e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p := ⟨⟨p.1, e p.1 ⟨p.1.prop⟩ p.2⟩, p.1.prop⟩
  left_inv := by intro z; simp
  right_inv := by intro p; simp
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun := by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_range_graph, Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem IsLocal.covering (ha : a.IsLocal) :
    IsCoveringMap (Total.base (a := a)) := by
  intro x
  obtain ⟨U, hx, e, -⟩ := ha.frame x
  let : TopologicalSpace (A x) := ⊥
  have : DiscreteTopology (A x) := ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A x)
    ⟨this, U, hx.down, U.isOpen, U.isOpen.preimage (Total.continuous_base _), e.homeo, fun _ => rfl⟩

theorem isLocal_ofFiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p) :
    (ofFiber hp.isLocalHomeomorph).IsLocal := by
  intro x
  obtain ⟨-, U, hx, ho, -, e, he⟩ := hp x
  have hs z : p (e.symm z) = z.1 := by rw [← he, e.apply_symm_apply]
  exact ⟨⟨U, ho⟩, ⟨hx⟩, fun y hy =>
    { toFun := fun z => ⟨e.symm (⟨y, hy.down⟩, z), hs _⟩
      invFun := fun z => (e ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩).2
      left_inv := by intro; simp
      right_inv := by
        intro z
        let z' : p ⁻¹' U := ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩
        have : (e z').1 = ⟨y, hy.down⟩ := Subtype.ext ((he z').trans z.prop)
        apply Subtype.ext
        change (e.symm (_, (e z').2)).val = z'.val
        rw [← this, Prod.mk.eta, e.symm_apply_apply] },
    fun z => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
theorem isLocal_iff : a.IsLocal ↔ IsCoveringMap (Total.base (a := a)) := by
  refine ⟨IsLocal.covering, fun h => (isLocal_ofFiber h).of_map
    (fun x => (Total.fiberEquiv a x).symm) ?_⟩
  intro U s hs
  rw [good_iff_continuous_graph]
  change Continuous _ at hs
  refine hs.congr fun x => ?_
  exact congrArg Subtype.val ((Total.fiberEquiv a x).apply_symm_apply _).symm

end Covering

namespace IsLocal

open scoped unitInterval
local notation "Πh" => Path.Homotopic.Quotient

variable {x y z : X}

/-- Transport a local system along a path. -/
def tr (ha : a.IsLocal) (g : Πh x y) : A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)

theorem tr_eq (ha : a.IsLocal) (g : Πh x y) (v : A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _


@[simp]
theorem tr_refl (ha : a.IsLocal) (x : X) : ha.tr (.refl x) = .refl _ := by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq, ha.covering.monodromy_refl]
  rfl

@[simp]
theorem tr_trans (ha : a.IsLocal) (g : Πh x y) (h : Πh y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h) := by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply, tr_eq, tr_eq, tr_eq, ha.covering.monodromy_trans_apply] <;> exact ha

@[simp]
theorem tr_symm (ha : a.IsLocal) (g : Πh x y) : ha.tr g.symm = (ha.tr g).symm := by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← tr_trans]
  simp

theorem tr_iff (ha : a.IsLocal) {g : Path x y} {v : A x} {w : A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l : I → a.Total, Continuous l ∧ (∀ t, (l t).base = g t) ∧
        l 0 = ⟨x, v⟩ ∧ l 1 = ⟨y, w⟩ := by
  rw [← (Total.fiberEquiv a y).injective.eq_iff, Subtype.ext_iff, tr_eq]
  refine (exists_eq_left (a' := ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p := fun l => l 1 = ⟨y, w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff, and_assoc, and_assoc, funext_iff]; rfl

theorem tr_map (ha : a.IsLocal) (hb : b.IsLocal)
    {f : ∀ x, A x → B x} (hf : a.Map b f)
    (g : Πh x y) (v : A x) : hb.tr g (f x v) = f y (ha.tr g v) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l, hl, he, h0, h1⟩ := ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_, (map_iff_continuous.mp hf).comp hl, he,
    congrArg (Total.map f) h0, congrArg (Total.map f) h1⟩

theorem tr_pull {x y : Y} (ha : a.IsLocal) (f : C(Y, X))
    (h : ((TopSite.map f).pullSheets a).IsLocal) (g : Πh x y) :
    h.tr g = ha.tr (g.map f) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  ext v
  obtain ⟨l, hl, he, h0, h1⟩ := h.tr_iff.mp (Eq.refl (h.tr (.mk g) v))
  refine (ha.tr_iff.mpr ?_).symm

  exact ⟨_, (Total.continuous_pullProj f).comp hl, fun t => congrArg f (he t),
    congrArg (Total.pullProj f) h0, congrArg (Total.pullProj f) h1⟩

theorem tr_global (ha : a.IsLocal) {s : ∀ x, A x} (hs : a.Global s)
    (g : Πh x y) : ha.tr g (s x) = s y := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ha.tr_iff.mpr ⟨_, (global_iff_continuous.mp hs).comp g.continuous, fun _ => rfl,
    by rw [Function.comp_apply, g.source], by rw [Function.comp_apply, g.target]⟩

theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩

theorem tr_of_fiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p)
    (g : Πh x y) (v : {z // p z = x}) :
    (isLocal_ofFiber hp).tr g v = hp.monodromy g v := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  apply ((isLocal_ofFiber hp).tr_iff).mpr

  refine ⟨_, (totalFiber hp.isLocalHomeomorph).symm.continuous.comp
    (hp.liftPath g v (g.source.trans v.prop.symm)).continuous,
    congr_fun (hp.liftPath_lifts ..), ?_, ?_⟩ <;>
    rw [Function.comp_apply, Homeomorph.symm_apply_eq]
  · exact hp.liftPath_zero ..
  · rfl


variable {ι : Type*} [Finite ι] {D : ι → X → Type*} {d : ∀ i, TopSheets (D i)}
  {C : X → Type*} {c : TopSheets C}

theorem tr_prod (ha : a.IsLocal) (hb : b.IsLocal) (g : Πh x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g) := by
  ext v : 1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm

theorem tr_pi (hd : ∀ i, (d i).IsLocal) (g : Πh x y) :
    (IsLocal.pi hd).tr g = Equiv.piCongrRight (fun i => (hd i).tr g) := by
  ext v i
  exact ((IsLocal.pi hd).tr_map (hd i) (map_eval d i) g v).symm

theorem tr_map₂ (ha : a.IsLocal) (hb : b.IsLocal) (hc : c.IsLocal)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (g : Πh x y) (v : A x) (w : B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w) := by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v, w)

variable [∀ x, AddCommGroup (A x)] [hadd : a.Additive] in
def trAdd (ha : a.IsLocal) (g : Πh x y) : A x ≃+ A y :=
  ⟨ha.tr g, ha.tr_map₂ ha ha hadd.add g⟩

@[simp] theorem trAdd_toEquiv [∀ x, AddCommGroup (A x)] [a.Additive]
    (ha : a.IsLocal) (g : Πh x y) : (ha.trAdd g).toEquiv = ha.tr g := rfl

theorem tr_congr {a' : TopSheets A} (e : a = a') (ha : a.IsLocal) (ha' : a'.IsLocal)
    (g : Πh x y) : ha.tr g = ha'.tr g := by subst a'; rfl

variable [LocallyPathConnectedSpace X]

theorem good_of_tr (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U}
    (hs : ∀ (x y : X) (g : Path x y), (∀ t, g t ∈ U) → ∀ hx hy,
      ha.tr (.mk g) (s x hx) = s y hy) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, y, i, rfl, t, ht, eq⟩ := a.exists_good_over hx (s x hx)
  let W : Opens X := ⟨pathComponentIn (V : Set X) x, V.isOpen.pathComponentIn x⟩
  have e : W ≤ V := pathComponentIn_subset ..
  refine ⟨W, ⟨mem_pathComponentIn_self y.down⟩, (e.trans i.le).hom, rfl,
    (ht.res e.hom).congr fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := hz.down
  rw [← ha.tr_good ht g hg y, eq, hs _ _ _ (fun t => i.le (hg t))]


theorem global_of_tr (ha : a.IsLocal) {s : ∀ x, A x}
    (hs : ∀ (x y : X) (g : Πh x y), ha.tr g (s x) = s y) :
    a.Global s :=
  fun _ => ha.good_of_tr fun x y _ _ _ _ => hs x y _

theorem map_of_tr (ha : a.IsLocal) (hb : b.IsLocal) {f : ∀ x, A x → B x}
    (hf : ∀ (x y : X) (g : Πh x y) v, hb.tr g (f x v) = f y (ha.tr g v)) :
    a.Map b f :=
  fun _ _ h => hb.good_of_tr fun x y g hg hx hy =>
    (hf x y _ _).trans (congrArg _ (ha.tr_good h g hg hx hy))

end IsLocal

end Sheets

namespace TopSite

variable {x y z : X}
local notation "Πh" => Path.Homotopic.Quotient

/-- From ordinary paths to finite paths. -/
def finitePath (g : Πh x y) : (TopSite X).FPath x y where
  test t := t.isLocal.tr g
  natural {s t} f v := s.isLocal.tr_map t.isLocal f.map g v

@[simp]
theorem finitePath_tr (g : Πh x y) (ha : a.Lisse) :
    (finitePath g).tr ha = ha.isLocal.tr g := by
  ext v
  apply (ha.model.equiv y).injective
  simp only [Site.FPath.tr, finitePath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ha.isLocal.tr_map _ ha.model.to_map g v

@[simp]
theorem finitePath_refl (x : X) : finitePath (.refl x) = .refl _ := by ext; simp

@[simp]
theorem finitePath_symm (g : Πh x y) : finitePath g.symm = (finitePath g).symm := by ext; simp

theorem finitePath_trans (g : Πh x y) (h : Πh y z) :
    finitePath (g.trans h) = (finitePath g).trans (finitePath h) := by ext; simp

theorem send_finitePath (g : Πh x y) (f : C(X, Y)) :
    (map f).sendPath (finitePath g) = finitePath (g.map f) := by
  apply Site.FPath.ext
  intro _ _ hb
  erw [Geom.sendPath_tr, finitePath_tr, finitePath_tr]
  exact hb.isLocal.tr_pull f _ g

end TopSite

end OAI.NumberTheory.Transcendence
