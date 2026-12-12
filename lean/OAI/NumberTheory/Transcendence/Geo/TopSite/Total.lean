module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Total space of a sheaf

For `a : TopSheets A`, we give the total space of the family `A` its
étalé-space topology and set up the dictionary between sheaves and local
homeomorphisms:

* `a.Total` projected to the base by `Sheets.Total.base`
* `a.Good` iff continuity into the total space
* `a.Map b` iff continuity between total spaces
* `Sheets.ofFiber`: conversely, the sheaf corresponding to a local
  homeomorphism; its total space is canonically homeomorphic to the
  original space.
* Total space of the inverse image sheaf is obtained by base change.

Using the given fibers directly (as opposed to
`TopCat.Presheaf.EtaleSpace` with stalks defined via colimits) allows for
arbitrarily large stalks and convenient strict compatibilities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {a : TopSheets A}
variable {Z : Type*} [TopologicalSpace Z]

/-- The total space (étalé space). -/
structure Total (a : TopSheets A) where
  base : X
  fiber : A base

instance (a : TopSheets A) : TopologicalSpace a.Total :=
  ⨆ (U : Opens X) (s : a.Sec U),
    .coinduced (fun x : U => ⟨x, s x ⟨x.property⟩⟩) inferInstance

variable {U : Opens X}

/-- The graph of a family on an open subset. -/
abbrev graph (a : TopSheets A) (s : (TopSite X).Fam A U) (x : U) : a.Total :=
  ⟨x, s x ⟨x.property⟩⟩

theorem Total.isOpen_iff {W : Set a.Total} :
    IsOpen W ↔ ∀ (U : Opens X) (s : a.Sec U), IsOpen (a.graph s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem Good.continuous_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)

theorem Total.continuous_iff {f : a.Total → Z} :
    Continuous f ↔ ∀ (U : Opens X) (s : a.Sec U), Continuous (fun x : U => f (a.graph s x)) := by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)

@[fun_prop]
theorem Total.continuous_base (a : TopSheets A) : Continuous (base (a := a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val

theorem mem_range_graph {s : (TopSite X).Fam A U} {z : a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h, s z.base h = z.fiber := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.property⟩, rfl⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨z.base, h.down⟩, congrArg (Total.mk z.base) he⟩

theorem Good.isOpen_range_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    IsOpen (Set.range (a.graph s)) := by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e : a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx, s x hx = t x kx} := by
    ext x
    rw [Set.mem_preimage, mem_range_graph]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, ⟨x.property⟩, he⟩,
      fun ⟨hx, _, he⟩ => ⟨hx, he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val

theorem Total.exists_sec (z : a.Total) :
    ∃ (U : Opens X) (s : a.Sec U), z ∈ Set.range (a.graph s) := by
  obtain ⟨U, hx, s, hs, he⟩ := a.exists_good z.fiber
  exact ⟨U, mkSec _ _ hs, mem_range_graph.mpr ⟨hx, he⟩⟩

namespace Total

theorem isOpenMap_base (a : TopSheets A) : IsOpenMap (base (a := a)) := by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, s, x, rfl⟩ := z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W), by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hy, rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s), x, hz, rfl⟩

theorem isLocalHomeomorph_base (a : TopSheets A) : IsLocalHomeomorph (base (a := a)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U, s, hz⟩ := z.exists_sec
  have ho := s.good.isOpen_range_graph
  refine ⟨_, ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  obtain rfl : x = y := Subtype.ext h
  rfl

end Total

section Lift

variable {p : Z → Y}

/-- Given a local homeomorphism `p : Z → Y` and a family `A` on `X`
identified with the pullback of `p` along `f : X → Y`, this is the sheaf of
continuous lifts. -/
def ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) : TopSheets A where
  Good {U} s := Continuous fun x : U => (e x (s x ⟨x.property⟩)).val
  res i _ h := h.comp (continuous_inclusion i.le)
  locality {U s} h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V, hx, i, -, hV⟩ := h x ⟨x.property⟩
    have hi : IsOpenEmbedding (Set.inclusion i.le : V → U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x := (⟨x, hx.down⟩ : V))
      (g := fun y : U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v := by
    obtain ⟨g, hx, rfl⟩ := hp (e x v).val
    have hx' : f x ∈ g.target := (e x v).property ▸ g.map_source hx
    let U : Opens X := ⟨f ⁻¹' g.target, g.open_target.preimage f.continuous⟩
    refine ⟨U, ⟨hx'⟩, fun y hy => (e y).symm ⟨g.symm (f y), g.right_inv hy.down⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y : U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h := by
    have ho := hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V : Opens X := ⟨_, U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV : V ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.property
    refine ⟨V, ⟨⟨x, hx.down⟩, congrArg (fun b => (e x b).val) h, rfl⟩, hV.hom, rfl, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (e z).injective (Subtype.ext hz)

theorem pull_ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) {T : Type} [TopologicalSpace T] (g : C(T, X)) :
    (TopSite.map g).pullSheets (ofLift hp f e) =
      ofLift hp (f.comp g) (fun t => e (g t)) := by
  apply eq_of_le
  rw [map_pull_iff_good]
  intro V s h
  change Continuous _ at h
  let i (x : Opens.comap g V) : V := ⟨g x, x.property⟩
  have hi : Continuous i := (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact h.comp hi

/-- Sheaf of continuous sections of a local homeomorphism. -/
def ofFiber (hp : IsLocalHomeomorph p) :
    TopSheets (fun y => {z : Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)

def totalFiberEquiv (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ Z where
  toFun z := z.fiber.val
  invFun z := ⟨p z, ⟨z, rfl⟩⟩
  left_inv := by rintro ⟨_, z, rfl⟩; rfl
  right_inv _ := rfl

/-- Canonical identification of the total space with the domain of the
local homeomorphism. -/
def totalFiber (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ₜ Z :=
  have hc : Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl : IsLocalHomeomorph (p ∘ totalFiberEquiv hp) := by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap

@[simp] theorem totalFiber_apply (hp : IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val := rfl

@[simp] theorem totalFiber_symm_apply (hp : IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z, ⟨z, rfl⟩⟩ := rfl

end Lift

def Total.fiberEquiv (a : TopSheets A) (x : X) :
    A x ≃ {z : a.Total // z.base = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := z.property ▸ z.val.fiber
  left_inv _ := rfl
  right_inv := by rintro ⟨z, rfl⟩; rfl

theorem ofLift_total (a : TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph

theorem good_iff_continuous_graph {s : (TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)

theorem global_iff_continuous {s : ∀ x, A x} :
    a.Global s ↔ Continuous (fun x => (⟨x, s x⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => good_iff_continuous_graph.mpr (h.comp continuous_subtype_val)⟩
  let i (x : X) : (⊤ : Opens X) := ⟨x, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact (h ⊤).continuous_graph.comp hi

theorem regAt_iff_continuousAt {s : ∀ x, A x} {x : X} :
    a.RegAt x s ↔ ContinuousAt (fun y => (⟨y, s y⟩ : a.Total)) x := by
  constructor
  · rintro ⟨V, hx, h⟩
    exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨x, hx⟩ : V))).mp h.continuous_graph.continuousAt
  · intro h
    let : ∀ y, Nonempty (A y) := fun y => ⟨s y⟩
    obtain ⟨t, ⟨V, hx, ht⟩, he⟩ := a.exists_regAt (s x)
    refine (show a.RegAt x t from ⟨V, hx, ht⟩).congr ?_
    filter_upwards [h.preimage_mem_nhds (ht.isOpen_range_graph.mem_nhds
      (mem_range_graph.mpr ⟨⟨hx⟩, he⟩))] with y hy
    obtain ⟨_, e⟩ := mem_range_graph.mp hy
    exact e

section Map

variable {B : X → Type*} {b : TopSheets B}

/-- Action on total spaces, for any family of maps. -/
def Total.map (f : ∀ x, A x → B x) (z : a.Total) : b.Total :=
  ⟨z.base, f z.base z.fiber⟩

theorem map_iff_continuous {f : ∀ x, A x → B x} :
    a.Map b f ↔ Continuous (Total.map f : a.Total → b.Total) := by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph, ?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)

theorem Map.isLocalHomeomorph {f : ∀ x, A x → B x} (hf : a.Map b f) :
    IsLocalHomeomorph (Total.map f : a.Total → b.Total) :=
  IsLocalHomeomorph.of_comp (g := Total.base) (Total.isLocalHomeomorph_base a)
    (Total.isLocalHomeomorph_base b) (map_iff_continuous.mp hf)

end Map

section Pull

variable (f : C(Y, X))

theorem pull_eq_ofLift (a : TopSheets A) :
    (TopSite.map f).pullSheets a =
      ofLift (Total.isLocalHomeomorph_base a) f (fun y => Total.fiberEquiv a (f y)) := by
  conv_lhs => rw [← ofLift_total a]
  exact pull_ofLift _ _ _ _

theorem good_pull_iff_continuous {V : Opens Y}
    {s : (TopSite Y).Fam (fun y => A (f y)) V} :
    ((TopSite.map f).pullSheets a).Good s ↔
      Continuous (fun y : V => (⟨f y, s y ⟨y.property⟩⟩ : a.Total)) := by
  rw [pull_eq_ofLift]
  rfl

theorem global_pull_iff_continuous {s : ∀ y, A (f y)} :
    ((TopSite.map f).pullSheets a).Global s ↔
      Continuous (fun y => (⟨f y, s y⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => (good_pull_iff_continuous f).mpr
    (h.comp continuous_subtype_val)⟩
  let i (y : Y) : (⊤ : Opens Y) := ⟨y, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact ((good_pull_iff_continuous f).mp (h ⊤)).comp hi

namespace Total

def pullProj (z : ((TopSite.map f).pullSheets a).Total) : a.Total :=
  ⟨f z.base, z.fiber⟩

theorem continuous_pullProj :
    Continuous (pullProj f (a := a)) :=
  continuous_iff.mpr fun _ s => (good_pull_iff_continuous f).mp s.good

theorem ext_pull {z z' : ((TopSite.map f).pullSheets a).Total}
    (h : z.base = z'.base) (h' : pullProj f z = pullProj f z') : z = z' := by
  rcases z with ⟨y, v⟩
  rcases z' with ⟨y', v'⟩
  change y = y' at h
  subst y'
  obtain rfl := eq_of_heq (Total.mk.inj h').2
  rfl

theorem tendsto_pull_iff {ι : Type*} {l : Filter ι}
    {s : ι → ((TopSite.map f).pullSheets a).Total} {z} :
    Tendsto s l (𝓝 z) ↔
      Tendsto (fun i => (s i).base) l (𝓝 z.base) ∧
      Tendsto (fun i => pullProj f (s i)) l (𝓝 (pullProj f z)) := by
  refine ⟨fun h => ⟨((continuous_base _).tendsto _).comp h,
    ((continuous_pullProj f).tendsto _).comp h⟩, ?_⟩
  rintro ⟨hb, hp⟩ W hW
  obtain ⟨V, hVW, hV, hz⟩ := mem_nhds_iff.mp hW
  obtain ⟨O, hO, hz', hi⟩ := (isLocalHomeomorph_base a).isLocallyInjective (pullProj f z)
  have hopen := isOpenMap_base _ _ (hV.inter (hO.preimage (continuous_pullProj f)))
  change s ⁻¹' W ∈ l
  filter_upwards [hb.eventually (hopen.mem_nhds ⟨z, ⟨hz, hz'⟩, rfl⟩),
    hp.eventually (hO.mem_nhds hz')]
  rintro i ⟨t, ⟨ht, ht'⟩, he⟩ h
  have : t = s i := ext_pull f he (hi ht' h (congrArg f he))
  exact hVW (this ▸ ht)

theorem continuous_pull_iff {s : Z → ((TopSite.map f).pullSheets a).Total} :
    Continuous s ↔ Continuous (fun z => (s z).base) ∧ Continuous (fun z => pullProj f (s z)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  rw [← forall_and]
  exact forall_congr' fun _ => tendsto_pull_iff f

/-- Total space of the pullback is a fiber product. -/
def pullHomeomorph (a : TopSheets A) :
    ((TopSite.map f).pullSheets a).Total ≃ₜ {p : Y × a.Total // f p.1 = p.2.base} where
  toFun z := ⟨(z.base, pullProj f z), rfl⟩
  invFun p := ⟨p.val.1, show A (f p.val.1) from p.property.symm ▸ p.val.2.fiber⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y, x, v⟩, e⟩; change f y = x at e; subst x; rfl
  continuous_toFun := ((continuous_base _).prodMk (continuous_pullProj f)).subtype_mk _
  continuous_invFun := by
    refine (continuous_pull_iff f).mpr ⟨continuous_subtype_val.fst,
      continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨y, x, v⟩, e⟩
    change f y = x at e
    subst x
    rfl

end Total

end Pull

end OAI.NumberTheory.Transcendence.Sheets
