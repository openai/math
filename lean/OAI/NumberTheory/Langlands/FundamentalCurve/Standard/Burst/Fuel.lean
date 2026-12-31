module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Ignite

/-!
# Trust on tests by local sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


open Forms PrimeSpectrum

variable (M : Markings D) (X : D.Test) {Y : D.Test}
  {R S : CommAlgCat.{0} k}

def Kindles (f : X.base.unop ⟶ R) (c : Component R) : Prop :=
  ∀ (y : D.Obj (.op R)) (w : Display.Test.mk _ y ⟶ X), baseMap w = f.op →
    c ∈ sparks M ⟨_,y⟩

/-- Pulled to f, Zariski locally can be found as a spark. -/
def Flashes (f : X.base.unop ⟶ R) (c : Component R) : Prop :=
  ∀ x : PrimeSpectrum R, ∃ a : R, x ∈ basicOpen a ∧
    ∀ {T} (g : R ⟶ T), IsUnit (g a) → Kindles M X (f ≫ g) (c.map g)

/-- Burst deco. -/
def fuel (b : Prop) : Deco X.base.unop where
  denom := M.nativeDen.den X
  saturated := M.nativeDen.saturated
  unitBills := b
  trust f m := ∃ z : Clock _, z.mask = m ∧ Flashes M X f z.component
  trust_map := by
    rintro R S f g _ ⟨z,rfl,h⟩
    refine ⟨z.map g.hom.toRingHom,rfl,?_⟩
    rw [← z.map_component g]
    intro x
    obtain ⟨a,ha,k⟩ := h (comap g.hom.toRingHom x)
    exact ⟨g a,ha,fun t ht => by rw [Category.assoc,← Component.map_comp]; exact k _ ht⟩

variable {M X} {f : X.base.unop ⟶ R}

theorem sparks_kindles {c} (h : c ∈ sparks M X) :
    Kindles M X f (c.map f) := by
  intro y w e
  have l := sparks_map w h
  rw [e] at l
  exact l

theorem sparks_flashes {c} (h : c ∈ sparks M X) :
    Flashes M X f (c.map f) := fun _ =>
  ⟨1,by simp,fun _ _ => by rw [← Component.map_comp]; exact sparks_kindles h⟩

theorem native_fuel (M : Markings D) (b : Prop) (X) :
    ((M.native b).dec X).Hom (fuel M X b) (𝟙 _) where
  denom h := h
  trust g _ := by
    rintro ⟨c,h,z,rfl,e⟩
    exact ⟨z,rfl,by rw [e]; exact sparks_flashes (sparks_of h)⟩
  unitBills := id

variable [IsPrest D]

theorem kindle_here (y : D.Obj (.op R)) (w : Display.Test.mk _ y ⟶ X)
    (e : baseMap w = f.op) (c : Component R) :
    Kindles M X f c ↔ c ∈ sparks M ⟨_,y⟩ := by
  refine ⟨fun h => h y w e,fun h y' w' e' => ?_⟩
  obtain ⟨g,-,eg⟩ := (IsPrest.cartesian w).exists_lift w' (𝟙 _)
    (by erw [e,e',Category.id_comp])
  have l := sparks_map g h
  erw [eg,show (𝟙 _).unop = 𝟙 R from rfl,Component.map_id] at l
  exact l

theorem kindle_arrow (w : X ⟶ Y) (c : Component R) :
    Kindles M Y ((baseMap w).unop ≫ f) c ↔ Kindles M X f c := by
  obtain ⟨x,g,-,eg⟩ := IsPrest.hasLift X f.op
  rw [kindle_here x (g ≫ w) (by rw [baseMap_comp,eg]; rfl),kindle_here x g eg]

theorem fuel_arrow (b : Prop) (w : X ⟶ Y) (m) :
    (fuel M Y b).trust ((baseMap w).unop ≫ f) m ↔ (fuel M X b).trust f m := by
  dsimp [fuel,Flashes]
  simp_rw [Category.assoc,kindle_arrow]

/-- Burst on a marked site. Same denominators as native; trust via flashes. -/
def burst (M : Markings D) (b : Prop) : Deco.Family D where
  dec X := fuel M X b
  hom w := {
    denom := M.nativeDen.map w
    trust _ _ := (fuel_arrow ..).mp
    unitBills := id
  }

theorem burst_exact (h : M.Principal) (b : Prop) : (burst M b).Exact :=
  fun w => Deco.Hom.antisymm (Deco.Hom.of_comp ((burst M b).hom w)) {
    denom k := h.denExact w _ k
    trust _ _ := (fuel_arrow ..).mpr
    unitBills := id
  }

section
variable {D' : Display k} [IsPrest D'] {N : Markings D'} {a b : Prop}

/-- Comparison across a map and selection of markings. -/
theorem burst_map [HaveComponent k] (v : DisplayMap D D') (m : M.Selects N v)
    (h : a → b) : (burst N b).Mapping (burst M a) v := by
  obtain ⟨j,hj⟩ := m.up
  intro X
  refine ⟨(m.mapping h X).denom,?_,h⟩
  rintro R f t ⟨z,rfl,k⟩
  refine ⟨z.select j,rfl,?_⟩
  rw [← z.select_component]
  intro x
  obtain ⟨u,hu,l⟩ := k x
  refine ⟨u,hu,?_⟩
  intro T g hg y w e
  rw [← Component.select_map]
  exact sparks_select j (fun i => (hj i).le) (sparks_pull v
    (l g hg _ (v.map w) ((v.base_map _).trans e)))

end

theorem burst_perm [HaveComponent k] {N : Markings D} (e : Equiv.Perm ℕ)
    (h : ∀ i, M (e i) = N i) (b : Prop) : burst M b = burst N b :=
  Deco.Family.same_dec fun _ => Deco.Hom.antisymm
    (burst_map (.id _) (.ofEquiv e h) id _)
    (burst_map (.id _) (.ofEquiv e.symm fun i =>
      (h _).symm.trans (congrArg M (e.apply_symm_apply i))) id _)

omit [IsPrest D] in
open Markings in
private theorem sameDen {e : Retag k l} (v : View e D E) (N : Markings E) (X) :
    (see v N).nativeDen.den X = N.nativeDen.den (v.obj X) := by
  refine Submonoid.ext fun _ => ⟨?_,?_⟩
  · have all {V} (o : Omission (see v N) V) : ∃ W, Omission N W ∧ W.view v = V := by
      induction o with
      | one i => exact ⟨_,.one i,rfl⟩
      | top => exact ⟨_,.top,rfl⟩
      | inf _ _ i j =>
        obtain ⟨_,a,rfl⟩ := i
        obtain ⟨_,b,rfl⟩ := j
        exact ⟨_,.inf a b,rfl⟩
    rintro ⟨_,o,h⟩
    obtain ⟨_,p,rfl⟩ := all o
    exact ⟨_,p,h⟩
  · rintro ⟨V,o,h⟩
    refine ⟨V.view v,?_,h⟩
    clear h
    induction o with
    | one i => exact .one i
    | top => exact .top
    | inf _ _ i j => exact .inf i j

section Slice
open Collapse
variable {S' : Type} [Finite S'] (P : Sheet D S') (M : Markings D)

private theorem kindle_sheet {A : P.slices.site.Test} (f : A.base.unop ⟶ R) (c) :
    Kindles (fun i => (M i).restrict (π P)) A f c ↔ Kindles M ((π P).obj A) f c := by
  obtain ⟨y,w,-,h⟩ := IsPrest.hasLift A f.op
  rw [kindle_here y w h,sparks_sheet]
  exact (kindle_here _ ((π P).map w) h c).symm

theorem burst_sheet (b : Prop) :
    burst (fun i => (M i).restrict (π P)) b = (burst M b).restrict (π P) := by
  refine Deco.Family.same_dec fun A => Deco.ext (sameDen (π P).view M A) ?_ rfl
  funext R f m
  change (fuel (fun i => (M i).restrict (π P)) A b).trust f m =
    (fuel M ((π P).obj A) b).trust f m
  dsimp [fuel,Flashes]
  simp_rw [kindle_sheet]

end Slice

section Views

variable [IsPrest E] [HaveComponent k] [HaveComponent l] {e : Retag k l}
  (v : View e D E) [IsDenseView v] (N : Markings E)

private theorem kindle_view (c : Component R) :
    Kindles (see v N) X f c ↔
      Kindles N (v.obj X) (e.via f) (e.component _ c) := by
  obtain ⟨y,w,-,h⟩ := IsPrest.hasLift X f.op
  rw [kindle_here y w h,sparks_view]
  exact (kindle_here _ (v.map w) (by rw [v.base_map,h]; rfl) _).symm

private theorem flashes_view (c : Component R) :
    Flashes (see v N) X f c ↔
      Flashes N (v.obj X) (e.via f) (e.component _ c) := by
  constructor
  · intro h x
    obtain ⟨a,h,k⟩ := h x
    refine ⟨a,h,?_⟩
    intro T
    obtain ⟨T,rfl⟩ := e.al_bijective.2 T
    intro g hg
    obtain ⟨g,rfl⟩ := e.via_bijective.2 g
    rw [← e.via_comp,← e.component_map,← kindle_view]
    exact k g hg
  · intro h x
    obtain ⟨a,h,k⟩ := h x
    refine ⟨a,h,fun g hg => ?_⟩
    rw [kindle_view,e.via_comp,e.component_map]
    exact k _ hg

theorem burst_view (b : Prop) :
    burst (see v N) b = (e.family (burst N b)).restrict v.position := by
  refine Deco.Family.same_dec fun X => Deco.ext (sameDen v N X) ?_ rfl
  funext R f m
  change (fuel (see v N) X b).trust f m = (fuel N (v.obj X) b).trust (e.via f) m
  dsimp [fuel]
  simp_rw [flashes_view,e.component_clock]
  rfl

end Views
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
