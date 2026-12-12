module

public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.An.Free
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Analytification of schemes

Introduces the analytic local rings `π.AOs x`, the sheaf `π.ASheaf s`, and the
natural maps from the algebraic sheaf and to the plotted holomorphic sheaf. All is
relative to a map `π : X ⟶ S`, on the complex analytic space `π.An s` over a
complex point `s`. This works in arbitrary generality, including nonreduced schemes.

The analytic local ring is universal among holomorphic rings receiving the algebraic
stalk, with fixed complex values and scalar on base germs. Equivalently it represents
infinitesimal/holomorphic points with specified center. The sheaf is defined entirely
via the criterion for a family of germs to be regular: locally it is an analytic function
of regular functions.

Analytification is functorial in morphisms of schemes, and even commutative squares.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence Analytic

namespace AlgebraicGeometry.Scheme.Hom

section

variable {X Y Z S T U : Scheme.{0}}
    (π : X ⟶ S) {s : S.pt ℂ}

theorem support_eq (x : π.An s) :
    π x.1.support = s.support :=
  congrArg pt.support x.2

def baseOs (x : π.An s) : S.Os s.support →+* X.Os x.1.support :=
  π.mapOs' _ _ (π.support_eq x)

theorem baseOs_raw (x : π.An s) (f : S.Raw) :
    π.baseOs x (f s.support) = π.rawMap f x.1.support :=
  (π.rawMap_apply' _ _ _ (π.support_eq x)).symm

theorem evalOs_baseOs (x : π.An s) (b : S.Os s.support) :
    x.1.evalOs (π.baseOs x b) = s.evalOs b := by
  obtain ⟨f,-,rfl⟩ := S.exists_regAt b
  rw [baseOs_raw]
  change x.1.eval (π.rawMap f) = s.eval f
  rw [← pt.eval_pt, x.2]

def anData (s : S.pt ℂ) : FreeHolData (S.Os s.support) X.𝒪 (π.anSupport s) where
  σ := π.baseOs
  c x := x.1.evalOs
  continuousAt x f hf :=
    (pt.continuousAt_eval (X.regAt_𝒪.mp hf)).comp continuousAt_subtype_val
  base x b := by
    obtain ⟨f,hf,rfl⟩ := S.exists_regAt b
    have hx : S.RegAt (π x.1.support) f := by rw [π.support_eq]; exact hf
    refine ⟨π.rawMap f,(hx.map π _).to𝒪, Eventually.of_forall fun z =>
      ⟨(π.baseOs_raw z f).symm, (π.evalOs_baseOs z _).trans (π.evalOs_baseOs x _).symm⟩⟩

open HolRing

/-- Stalk of the relative analytification. -/
def AOs (x : π.An s) := Free (π.baseOs x) x.1.evalOs

instance (x : π.An s) : CommRing (π.AOs x) := inferInstanceAs (CommRing (Free _ _))
instance (x : π.An s) : Algebra ℂ (π.AOs x) := inferInstanceAs (Algebra ℂ (Free _ _))
instance (x : π.An s) : HolRing (π.AOs x) := inferInstanceAs (HolRing (Free _ _))
instance (x : π.An s) : IsLocalRing (π.AOs x) := isLocalRing _

def anOs (x : π.An s) : X.Os x.1.support →+* π.AOs x := Free.ι _ _

@[simp] theorem value_anOs (x : π.An s) (r : X.Os x.1.support) :
    value (π.anOs x r) = x.1.evalOs r :=
  Free.value_ι _ _ _

instance (x : π.An s) : IsLocalHom (π.anOs x) where
  map_nonunit r h :=
    (isUnit_map_iff x.1.evalOs r).mp (π.value_anOs x r ▸ h.map value)

theorem anOs_base (x : π.An s) (b : S.Os s.support) :
    π.anOs x (π.baseOs x b) = algebraMap ℂ _ (s.evalOs b) :=
  (Free.ι_base _ _ _).trans (congrArg _ (π.evalOs_baseOs x b))

theorem hull_anOs (x : π.An s) : hull (Set.range (π.anOs x)) = ⊤ :=
  Free.hull_range _ _

/-- The relative analytification as a sheaf of rings. -/
@[implicit_reducible]
def ASheaf (s : S.pt ℂ) : RingSh (TopSite (π.An s)) :=
  { (π.anData s).sheaf with
    stalk := π.AOs
    instCommRing := inferInstance }

instance (x : π.An s) : Algebra ℂ (π.ASheaf s x) := inferInstanceAs (Algebra ℂ (π.AOs x))
instance (x : π.An s) : HolRing (π.ASheaf s x) := inferInstanceAs (HolRing (π.AOs x))
instance (x : π.An s) : IsLocalRing (π.ASheaf s x) := isLocalRing _

instance : (π.ASheaf s).IsHol := inferInstanceAs (π.anData s).sheaf.IsHol

instance (M : ModSh (π.ASheaf s)) (x : π.An s) : Module (π.AOs x) (M x) := M.instModule x

/-- The canonical map to the analytification, over the support map. -/
@[implicit_reducible]
def anUnit (s : S.pt ℂ) :
    RingSh.Map (TopSite.map (π.anSupport s)) X.𝒪 (π.ASheaf s) where
  stalk := π.anOs
  good := (π.anData s).unit.good

theorem anUnit_stalk (x : π.An s) : (π.anUnit s).stalk x = π.anOs x := rfl

def anRaw (s : S.pt ℂ) : X.Raw →+* (π.ASheaf s).Raw := (π.anUnit s).rawMap

theorem anRaw_apply (x : π.An s) (f : X.Raw) :
    π.anRaw s f x = π.anOs x (f x.1.support) := rfl

@[simp] theorem value_anRaw (x : π.An s) (f : X.Raw) :
    value (π.anRaw s f x) = x.1.eval f :=
  π.value_anOs x _

theorem anRaw_base (x : π.An s) (f : S.Raw) :
    π.anRaw s (π.rawMap f) x = algebraMap ℂ _ (s.eval f) := by
  rw [anRaw_apply, ← π.baseOs_raw, anOs_base]
  rfl

variable {ι : Type} [Fintype ι]

def anExpr (s : S.pt ℂ) (p : (ι → ℂ) → ℂ) (v : ι → X.Raw) : (π.ASheaf s).Raw :=
  fun x => op p (fun i => π.anRaw s (v i) x)

theorem regAt_anRaw {x : π.An s} {f : X.Raw} (h : X.RegAt x.1.support f) :
    (π.ASheaf s).RegAt x (π.anRaw s f) :=
  (π.anUnit s).regAt h.to𝒪

theorem regAt_anExpr {x : π.An s} {p : (ι → ℂ) → ℂ} {v : ι → X.Raw}
    (hv : ∀ i, X.RegAt x.1.support (v i)) (hp : AnalyticAt ℂ p (x.1.eval ∘ v)) :
    (π.ASheaf s).RegAt x (π.anExpr s p v) :=
  RingSh.IsHol.regAt_op (fun i => π.regAt_anRaw (hv i)) (by
    simp only [value_anRaw]
    exact hp)

theorem value_anExpr {x : π.An s} {p : (ι → ℂ) → ℂ} {v : ι → X.Raw}
    (hp : AnalyticAt ℂ p (x.1.eval ∘ v)) :
    value (π.anExpr s p v x) = p (x.1.eval ∘ v) :=
  (π.anData s).value_expr hp

theorem exists_anExpr {x : π.An s} (a : π.AOs x) :
    ∃ (κ : Type) (_ : Fintype κ) (v : κ → X.Raw) (p : (κ → ℂ) → ℂ),
      (∀ i, X.RegAt x.1.support (v i)) ∧ AnalyticAt ℂ p (x.1.eval ∘ v) ∧
        π.anExpr s p v x = a := by
  obtain ⟨κ,_,v,p,hv,hp,e⟩ := (π.anData s).exists_expr a
  exact ⟨κ, inferInstance, v, p, fun i => X.regAt_𝒪.mp (hv i), hp, e⟩

theorem ASheaf_regAt_iff {x : π.An s} {u : (π.ASheaf s).Raw} :
    (π.ASheaf s).RegAt x u ↔
      ∃ (κ : Type) (_ : Fintype κ) (v : κ → X.Raw) (p : (κ → ℂ) → ℂ),
        (∀ i, X.RegAt x.1.support (v i)) ∧ AnalyticAt ℂ p (x.1.eval ∘ v) ∧
          ∀ᶠ z : π.An s in 𝓝 x, π.anExpr s p v z = u z := by
  constructor
  · intro h
    obtain ⟨κ,_,v,p,hv,hp,e⟩ := π.exists_anExpr (u x)
    exact ⟨κ, inferInstance, v, p, hv, hp, (π.regAt_anExpr hv hp).eventuallyEq h e⟩
  · rintro ⟨κ,_,v,p,hv,hp,e⟩
    exact (π.regAt_anExpr hv hp).congr e

theorem holValues_ASheaf (s : S.pt ℂ) : (π.ASheaf s).HolValues :=
  (π.anData s).holValues (fun _ _ hf => π.regAt_eval (X.regAt_𝒪.mp hf))

/-- From the analytic sheaf to germs of functions on plots. -/
def anHol (s : S.pt ℂ) : (π.ASheaf s).Hom (HolSheaf (π.An s)) :=
  (π.holValues_ASheaf s).toHolSheaf

theorem anHol_isHol (s : S.pt ℂ) : (π.anHol s).IsHol :=
  (π.holValues_ASheaf s).toHolSheaf_isHol

def anHolOs (x : π.An s) : HolRing.Hom (π.AOs x) (HolOs x) :=
  ofIsHom _ (π.anHol_isHol s x)

theorem anHol_stalk (x : π.An s) : (π.anHol s).stalk x = (π.anHolOs x).toRingHom := rfl

theorem anHolOs_apply {x : π.An s} {u : (π.ASheaf s).Raw} (h : (π.ASheaf s).RegAt x u) :
    π.anHolOs x (u x) = holGerm x (fun z : π.An s => value (u z)) :=
  (π.holValues_ASheaf s).toHolSheaf_apply x u h

theorem anHolOs_anRaw {x : π.An s} {f : X.Raw} (h : X.RegAt x.1.support f) :
    π.anHolOs x (π.anRaw s f x) = holGerm x (fun z : π.An s => z.1.eval f) := by
  rw [π.anHolOs_apply (π.regAt_anRaw h)]
  simp only [value_anRaw]

/-- Composite map: algebraic to holomorphic. -/
@[implicit_reducible]
def anHolMap (s : S.pt ℂ) :
    RingSh.Map (TopSite.map (π.anSupport s)) X.𝒪 (HolSheaf (π.An s)) where
  stalk x := (π.anHolOs x).toRingHom.comp (π.anOs x)
  good := (π.anHol s).good.comp (π.anUnit s).good

theorem anHolMap_stalk (x : π.An s) :
    (π.anHolMap s).stalk x = (π.anHolOs x).toRingHom.comp (π.anOs x) := rfl

theorem anHolMap_apply {x : π.An s} {f : X.Raw} (h : X.RegAt x.1.support f) :
    (π.anHolMap s).rawMap f x = holGerm x (fun z : π.An s => z.1.eval f) :=
  π.anHolOs_anRaw h

@[simp] theorem value_anHolMap (x : π.An s) (r : X.Os x.1.support) :
    value ((π.anHolMap s).stalk x r) = x.1.evalOs r :=
  ((π.anHolOs x).value_apply _).trans (π.value_anOs x r)

section Universal

variable (x : π.An s)

section

variable {B C : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    [CommRing C] [Algebra ℂ C] [HolRing C]

instance (φ : HolRing.Hom B C) : IsLocalHom φ.toRingHom where
  map_nonunit b := (isUnit_map_iff φ b).mp

instance : IsLocalHom (value (A := B)).toRingHom where
  map_nonunit b := (isUnit_map_iff value b).mp

theorem AOs_ext {φ ψ : HolRing.Hom (π.AOs x) B}
    (h : ∀ r, φ (π.anOs x r) = ψ (π.anOs x r)) : φ = ψ :=
  Free.hom_ext h

theorem AOs_ext_raw {φ ψ : HolRing.Hom (π.AOs x) B}
    (h : ∀ f : X.Raw, X.RegAt x.1.support f →
      φ (π.anRaw s f x) = ψ (π.anRaw s f x)) : φ = ψ := by
  apply π.AOs_ext
  intro r
  obtain ⟨f,hf,rfl⟩ := X.exists_regAt r
  exact h f hf

variable (u : X.Os x.1.support →+* B)
    (hv : ∀ r, value (u r) = x.1.evalOs r)
    (hb : ∀ b, u (π.baseOs x b) = algebraMap ℂ _ (s.evalOs b))

def liftAOs : HolRing.Hom (π.AOs x) B :=
  Free.lift _ _ u hv (fun b => (hb b).trans (by rw [π.evalOs_baseOs]))

@[simp] theorem liftAOs_anOs (r) : π.liftAOs x u hv hb (π.anOs x r) = u r :=
  Free.lift_ι ..

end

/-- Universal analytic point. -/
def anJet : X.pt (π.AOs x) := (X.ptOs x.1.support).map (π.anOs x)

@[simp] theorem support_anJet : (π.anJet x).support = x.1.support := by
  rw [anJet, pt.support_map, pt.support_ptOs]

theorem eval_anJet (f : X.Raw) : (π.anJet x).eval f = π.anRaw s f x := by
  rw [anJet, pt.eval_map, pt.eval_ptOs]
  rfl

@[simp] theorem value_anJet : (π.anJet x).map value.toRingHom = x.1 := by
  have e : value.toRingHom.comp (π.anOs x) = x.1.evalOs := RingHom.ext (π.value_anOs x)
  rw [anJet,pt.map_map,e,pt.ptOs_map_evalOs]

@[simp] theorem pt_anJet : π.pt (π.anJet x) = s.map (algebraMap ℂ _) := by
  apply pt.eq_of_eval
  · rw [pt.support_pt, support_anJet, support_eq, pt.support_map]
  · intro f
    rw [pt.eval_pt, eval_anJet, anRaw_base,pt.eval_map]
    rfl

variable {B : Type} [CommRing B] [Algebra ℂ B] [HolRing B]

theorem anJet_ext {φ ψ : HolRing.Hom (π.AOs x) B}
    (h : (π.anJet x).map φ.toRingHom = (π.anJet x).map ψ.toRingHom) : φ = ψ := by
  have := isLocalRing B
  apply π.AOs_ext_raw
  intro f _
  have := congrArg (fun z => z.eval f) h
  simp only [pt.eval_map,eval_anJet] at this
  exact this

variable (z : X.pt B) (hc : z.map value.toRingHom = x.1)
  (hz : π.pt z = s.map (algebraMap ℂ _))

include hc hz in
theorem exists_liftJet :
    ∃ φ : HolRing.Hom (π.AOs x) B, (π.anJet x).map φ.toRingHom = z := by
  have := isLocalRing B
  have e : z.support = x.1.support := by rw [← hc,pt.support_map]
  let u := z.evalOs' _ e
  have hv (r) : value (u r) = x.1.evalOs r := by
    obtain ⟨f,-,rfl⟩ := X.exists_regAt r
    rw [show u _ = z.eval f from (z.eval_def' _ e f).symm]
    change value.toRingHom (z.eval f) = x.1.eval f
    rw [← pt.eval_map,hc]
  have hb (b) : u (π.baseOs x b) = algebraMap ℂ _ (s.evalOs b) := by
    obtain ⟨f,-,rfl⟩ := S.exists_regAt b
    rw [π.baseOs_raw, show u _ = z.eval (π.rawMap f) from (z.eval_def' _ e _).symm,
      ← pt.eval_pt,hz,pt.eval_map]
    rfl
  let φ := π.liftAOs x u hv hb
  have h : φ.toRingHom.comp (π.anOs x) = u := RingHom.ext (π.liftAOs_anOs x u hv hb)
  refine ⟨φ, ?_⟩
  rw [anJet,pt.map_map,h]
  exact z.ptOs_map_evalOs' _ e

/-- Universal property, point-valued form. -/
def liftJet : HolRing.Hom (π.AOs x) B :=
  (π.exists_liftJet x z hc hz).choose

theorem map_liftJet : (π.anJet x).map (π.liftJet x z hc hz).toRingHom = z :=
  (π.exists_liftJet x z hc hz).choose_spec

theorem liftJet_anRaw [IsLocalRing B] (f : X.Raw) :
    π.liftJet x z hc hz (π.anRaw s f x) = z.eval f := by
  have := congrArg (fun y => y.eval f) (π.map_liftJet x z hc hz)
  rw [pt.eval_map,eval_anJet] at this
  exact this

end Universal

end

variable {X Y Z S T U : Scheme.{0}} (f : X ⟶ Y)
    {π : X ⟶ S} {s : S.pt ℂ} {ρ : Y ⟶ T} {σ : Z ⟶ U} {t : T.pt ℂ} {u : U.pt ℂ}
    (g : S ⟶ T) (w : f ≫ ρ = π ≫ g)

section Stalk

variable (x : π.An s) (y : ρ.An t) (e : f.pt x.1 = y.1)

/-- Stalk map over a commutative square, with chosen target point. -/
def mapAOs : HolRing.Hom (ρ.AOs y) (π.AOs x) := by
  have ht : g.pt s = t := by
    rw [← x.2, ← pt.pt_comp, ← w, pt.pt_comp, e, y.2]
  exact ρ.liftJet y (f.pt (π.anJet x))
    (by rw [← pt.pt_map,value_anJet,e])
    (by rw [← pt.pt_comp,w,pt.pt_comp,pt_anJet,pt.pt_map,ht])

theorem mapAOs_jet :
    (ρ.anJet y).map (f.mapAOs g w x y e).toRingHom = f.pt (π.anJet x) :=
  by unfold mapAOs; rw [map_liftJet]

theorem mapAOs_anRaw (v : Y.Raw) :
    f.mapAOs g w x y e (ρ.anRaw t v y) = π.anRaw s (f.rawMap v) x := by
  unfold mapAOs
  rw [liftJet_anRaw, pt.eval_pt, eval_anJet]

theorem mapAOs_anOs (r : Y.Os y.1.support) :
    f.mapAOs g w x y e (ρ.anOs y r) =
      π.anOs x (f.mapOs' _ _ (congrArg pt.support e) r) := by
  obtain ⟨v,-,rfl⟩ := Y.exists_regAt r
  erw [← f.rawMap_apply']
  exact f.mapAOs_anRaw g w x y e _

theorem mapAOs_congr {f' : X ⟶ Y} {g' : S ⟶ T}
    (w' : f' ≫ ρ = π ≫ g') (e' : f'.pt x.1 = y.1) (h : f = f') :
    f.mapAOs g w x y e = f'.mapAOs g' w' x y e' := by
  apply ρ.AOs_ext_raw
  intro v _
  rw [mapAOs_anRaw,mapAOs_anRaw,h]

theorem mapAOs_id (x : π.An s) :
    mapAOs (𝟙 X) (𝟙 S) (by simp) x x (pt.pt_id _) = HolRing.Hom.id _ := by
  apply π.AOs_ext_raw
  intro v _
  rw [mapAOs_anRaw,id_rawMap]
  rfl

theorem mapAOs_comp
    (f' : Y ⟶ Z) (g' : T ⟶ U) (w' : f' ≫ σ = ρ ≫ g')
    (z : σ.An u) (e' : f'.pt y.1 = z.1) :
    (f ≫ f').mapAOs (g ≫ g')
      (by rw [Category.assoc,w',← Category.assoc,w,Category.assoc])
      x z (by rw [pt.pt_comp,e,e']) =
      (f.mapAOs g w x y e).comp (f'.mapAOs g' w' y z e') := by
  apply σ.AOs_ext_raw
  intro v _
  rw [HolRing.Hom.comp_apply,mapAOs_anRaw,mapAOs_anRaw,mapAOs_anRaw,comp_rawMap]
  rfl

end Stalk

section Square

variable (h : g.pt s = t)

@[implicit_reducible]
def mapASheafSq : RingSh.Map (TopSite.map ⟨_, f.continuous_anSq g w h⟩)
    (ρ.ASheaf t) (π.ASheaf s) where
  stalk x := (f.mapAOs g w x _ rfl).toRingHom
  good := by
    apply Sheets.map_pull_iff.mpr
    intro x v hv
    apply (ρ.anData t).map_regAt (T := π.ASheaf s) (f.continuous_anSq g w h).continuousAt
      (fun x => f.mapAOs g w x _ rfl) _ hv
    intro p hp
    exact (π.regAt_anRaw ((Y.regAt_𝒪.mp hp).map f _)).congr
      (Eventually.of_forall fun z => (f.mapAOs_anRaw g w z (f.anSq g w h z) rfl p).symm)

theorem mapASheafSq_stalk (x : π.An s) :
    (f.mapASheafSq g w h).stalk x =
      (f.mapAOs g w x (f.anSq g w h x) rfl).toRingHom :=
  rfl

theorem mapASheafSq_stalk' (x : π.An s) (y : ρ.An t) (e : f.anSq g w h x = y) :
    (f.mapASheafSq g w h).stalk' x y e =
      (f.mapAOs g w x y (congrArg Subtype.val e)).toRingHom := by subst y; rfl

theorem mapASheafSq_isHol : (f.mapASheafSq g w h).IsHol :=
  fun x => (f.mapAOs g w x (f.anSq g w h x) rfl).isHom

theorem mapASheafSq_anRaw (v : Y.Raw) :
    (f.mapASheafSq g w h).rawMap (ρ.anRaw t v) = π.anRaw s (f.rawMap v) :=
  funext (fun x => f.mapAOs_anRaw g w x (f.anSq g w h x) rfl v)

theorem anUnit_naturality (v : Y.Raw) :
    (f.mapASheafSq g w h).rawMap ((ρ.anUnit t).rawMap v) =
      (π.anUnit s).rawMap (f.map𝒪.rawMap v) :=
  f.mapASheafSq_anRaw g w h v

theorem anHolOs_naturality (x : π.An s) :
    (π.anHolOs x).comp (f.mapAOs g w x (f.anSq g w h x) rfl) =
      (HolOs.pull _ (f.regAt_anSq g w h x)).comp (ρ.anHolOs _) := by
  apply ρ.AOs_ext_raw
  intro v hv
  change π.anHolOs x (f.mapAOs g w x (f.anSq g w h x) rfl
    (ρ.anRaw t v (f.anSq g w h x))) =
    HolOs.pull _ (f.regAt_anSq g w h x)
      (ρ.anHolOs (f.anSq g w h x) (ρ.anRaw t v (f.anSq g w h x)))
  erw [mapAOs_anRaw, ρ.anHolOs_anRaw hv,
    HolOs.pull_holGerm _ _ (ρ.regAt_eval hv), π.anHolOs_anRaw (hv.map f _)]
  exact congrArg (holGerm x) (funext fun _ => (pt.eval_pt ..).symm)

theorem anHol_naturality (v : (ρ.ASheaf t).Raw) :
    (π.anHol s).rawMap ((f.mapASheafSq g w h).rawMap v) =
      (HolSheaf.map ⟨_, f.continuous_anSq g w h⟩ (f.regAt_anSq g w h)).rawMap
        ((ρ.anHol t).rawMap v) :=
  funext fun x => DFunLike.congr_fun (f.anHolOs_naturality g w h x) (v _)

theorem anHolMap_naturality (v : Y.Raw) :
    (HolSheaf.map ⟨_, f.continuous_anSq g w h⟩ (f.regAt_anSq g w h)).rawMap
        ((ρ.anHolMap t).rawMap v) =
      (π.anHolMap s).rawMap (f.map𝒪.rawMap v) :=
  (f.anHol_naturality g w h ((ρ.anUnit t).rawMap v)).symm.trans
    (congrArg (π.anHol s).rawMap (f.anUnit_naturality g w h v))

theorem mapASheafSq_id (v : (π.ASheaf s).Raw) :
    (mapASheafSq (𝟙 X) (𝟙 S) (π := π) (ρ := π) (by simp) (pt.pt_id s)).rawMap v = v := by
  funext x
  rw [RingSh.Map.rawMap_apply' _ _ x x (Subtype.ext (pt.pt_id _)), mapASheafSq_stalk',
    mapAOs_id]
  rfl

theorem mapASheafSq_comp (f' : Y ⟶ Z) (g' : T ⟶ U) (w' : f' ≫ σ = ρ ≫ g')
    (h' : g'.pt t = u) (v : (σ.ASheaf u).Raw) :
    ((f ≫ f').mapASheafSq (g ≫ g') (π := π)
      (by rw [Category.assoc,w',← Category.assoc,w,Category.assoc])
      (by rw [pt.pt_comp,h,h'])).rawMap v =
      (f.mapASheafSq g w h).rawMap ((f'.mapASheafSq g' w' h').rawMap v) := by
  funext x
  let y := f.anSq g w h x
  let z := f'.anSq g' w' h' y
  rw [RingSh.Map.rawMap_apply' _ _ x z (Subtype.ext (pt.pt_comp ..)),
    mapASheafSq_stalk']
  exact DFunLike.congr_fun (f.mapAOs_comp g w x y rfl f' g' w' z rfl) (v z)

end Square

section Triangle

variable {π' : Y ⟶ S} (e : f ≫ π' = π)

@[implicit_reducible]
def mapASheaf : RingSh.Map (TopSite.map ⟨_, f.continuous_an (s := s) e⟩)
    (π'.ASheaf s) (π.ASheaf s) :=
  f.mapASheafSq (𝟙 S) (by simpa using e) (pt.pt_id s)

theorem mapASheaf_stalk (x : π.An s) :
    (f.mapASheaf e).stalk x =
      (f.mapAOs (𝟙 S) (by simpa using e) x (f.an e x) rfl).toRingHom :=
  rfl

theorem mapASheaf_stalk' (x : π.An s) (y : π'.An s) (h : f.an e x = y) :
    (f.mapASheaf e).stalk' x y h =
      (f.mapAOs (𝟙 S) (by simpa using e) x y (congrArg Subtype.val h)).toRingHom := by
  subst y; rfl

theorem mapASheaf_isHol : (f.mapASheaf (s := s) e).IsHol :=
  f.mapASheafSq_isHol (𝟙 S) (by simpa using e) (pt.pt_id s)

theorem mapASheaf_anRaw (v : Y.Raw) :
    (f.mapASheaf e).rawMap (π'.anRaw s v) = π.anRaw s (f.rawMap v) :=
  f.mapASheafSq_anRaw (𝟙 S) (by simpa using e) (pt.pt_id s) v

end Triangle

section JetPts
open HolRing

variable {B : Type} [CommRing B] [Algebra ℂ B] [HolRing B]

/-- The `B`-point associated to a holomorphic ring hom on the analytic stalk. -/
def jetPt (π : X ⟶ S) {s : S.pt ℂ} {x : π.An s} (φ : HolRing.Hom (π.AOs x) B) :
    X.pt B :=
  (π.anJet x).map φ.toRingHom

variable {x : π.An s}

theorem jetPt_injective :
    Function.Injective (π.jetPt (x := x) (B := B)) :=
  fun _ _ => π.anJet_ext x

theorem value_jetPt (φ : HolRing.Hom (π.AOs x) B) :
    (π.jetPt φ).map value.toRingHom = x.1 := by
  have : value.toRingHom.comp φ.toRingHom = value.toRingHom := RingHom.ext φ.value_apply
  rw [jetPt,pt.map_map,this,value_anJet]

theorem pt_jetPt (φ : HolRing.Hom (π.AOs x) B) :
    π.pt (π.jetPt φ) = s.map (algebraMap ℂ _) := by
  have : φ.toRingHom.comp (algebraMap ℂ _) = algebraMap ℂ _ :=
    RingHom.ext φ.toAlgHom.commutes
  rw [jetPt,pt.pt_map,pt_anJet,pt.map_map,this]

theorem jetPt_comp_mapAOs (y : ρ.An t) (e : f.pt x.1 = y.1)
    (φ : HolRing.Hom (π.AOs x) B) :
    ρ.jetPt (φ.comp (f.mapAOs g w x y e)) = f.pt (π.jetPt φ) := by
  rw [jetPt,jetPt,pt.pt_map,← f.mapAOs_jet g w x y e,pt.map_map]
  rfl

theorem mapAOs_bijective_of (y : ρ.An t) (e : f.pt x.1 = y.1)
    (h : ∀ (C : Type) [CommRing C] [Algebra ℂ C] [HolRing C] (v : Y.pt C),
      v.map value.toRingHom = y.1 → ρ.pt v = t.map (algebraMap ℂ _) →
        ∃! z : X.pt C, z.map value.toRingHom = x.1 ∧ π.pt z = s.map (algebraMap ℂ _) ∧
          f.pt z = v) :
    Function.Bijective (f.mapAOs g w x y e) := by
  let p := f.mapAOs g w x y e
  obtain ⟨z,⟨hz,hz',hf⟩,-⟩ := h _ _ (ρ.value_anJet y) (ρ.pt_anJet y)
  let q := π.liftJet x z hz hz'
  have hq : π.jetPt q = z := π.map_liftJet ..
  have hl : q.comp p = HolRing.Hom.id _ := by
    apply jetPt_injective
    rw [jetPt_comp_mapAOs,hq,hf]
    exact (pt.map_id _).symm
  have hr : p.comp q = HolRing.Hom.id _ := by
    have eq : (p.comp q).comp p = (HolRing.Hom.id _).comp p :=
      (congrArg p.comp hl).trans (by ext; rfl)
    have eq' := congrArg ρ.jetPt eq
    rw [jetPt_comp_mapAOs,jetPt_comp_mapAOs] at eq'
    apply jetPt_injective
    refine (h _ _ ?_ ?_).unique ⟨value_jetPt _,pt_jetPt _,eq'⟩
      ⟨value_jetPt _,pt_jetPt _,rfl⟩
    · rw [← f.jetPt_comp_mapAOs g w y e,value_jetPt]
    · rw [← f.jetPt_comp_mapAOs g w y e,pt_jetPt]
  exact ⟨(show Function.LeftInverse q p from DFunLike.congr_fun hl).injective,
    fun b => ⟨q b, DFunLike.congr_fun hr b⟩⟩

end JetPts

theorem _root_.CategoryTheory.IsPullback.mapAOs_bijective
    {f : X ⟶ Y} {g : S ⟶ T} (pb : IsPullback f π ρ g)
    (x : π.An s) (y : ρ.An t) (e : f.pt x.1 = y.1) :
    Function.Bijective (f.mapAOs g pb.w x y e) := by
  apply mapAOs_bijective_of
  intro C _ _ _ v hv hρ
  have ht : g.pt s = t := by rw [← x.2, ← pt.pt_comp, ← pb.w, pt.pt_comp,e,y.2]
  let b := s.map (algebraMap ℂ C)
  have he : ρ.pt v = g.pt b := by rw [hρ,pt.pt_map,ht]
  let z : X.pt C := ⟨pb.lift _ _ (congrArg pt.hom he)⟩
  have h₁ : f.pt z = v := pt.ext (pb.lift_fst ..)
  have h₂ : π.pt z = b := pt.ext (pb.lift_snd ..)
  refine ⟨z,⟨?_,h₂,h₁⟩,fun z' hz' => pt.ext (pb.hom_ext
    (congrArg pt.hom (hz'.2.2.trans h₁.symm))
    (congrArg pt.hom (hz'.2.1.trans h₂.symm)))⟩
  apply pb.isEmbedding_pt.injective
  apply Prod.ext
  · dsimp only
    rw [pt.pt_map,h₁,hv,e]
  · dsimp only
    rw [pt.pt_map,h₂,x.2]
    have : HolRing.value.toRingHom.comp (algebraMap ℂ C) = RingHom.id ℂ :=
      RingHom.ext (HolRing.value.commutes)
    rw [pt.map_map,this,pt.map_id]

theorem _root_.CategoryTheory.IsPullback.mapASheafSq_bijective
    {f : X ⟶ Y} {g : S ⟶ T} (pb : IsPullback f π ρ g)
    (h : g.pt s = t) (x : π.An s) :
    Function.Bijective ((f.mapASheafSq g pb.w h).stalk x) :=
  pb.mapAOs_bijective x (f.anSq g pb.w h x) rfl

theorem mapASheaf_bijective_open [IsOpenImmersion f] {π' : Y ⟶ S}
    (e : f ≫ π' = π) (x : π.An s) :
    Function.Bijective ((f.mapASheaf e).stalk x) := by
  apply f.mapAOs_bijective_of (𝟙 S) (by simpa using e) (x := x) (f.an e x) rfl
  intro C _ _ _ v hv hρ
  have := HolRing.isLocalRing C
  have he : v ∈ Set.range f.pt := by
    rw [pt.mem_range_pt_iff, ← v.support_map HolRing.value.toRingHom,hv]
    exact ⟨_,rfl⟩
  obtain ⟨z,rfl⟩ := he
  exact ⟨z,⟨f.pt_injective ((pt.pt_map ..).trans hv), by rw [← e]; exact hρ, rfl⟩,
    fun _ h => f.pt_injective h.2.2⟩

open HolRing

theorem mapAOs_surjective_of
    (x : π.An s) (y : ρ.An t) (e : f.pt x.1 = y.1)
    (h : Function.Surjective (f.mapOs x.1.support)) :
    Function.Surjective (f.mapAOs g w x y e) := by
  have hr : (hull (Set.range (π.anOs x)) : Set _) ⊆ Set.range (f.mapAOs g w x y e) := by
    apply hull_min _ (f.mapAOs g w x y e).opClosed_range
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := h a
    obtain ⟨v,-,rfl⟩ := Y.exists_regAt b
    exact ⟨_,f.mapAOs_anRaw g w x y e v⟩
  rw [π.hull_anOs] at hr
  exact fun _ => hr trivial

theorem mapAOs_surjective [SurjectiveOnStalks f]
    (x : π.An s) (y : ρ.An t) (e : f.pt x.1 = y.1) :
    Function.Surjective (f.mapAOs g w x y e) :=
  f.mapAOs_surjective_of g w x y e (f.stalkMap_surjective _)

end AlgebraicGeometry.Scheme.Hom
