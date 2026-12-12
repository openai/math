module

public import OAI.NumberTheory.Transcendence.Deep.Et.SchPair
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Comparison of the sheaf definition of relative cohomology with the fiber

Let `i : Y ⟶ X` be a closed immersion and take constant coefficients R. On X
we use the natural short exact sequence

    0 → bang → constant → boundary → 0

of sheaf complexes in degree zero. The right term is presented by the quotient
and identifies with the pushforward of the constant sheaf. Compare the cohomology
of bang (our `Et.SchPair`) to the cohomology computed by the fiber (or shifted cone):

    fiber (RΓ(X,R) → RΓ(Y,R))

used for `Cell.pair`. We change coefficients, pull back, and track the connecting
map. In particular, the convention in `Cell` uses the sign that goes with the
*differential* of a lift, with no sign in that formula.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Et.SchPair

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

universe u
variable (P : SchPair) (R : Type u) [Ring R]
    {Y : Scheme.{0}} (f : Y ⟶ P.X) (e : Set.range f = P.boundary)

abbrev sub := P.bangSub (coeff R P.X)

abbrev quotient := (P.sub R).quot

def quotientArrow (e : Set.range f = P.boundary) :
    (P.quotient R).Arrow (coeff R Y) :=
  (P.sub R).descArrow (.const (EtSite.map f) (.id _))
    fun p _ _ h => h (not_not.mpr (e ▸ Set.mem_range_self p.center))

lemma quotientArrow_π :
    (P.quotientArrow R f e).comp (P.sub R).π.arrow = .const (EtSite.map f) (.id _) :=
  (P.sub R).descArrow_π ..

lemma quotientArrow_base : (P.quotientArrow R f e).base = EtSite.map f := rfl

lemma quotient_outside (p : P.X.GeomPt) (hp : p.center ∉ P.boundary)
    (i : ℤ) : Subsingleton (((P.quotient R).stalk p).E i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := (P.sub R).π_surjective p i x
  obtain ⟨x, rfl⟩ := P.bang_ι_surjective (coeff R P.X) hp i x
  exact congrArg (fun u => (CxSh.Hom.app u p).f i x) (P.sub R).π_ι

lemma quotientArrow_bijective : (P.quotientArrow R f e).IsPull := by
  intro y i
  let x := y.push f
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := (P.sub R).π_surjective x i a
    obtain ⟨b, rfl⟩ := (P.sub R).π_surjective x i b
    exact congrArg _ (show a = b from h)
  · exact fun a => ⟨((P.sub R).π.app x).f i a, rfl⟩

def quotientToPush (e : Set.range f = P.boundary) :
    (P.quotient R).Hom ((EtSite.map f).pushCx (coeff R Y)) :=
  (EtSite.map f).adjoint (P.quotientArrow R f e) rfl

lemma counit_quotientToPush :
    ((EtSite.map f).counitCx (coeff R Y)).comp (P.quotientToPush R f e).arrow =
      P.quotientArrow R f e :=
  (EtSite.map f).counit_adjoint _ rfl

section BC
variable [IsClosedImmersion f] [EtIntegralBC.{u}]

lemma quotientToPush_bijective (p : P.X.GeomPt) (i : ℤ) :
    Function.Bijective (((P.quotientToPush R f e).app p).f i) := by
  by_cases hp : p.center ∈ Set.range f
  · obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom f
      (by rintro _ ⟨_,rfl⟩; simpa)
    let t : p.Lift f := ⟨g,hg⟩
    obtain ⟨y,rfl⟩ : ∃ y : Y.GeomPt, y.push f = p := ⟨_, t.push_up⟩
    have h := P.quotientArrow_bijective R f e
    rw [← counit_quotientToPush] at h
    exact ((EtIntegralBC.counit f (coeff R Y) y i).of_comp_iff' _).mp (h y i)
  · have := EtIntegralBC.outside f (coeff R Y) hp i
    have := P.quotient_outside R p (e ▸ hp) i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma qiso_quotientArrow :
    (P.quotientArrow R f e).rg.Qiso := by
  rw [← counit_quotientToPush, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]
  have hb : (coeff R Y).BoundedBelow := ⟨_, coeff_isGE R Y⟩
  have h : (P.quotientToPush R f e).Qiso :=
    fun p => Cx.Hom.qiso_of_bijective _ (P.quotientToPush_bijective R f e p)
  exact ((EtSite.map f).counit_rg_qiso_of_pushToR hb (EtIntegralBC.pushToR f hb)).comp h.rg

end BC

lemma quotientArrow_square :
    (pull R f).comp (.id _) =
      (P.quotientArrow R f e).rg.comp (P.sub R).π.rg := by
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, quotientArrow_π, Cx.Hom.comp_id]; rfl

include e in
lemma pull_ι_zero :
    (pull R f).comp (P.sub R).ι.rg = 0 := by
  rw [← Cx.Hom.comp_id (pull R f), P.quotientArrow_square R f e,
    Cx.Hom.comp_assoc, ← CxSh.Hom.rg_comp, (P.sub R).π_ι,
    CxSh.Hom.rg_zero, Cx.Hom.comp_zero]

/-- The comparison is the strict map to the fiber, with zero nullhomotopy. -/
def toFiber (e : Set.range f = P.boundary) :
    (P.F R).Rsections ⟶ₖ Cx.fiber (pull R f) :=
  Cx.fiber.lift _ (Cx.Homotopy.ofEq (P.pull_ι_zero R f e))

lemma toFiber_f_apply {i : ℤ} (x) :
    (P.toFiber R f e).f i x = Cx.fiber.mk ((P.sub R).ι.rg.f i x) 0 := rfl

lemma π_toFiber : (Cx.fiber.π _).comp (P.toFiber R f e) = (P.sub R).ι.rg := rfl

lemma toFiber_linear [Fact ((pull R f).Linear R)] :
    (P.toFiber R f e).Linear R := by
  intro i r x
  rw [toFiber_f_apply, toFiber_f_apply, (P.sub R).linear_ι.rg]
  ext <;> simp

lemma toFiber_eq :
    P.toFiber R f e =
      (Cx.fiber.map _ _ (P.quotientArrow_square R f e)).comp
        (P.sub R).shortExact.rg.toFiber := by
  refine Cx.Hom.ext fun _ _ => Cx.fiber.ext rfl ?_
  simp [toFiber_f_apply]

lemma qiso_toFiber [IsClosedImmersion f] [EtIntegralBC.{u}] :
    (P.toFiber R f e).Qiso := by
  rw [toFiber_eq]
  exact (Cx.fiber.qiso_map _ Cx.Hom.qiso_id (P.qiso_quotientArrow R f e)).comp
    (P.sub R).shortExact.rg.qiso_toFiber

lemma toFiber_δ {i j : ℤ} (h : i+1=j) (x) :
    (P.toFiber R f e).H j ((P.sub R).shortExact.rg.δ h x) =
      Cx.fiber.δ (pull R f) h ((P.quotientArrow R f e).rg.H i x) := by
  rw [toFiber_eq, Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.ShortExact.toFiber_δ,
    ← Cx.fiber.naturality]

section Natural
variable {P f} {Q : SchPair} {Y' : Scheme.{0}} {g : Y' ⟶ Q.X}
    (e : Set.range f = P.boundary) (e' : Set.range g = Q.boundary)

lemma Hom.toFiber_map (a : P.Hom Q) (b : Y ⟶ Y') (w : b ≫ g = f ≫ a.map) :
    (P.toFiber R f e).comp (a.arrow R).rg =
      (Cx.fiber.map (Et.pull R a.map) (Et.pull R b)
        (by rw [← pull_comp, ← pull_comp, w])).comp (Q.toFiber R g e') := by
  have hx : (P.sub R).ι.rg.comp (a.arrow R).rg =
      (Et.pull R a.map).comp (Q.sub R).ι.rg := by
    rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, Et.pull, ← CxSh.Arrow.rg_comp,
      ← CxSh.Arrow.rg_comp, Hom.arrow, CxSh.Arrow.ι_restrict]
  refine Cx.Hom.ext fun _ _ => Cx.fiber.ext ?_ ?_
  · exact Cx.Hom.congr_f hx _
  · simp [toFiber_f_apply]

variable {R} {T : Type*} [Ring T]

lemma toFiber_post (a : R →+ T) :
    (P.toFiber T f e).comp (P.postMap a).rg =
      (Cx.fiber.map (Et.post P.X a) (Et.post Y a)
        (post_pull a f).symm).comp (P.toFiber R f e) := by
  have hx : (P.sub T).ι.rg.comp (P.postMap a).rg =
      (Et.post P.X a).comp (P.sub R).ι.rg := by
    rw [Et.post, ← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]; rfl
  refine Cx.Hom.ext fun _ _ => Cx.fiber.ext ?_ ?_
  · exact Cx.Hom.congr_f hx _
  · simp [toFiber_f_apply]

end Natural

/-! ## Comparison with the Pair Cell -/

section CellBoth

variable {X : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f]

abbrev ofClosed : SchPair where
  X := X
  boundary := Set.range f
  closed := f.isClosedEmbedding.isClosed_range

abbrev ofSquare {X' Y' : Scheme.{0}}
    (g : Y' ⟶ X') [IsClosedImmersion g] (a : X ⟶ X') (b : Y ⟶ Y')
    (w : b ≫ g = f ≫ a) :
    (ofClosed f).Hom (ofClosed g) :=
  ⟨a, by rintro _ ⟨y,rfl⟩; exact ⟨b y, congrArg (· y) w⟩⟩

end CellBoth

section Diagram

variable {D : Type*} [Category* D]
    {d c : D} (F : D ⥤ Scheme.{0}) (j : d ⟶ c)
    [IsClosedImmersion (F.map j)]

abbrev pair := ofClosed (F.map j)

def toCell :
    ((pair F j).F R).Rsections ⟶ₖ (Cell.pair j).CEX F R :=
  (Cell.cohPairIso (via F R) j).inv.comp ((pair F j).toFiber R (F.map j) rfl)

lemma pairIso_toCell :
    (Cell.cohPairIso (via F R) j).hom.comp (toCell R F j) =
      (pair F j).toFiber R (F.map j) rfl := by
  refine Cx.Hom.ext fun _ x => ?_
  exact Cx.iso_inv_hom_apply (Cell.cohPairIso (via F R) j) _

lemma qiso_toCell [EtIntegralBC.{u}] : (toCell R F j).Qiso :=
  (Cx.iso_qiso (Cell.cohPairIso (via F R) j).symm).comp ((pair F j).qiso_toFiber R _ rfl)

lemma linear_toCell : (toCell R F j).Linear R := by
  have h : Fact ((pull R (F.map j)).Linear R) := ⟨pull_linear R R _⟩
  have : Fact (((via F R).map j.op).Linear R) := h
  exact (Cx.linear_iso_inv _ (Cell.cohPairIso_linear (via F R) R j)).comp
    ((pair F j).toFiber_linear R _ rfl)

lemma val_toCell_inr {i : ℤ} (x) :
    ((toCell R F j).f i x).val (.inr ()) i =
      ((pair F j).sub R).ι.rg.f i x := by
  exact congrArg Cx.fiber.fst (Cx.Hom.congr_f (pairIso_toCell R F j) x)

lemma val_toCell_inl {i : ℤ} (x) :
    ((toCell R F j).f i x).val (.inl ()) (i-1) = 0 := by
  exact congrArg Cx.fiber.snd (Cx.Hom.congr_f (pairIso_toCell R F j) x)

private lemma cancel {K L : Cx} {H : Cx} (e : K ≅ L)
    {f g : H ⟶ₖ K} (h : e.hom.comp f = e.hom.comp g) : f = g :=
  Cx.Hom.ext fun i x => (Cx.iso_bijective e i).1 (Cx.Hom.congr_f h x)

variable {R} in
lemma toCell_post {T : Type*} [Ring T] (a : R →+ T) :
    (toCell T F j).comp ((pair F j).postMap a).rg =
      ((Cell.pair j).cohNat (viaPost F a)).comp (toCell R F j) := by
  apply cancel (Cell.cohPairIso (via F T) j)
  rw [← Cx.Hom.comp_assoc, pairIso_toCell, ← Cx.Hom.comp_assoc _ ((Cell.pair j).cohNat _),
    Cell.cohPairIso_nat, Cx.Hom.comp_assoc, pairIso_toCell]
  exact toFiber_post rfl a

variable {d' c' : D} (j' : d' ⟶ c') [IsClosedImmersion (F.map j')]
    (b : d ⟶ d') (a : c ⟶ c') (w : b ≫ j' = j ≫ a)

abbrev pairMap (w : b ≫ j' = j ≫ a) : (pair F j).Hom (pair F j') :=
  ofSquare _ _ (F.map a) (F.map b) (by rw [← F.map_comp, ← F.map_comp, w])

lemma toCell_pairMap :
    (toCell R F j).comp ((pairMap F j j' b a w).arrow R).rg =
      (Cell.pull (via F R) (Cell.pairMap j j' b a w)).comp (toCell R F j') := by
  apply cancel (Cell.cohPairIso (via F R) j)
  rw [← Cx.Hom.comp_assoc, pairIso_toCell, ← Cx.Hom.comp_assoc _ (Cell.pull _ _),
    Cell.cohPairIso_naturality, Cx.Hom.comp_assoc, pairIso_toCell]
  exact Hom.toFiber_map R rfl rfl (pairMap F j j' b a w) (F.map b)
    (show F.map b ≫ F.map j' = F.map j ≫ F.map a by
      rw [← F.map_comp, ← F.map_comp, w])

section Nat
variable {F} {G : D ⥤ Scheme.{0}} [IsClosedImmersion (G.map j)] (m : F ⟶ G)

abbrev pairNat : (pair F j).Hom (pair G j) :=
  ofSquare _ _ _ _ (m.naturality j).symm

lemma toCell_pairNat :
    (toCell R F j).comp ((pairNat j m).arrow R).rg =
      ((Cell.pair j).cohNat (viaPull R m)).comp (toCell R G j) := by
  apply cancel (Cell.cohPairIso (via F R) j)
  rw [← Cx.Hom.comp_assoc, pairIso_toCell, ← Cx.Hom.comp_assoc _ ((Cell.pair j).cohNat _),
    Cell.cohPairIso_nat, Cx.Hom.comp_assoc, pairIso_toCell]
  exact Hom.toFiber_map R rfl rfl (pairNat j m) (m.app d) (m.naturality j).symm

end Nat

def pairCellMap (i : ℤ) : (pair F j).H R i →ₗ[R] (Cell.pair j).HEX F R i :=
  (toCell R F j).HLinear (linear_toCell R F j) i

lemma bijective_pairCellMap [EtIntegralBC.{u}] (i : ℤ) :
    Function.Bijective (pairCellMap R F j i) :=
  qiso_toCell R F j i

variable {R} in
lemma pairCellMap_post {T : Type*} [Ring T] (a' : R →+ T) (i : ℤ) (x) :
    pairCellMap T F j i ((pair F j).post a' i x) =
      (Cell.pair j).postEX F i a' (pairCellMap R F j i x) :=
  Cx.square_H_apply (toCell_post F j a') x

lemma pairCellMap_pairMap (i : ℤ) (x) :
    pairCellMap R F j i ((pairMap F j j' b a w).pull R i x) =
      Cell.pullEX F R i (Cell.pairMap j j' b a w) (pairCellMap R F j' i x) :=
  Cx.square_H_apply (toCell_pairMap R F j j' b a w) x

variable {F} in
lemma pairCellMap_pairNat {G : D ⥤ Scheme.{0}} [IsClosedImmersion (G.map j)]
    (m : F ⟶ G) (i : ℤ) (x) :
    pairCellMap R F j i ((pairNat j m).pull R i x) =
      (Cell.pair j).natEX R i m (pairCellMap R G j i x) :=
  Cx.square_H_apply (toCell_pairNat R j m) x

open Deep

variable (p : ℕ) [Fact p.Prime] (i : ℤ)

/-- Comparison on towers, giving the comparison also on inverse limits
and after tensoring with ℚₚ (use `.lim`, `.rat`, `.limEquiv`, `.ratEquiv`). -/
def pairTowerMap : ((pair F j).tower p i).Hom ((Cell.pair j).etTowerX F p i) where
  f n := (pairCellMap (ZMod (p^n)) F j i).toAddMonoidHom
  comm h x := (pairCellMap_post F j ((ATower.base p).map h) i x).symm

lemma bijective_pairTowerMap [EtIntegralBC.{0}] (n : ℕ) :
    Function.Bijective ((pairTowerMap F j p i).f n) :=
  bijective_pairCellMap (ZMod (p^n)) F j i

lemma pairTowerMap_pairMap :
    (pairTowerMap F j p i).comp ((pairMap F j j' b a w).pullTower p i) =
      (Cell.pullEtTowerX F p i (Cell.pairMap j j' b a w)).comp (pairTowerMap F j' p i) :=
  ATower.Hom.ext fun n x => pairCellMap_pairMap (ZMod (p^n)) F j j' b a w i x

variable {F} in
lemma pairTowerMap_pairNat {G : D ⥤ Scheme.{0}} [IsClosedImmersion (G.map j)] (m : F ⟶ G) :
    (pairTowerMap F j p i).comp ((pairNat j m).pullTower p i) =
      ((Cell.pair j).natEtTowerX p i m).comp (pairTowerMap G j p i) :=
  ATower.Hom.ext fun n x => pairCellMap_pairNat (ZMod (p^n)) j m i x

end Diagram

end OAI.NumberTheory.Transcendence.Et.SchPair
