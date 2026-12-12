module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.FixedBase
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.Geometry
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# The open geometry of the two contours

See `../Slide`, `../Mount` for context and sources.
We record smoothness and elementary API of the respective spaces,
including `fill` for an endpoint: fill in one omitted edge. We work
over ℚ for filling, so the two holes are disjoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Polynomial

/-- Smooth of pure relative dimension. -/
structure Dim {S : Scheme.{0}} (Y : SFT S) (d : ℕ) : Prop where
  smooth : Smooth Y.π
  eq (y : Y.X) : Y.π.rdim y = d

variable {R : Type} [CommRing R]

namespace Dim

open Scheme.Hom

variable {S T : Scheme.{0}} {d : ℕ} {Y Z : SFT S}

lemma pull (h : Dim Z d) (f : Y ⟶ Z) [Etale f.hom] : Dim Y d := by
  have := h.smooth
  exact
    { smooth := by rw [← f.over]; infer_instance
      eq := fun y => by rw [← f.over, rdim_comp, rdim_of_etale, h.eq, zero_add] }

lemma cart {Z : SFT T} {u : S ⟶ T} (h : Dim Z d) (f : Cart u Y Z) : Dim Y d where
  smooth := MorphismProperty.of_isPullback (P := @Smooth) f.pb h.smooth
  eq _ := by
    have := h.smooth
    rw [rdim_baseChange f.pb, h.eq]

lemma bc (h : Dim Z d) (u : T ⟶ S) : Dim (Z.baseChange u) d :=
  h.cart (Z.cart _)

lemma line : Dim (A1 R) 1 := ⟨inferInstance, A1.rdim_π⟩

lemma space {V : SchFT R[X]} (h : Dim V d) : Dim (total V) (d + 1) := by
  have := h.smooth
  exact
    { smooth := inferInstanceAs (Smooth (V.π ≫ (A1 R).π))
      eq := fun y => by
        change (V.π ≫ (A1 R).π).rdim y = _
        rw [rdim_comp, h.eq, A1.rdim_π] }

end Dim

lemma affine_bc {S T : Scheme.{0}} [IsAffine S] [IsAffine T] (V : SFT S) [IsAffine V.X]
    (u : T ⟶ S) : IsAffine (V.baseChange u).X :=
  inferInstanceAs (IsAffine (Limits.pullback V.π u))

/-- Structure map of family viewed in SFT. -/
def rampCoord (V : SchFT R[X]) : total V ⟶ A1 R :=
  ⟨V.π, rfl⟩

lemma ramp_pair {V : SchFT R[X]} {Y : SchFT R} (f : V ⟶ ramp Y) :
    (pair (rampProj f) (rampCoord V)).hom = f.hom := by
  apply (prod_pb Y (A1 R)).hom_ext
  · exact pair_fst_hom ..
  · rw [pair_snd_hom]
    exact f.over.symm

lemma ramp_etale {V : SchFT R[X]} {Y : SchFT R} (f : V ⟶ ramp Y)
    [Etale f.hom] : Etale (pair (rampProj f) (rampCoord V)).hom := by
  rw [ramp_pair]
  exact inferInstanceAs (Etale f.hom)

variable {p : ℕ} [Fact p.Prime]

/-! ## Edges -/

variable (T : QTest p)

abbrev stdQ := (std T).baseChange (generic p)

abbrev edgeQ (i : Bool) := (edge T i).baseChange (generic p)

abbrev edgeMapQ (i : Bool) := (edgeMap T i).baseChange (generic p)

instance (i : Bool) : IsAffine (edge T i).X := by
  cases i <;> unfold edge <;> infer_instance

instance (i : Bool) : IsAffine (edgeQ T i).X := affine_bc ..

lemma stdQ_affine : IsAffine (stdQ T).X := affine_bc ..

instance (i : Bool) : Etale (edgeMap T i).hom := by
  cases i
  · exact inferInstanceAs (Etale (𝟙 (std T).X))
  · exact inferInstanceAs (Etale T.f.hom)

instance (i : Bool) : Etale (edgeMapQ T i).hom :=
  MorphismProperty.of_isPullback (P := @Etale) (comm_baseChange ..).pb inferInstance

lemma std_dim : Dim (std T) T.d := ⟨inferInstance, Test.rdim_standard⟩

lemma edge_dim (i : Bool) : Dim (edge T i) T.d :=
  (std_dim T).pull (edgeMap T i)

lemma stdQ_dim : Dim (stdQ T) T.d := (std_dim T).bc _

lemma edgeQ_dim (i : Bool) : Dim (edgeQ T i) T.d := (edge_dim T i).bc _

variable {T}

/-! ## Slide -/

namespace Slide

variable (L : Slide T)

abbrev allQ := L.all.baseChange (generic p)
abbrev domQ (i) := (L.dom i).baseChange (generic p)
abbrev projQ := L.proj.baseChange (generic p)
abbrev incQ (i) := (L.inc i).baseChange (generic p)
abbrev subQ (i) := (L.sub i).baseChange (generic p)

abbrev x := rampCoord L.U

def xQ : L.allQ ⟶ A1 ℚ :=
  (L.all.cart (generic p)).liftMap (A1.cart _) L.x

lemma comm_xQ : (L.all.cart (generic p)).Comm (A1.cart _) L.xQ L.x :=
  Cart.comm_liftMap ..

instance : Etale (pair L.proj L.x).hom := ramp_etale L.u

instance : Etale (pair L.projQ L.xQ).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    ((comm_baseChange L.proj _).pair L.comm_xQ).pb inferInstance

instance (i : Bool) : IsOpenImmersion (L.subQ i).hom :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (comm_baseChange ..).pb inferInstance

lemma dim : Dim L.U T.d := ((std_dim T).bc _).pull L.u

lemma all_dim : Dim L.all (T.d + 1) := L.dim.space

lemma allQ_dim : Dim L.allQ (T.d + 1) := L.all_dim.bc _

lemma dom_dim (i) : Dim (L.dom i) (T.d + 1) := L.all_dim.pull (L.sub i)

lemma domQ_dim (i) : Dim (L.domQ i) (T.d + 1) := (L.dom_dim i).bc _

instance : IsAffine L.allQ.X := by
  let : IsAffine L.all.X := L.affine
  exact affine_bc ..

lemma omitAt_affine (a) : IsAffineOpen (L.omitAt a) := by
  unfold omitAt
  exact IsAffineOpen.preimage (IsAffineOpen.Spec_basicOpen _) _

lemma region_affine (i) : IsAffineOpen (L.region i) := by
  cases i
  · exact L.omitAt_affine _
  · exact (L.omitAt_affine _).inf (L.omitAt_affine _)

instance (i) : IsAffine (L.dom i).X := L.region_affine i

instance (i) : IsAffine (L.domQ i).X := affine_bc ..

@[reassoc] lemma baseQ (i) : L.incQ i ≫ L.projQ = edgeMapQ T i := by
  rw [incQ, projQ, ← baseChange_comp, L.base]

lemma eval_closed (a : R) : IsClosedImmersion (Sp.map (evalRingHom a)) :=
  IsClosedImmersion.spec_of_surjective _ (fun x => ⟨C x, eval_C⟩)

lemma eval_range (a : R) :
    Set.range (Sp.map (evalRingHom a)) =
      (PrimeSpectrum.basicOpen (Polynomial.X - C a) : Set (PrimeSpectrum R[X]))ᶜ := by
  change Set.range (PrimeSpectrum.comap (evalRingHom a)) = _
  rw [range_comap_of_surjective _ _ (fun x => ⟨C x, eval_C⟩), ker_evalRingHom,
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    compl_compl]

-- As in Geo/Deligne/BaseChange
private lemma pb_range {P X Y Z : Scheme.{0}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd, ← h.isoPullback_inv_snd]
  change Set.range b = Set.range (b ∘ h.isoPullback.inv)
  exact (h.isoPullback.inv.surjective.range_comp b).symm

lemma inc_pb (i) : IsPullback (L.inc i).hom (edge T i).π L.x.hom (endInc p i) :=
  (L.endCart i).pb

instance (i) : IsClosedImmersion (L.inc i).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (L.inc_pb i).flip (eval_closed _)

lemma inc_range (i) :
    Set.range (L.inc i).hom = (L.omitAt (endpt p i) : Set L.U.X)ᶜ := by
  rw [pb_range (L.inc_pb i).flip, endInc, eval_range]
  rfl

lemma sectionOf_eval (a : R) :
    (A1.sectionOf a).hom = Sp.map (evalRingHom a) := by
  apply A1.hom_ext
  · rw [(A1.sectionOf a).over, A1.π_eq, eval_over]
  · rw [A1.sectionOf, A1.ofCoord_coord, A1.coord]
    rw [Sp.appTop_map_global, coe_evalRingHom, eval_X]

/-- Edge also cuts out the x-fiber generically. -/
lemma incQ_pb (i) : IsPullback (L.incQ i).hom (edgeQ T i).π
    L.xQ.hom (A1.sectionOf (endpt p i : ℚ)).hom := by
  have ha := A1.cart_comm_sectionOf (algebraMap (LocalInt p) ℚ) (endpt p i)
  rw [map_natCast] at ha
  have hb : IsPullback (L.inc i).hom (edge T i).π
      L.x.hom (A1.sectionOf (endpt p i : LocalInt p)).hom := by
    rw [sectionOf_eval]; exact L.inc_pb i
  refine .of_bot ?_ ?_ ha.pb.flip
  · rw [L.comm_xQ.eq, Cart.base_hom, ← Cart.over]
    exact (comm_baseChange ..).pb.flip.paste_vert hb
  · apply (A1.cart (generic p)).pb.hom_ext
    · rw [Category.assoc, Category.assoc, ha.eq, L.comm_xQ.eq,
        (comm_baseChange (L.inc i) _).eq_assoc,
        hb.w, Cart.over_assoc, Cart.base_hom]
    · simp

instance (i) : IsClosedImmersion (L.incQ i).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (comm_baseChange ..).pb inferInstance

lemma endpt_ne {i j} (h : i ≠ j) : (endpt p i : ℚ) ≠ endpt p j := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  cases i <;> cases j <;> simp_all [Ne.symm hp]

lemma incQ_disjoint {i j} (h : i ≠ j) :
    Disjoint (Set.range (L.incQ i).hom) (Set.range (L.incQ j).hom) := by
  rw [pb_range (L.incQ_pb i).flip, pb_range (L.incQ_pb j).flip, sectionOf_eval, sectionOf_eval]
  rw [eval_range]
  apply Set.disjoint_left.mpr
  rintro z hz ⟨y, hy⟩
  apply hz
  rw [← hy]
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change eval (endpt p j : ℚ) _ ∉ y.asIdeal
  rw [eval_sub, eval_C, eval_X]
  have : y.asIdeal.IsPrime := (show PrimeSpectrum ℚ from y).isPrime
  exact Ideal.notMem_of_isUnit _ (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (endpt_ne (p := p) h.symm)))

lemma sub_range (i) (y : L.all.X) :
    y ∈ Set.range (L.sub i).hom ↔ ∀ j ≤ i, y ∉ Set.range (L.inc j).hom := by
  rw [show Set.range (L.sub i).hom = (L.region i : Set L.U.X) from (L.region i).range_ι]
  simp_rw [inc_range, Set.mem_compl_iff, not_not]
  cases i <;> simp [region, Bool.forall_bool]

lemma subQ_range (i) (y : L.allQ.X) :
    y ∈ Set.range (L.subQ i).hom ↔ ∀ j ≤ i, y ∉ Set.range (L.incQ j).hom := by
  unfold subQ incQ
  simp_rw [pb_range (comm_baseChange ..).pb, Set.mem_preimage]
  exact L.sub_range ..

/-! ## Filling -/

def offQ (j : Bool) : L.allQ.X.Opens :=
  (L.all.cart (generic p)).hom ⁻¹ᵁ L.omitAt (endpt p j)

lemma offQ_mem (j : Bool) (y : L.allQ.X) :
    y ∈ L.offQ j ↔ y ∉ Set.range (L.incQ j).hom := by
  rw [incQ, pb_range (comm_baseChange ..).pb, inc_range]
  exact not_not.symm

lemma offQ_affine (j : Bool) : IsAffineOpen (L.offQ j) := by
  let : IsAffine L.all.X := L.affine
  unfold offQ
  exact IsAffineOpen.preimage (L.omitAt_affine _) _

variable {i j : Bool}

/-- Open of the rational slide for filling hole j≤i. -/
def fillOpen (_h : j ≤ i) : L.allQ.X.Opens :=
  cond i (L.offQ (!j)) ⊤

lemma fillOpen_mem (h : j ≤ i) (y : L.allQ.X) :
    y ∈ L.fillOpen h ↔ ∀ k ≤ i, k ≠ j → y ∉ Set.range (L.incQ k).hom := by
  cases i <;> cases j <;> simp_all [fillOpen, Bool.forall_bool, offQ_mem]
  exact False.elim ((by decide : ¬ true ≤ false) h)

lemma fillOpen_affine (h : j ≤ i) : IsAffineOpen (L.fillOpen h) := by
  cases i
  · exact isAffineOpen_top _
  · exact L.offQ_affine _

variable (h : j ≤ i)

/-- Fill edge j back into dom i. -/
abbrev fill := L.allQ.openSub (L.fillOpen h)

abbrev fillSub := L.allQ.openImm (L.fillOpen h)

instance : IsAffine (L.fill h).X := L.fillOpen_affine h

lemma fill_dim : Dim (L.fill h) (T.d + 1) := L.allQ_dim.pull (L.fillSub h)

/-- Inclusion of the filled edge. -/
def addEdge : edgeQ T j ⟶ L.fill h :=
  (L.incQ j).openLift _ (fun _ _ => (L.fillOpen_mem h _).mpr fun _ _ ne =>
    Set.disjoint_right.mp (L.incQ_disjoint ne) ⟨_, rfl⟩)

/-- Inclusion of the unfilled domain. -/
def addDom : L.domQ i ⟶ L.fill h :=
  (L.subQ i).openLift _ (fun _ _ => (L.fillOpen_mem h _).mpr fun _ hk _ =>
    (L.subQ_range i _).mp ⟨_, rfl⟩ _ hk)

@[reassoc] lemma addEdge_sub : L.addEdge h ≫ L.fillSub h = L.incQ j :=
  Hom.openLift_imm ..

@[reassoc] lemma addDom_sub : L.addDom h ≫ L.fillSub h = L.subQ i :=
  Hom.openLift_imm ..

instance : IsClosedImmersion (L.addEdge h).hom := by
  have : IsClosedImmersion ((L.addEdge h).hom ≫ (L.fillSub h).hom) := by
    change IsClosedImmersion (L.addEdge h ≫ L.fillSub h).hom
    rw [addEdge_sub]
    infer_instance
  exact .of_comp _ (L.fillSub h).hom

instance : IsOpenImmersion (L.addDom h).hom := by
  have : IsOpenImmersion ((L.addDom h).hom ≫ (L.fillSub h).hom) := by
    change IsOpenImmersion (L.addDom h ≫ L.fillSub h).hom
    rw [addDom_sub]
    infer_instance
  exact .of_comp _ (L.fillSub h).hom

private lemma pb_lift {A B C : SFT (Sp ℚ)} {f : A ⟶ B} {g : B ⟶ C} {i : A ⟶ C}
    [Mono g.hom] (e : f ≫ g = i) :
    IsPullback f.hom (𝟙 _) g.hom i.hom := by
  subst i
  refine .mk' (by rw [Category.id_comp]; rfl)
    (by simp) ?_
  intro Z a b w
  exact ⟨b, (cancel_mono g.hom).mp (by rw [Category.assoc]; exact w.symm),
    Category.comp_id _⟩

lemma addEdge_pb :
    IsPullback (L.addEdge h).hom (edgeQ T j).π
      (L.fillSub h ≫ L.xQ).hom (A1.sectionOf (endpt p j : ℚ)).hom := by
  have pb := (pb_lift (L.addEdge_sub h)).paste_vert (L.incQ_pb j)
  rw [Category.id_comp] at pb
  exact pb

lemma fill_pair : ThomPair (L.addEdge h) (L.addDom h) 1 where
  closed := inferInstance
  openImm := inferInstance
  range := by
    rw [pb_range (pb_lift (L.addDom_sub h)).flip, pb_range (pb_lift (L.addEdge_sub h)).flip]
    ext y
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_preimage, subQ_range]
    constructor
    · exact fun hy => hy j h
    · intro hy k hk
      obtain rfl|ne := eq_or_ne k j
      · exact hy
      · exact (L.fillOpen_mem h _).mp y.property k hk ne
  smooth := (L.fill_dim h).smooth
  smooth_closed := (edgeQ_dim T j).smooth
  codim _ := by rw [(L.fill_dim h).eq, (edgeQ_dim T j).eq]

end Slide

/-! ## Family fibers -/

abbrev lineFiber (V : SchFT R[X]) (a : R) := V.baseChange (Sp.map (evalRingHom a))
abbrev lineFiberCart (V : SchFT R[X]) (a : R) := V.cart (Sp.map (evalRingHom a))
abbrev lineFiberInc (V : SchFT R[X]) (a : R) := rampInc (lineFiberCart V a)

lemma rampProj_etale {V : SchFT R[X]} {Y : SchFT R} (f : V ⟶ ramp Y)
    [Etale f.hom] (a : R) :
    Etale (lineFiberInc V a ≫ rampProj f).hom := by
  let c := (Cart.id Y).factor (rampCart Y) _ (eval_over a)
  let g := (lineFiberCart V a).liftMap c f
  have pg := (lineFiberCart V a).comm_liftMap c f
  have eq : g = lineFiberInc V a ≫ rampProj f := by
    apply Hom.ext
    change g.hom = (lineFiberCart V a).hom ≫ f.hom ≫ (rampCart Y).hom
    rw [← pg.eq_assoc, Cart.factor_hom, Cart.id_hom, Category.comp_id]
  rw [← eq]
  exact MorphismProperty.of_isPullback (P := @Etale) pg.pb inferInstance

lemma open_of_comp_etale {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale g] [IsOpenImmersion (f ≫ g)] : IsOpenImmersion f := by
  have := Etale.of_comp f g
  have := mono_of_mono f g
  exact .of_flat_of_mono f

namespace Door

variable {L : Slide T} (D : Door L)

lemma dim : Dim D.V (T.d + 1) := (L.all_dim.bc _).pull D.v

lemma all_dim : Dim D.all (T.d + 1 + 1) := D.dim.space

abbrev endFiber (i : Bool) := lineFiber D.V (endpt p i : LocalInt p)

abbrev endFiberCart (i : Bool) := lineFiberCart D.V (endpt p i : LocalInt p)

abbrev endFiberInc (i : Bool) := lineFiberInc D.V (endpt p i : LocalInt p)

/-- Entry as a map into fiber (over LocalInt). -/
def enter (i : Bool) : L.dom i ⟶ D.endFiber i where
  hom := (D.endFiberCart i).pb.lift _ _ (D.side i)
  over := (D.endFiberCart i).pb.lift_snd ..

@[reassoc] lemma enter_inc (i : Bool) :
    D.enter i ≫ D.endFiberInc i = D.entry i :=
  Hom.ext ((D.endFiberCart i).pb.lift_fst ..)

instance (i : Bool) : IsOpenImmersion (D.enter i).hom := by
  let g := D.endFiberInc i ≫ D.proj
  have : Etale g.hom := rampProj_etale D.v _
  have eq : D.enter i ≫ g = L.sub i := by rw [enter_inc_assoc, D.slide]
  have : IsOpenImmersion ((D.enter i).hom ≫ g.hom) := by
    change IsOpenImmersion (D.enter i ≫ g).hom
    rw [eq]
    infer_instance
  exact open_of_comp_etale _ g.hom

variable (c : ℕ)

instance : IsAffine (D.family c).X := affine_bc ..

lemma family_dim : Dim (D.family c) (T.d + 1) := D.dim.bc _

abbrev familyCart := D.V.cart (Sp.map (stretch p c))

end Door

lemma stretch_over (p : ℕ) [Fact p.Prime] (c : ℕ) :
    Sp.map (stretch p c) ≫ Sp.map C = Sp.map C ≫ generic p := by
  rw [generic, ← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun _ => stretch_C ..)

def Slide.stretched (L : Slide T) (c : ℕ) :
    Cart (Sp.map (stretch p c)) (ramp L.allQ) (ramp L.all) :=
  ((rampCart _).comp (L.all.cart (generic p))).factor (rampCart _) _ (stretch_over ..)

lemma Slide.stretched_fac (L : Slide T) (c : ℕ) :
    (L.stretched c).hom ≫ (rampCart _).hom =
      (rampCart _).hom ≫ (L.all.cart (generic p)).hom :=
  Cart.factor_hom ..

namespace Door

variable {L : Slide T} (D : Door L) (c : ℕ)

/-- Étale map in family. -/
def vFamily : D.family c ⟶ ramp L.allQ :=
  (D.familyCart c).liftMap (L.stretched c) D.v

lemma comm_vFamily : (D.familyCart c).Comm (L.stretched c) (D.vFamily c) D.v :=
  Cart.comm_liftMap ..

instance : Etale (D.vFamily c).hom :=
  MorphismProperty.of_isPullback (P := @Etale) (D.comm_vFamily c).pb inferInstance

abbrev projFamily := rampProj (D.vFamily c)

instance : Etale (pair (D.projFamily c) (rampCoord _)).hom := ramp_etale _

@[reassoc] lemma projFamily_fac :
    (D.projFamily c).hom ≫ (L.all.cart (generic p)).hom =
      (D.familyCart c).hom ≫ D.proj.hom := by
  change ((D.vFamily c).hom ≫ (rampCart _).hom) ≫ _ =
    (D.familyCart c).hom ≫ D.v.hom ≫ (rampCart _).hom
  rw [Category.assoc, ← L.stretched_fac c, (D.comm_vFamily c).eq_assoc]

/-- Family's fiber over the endpoint i. -/
abbrev cusp (i : Bool) := lineFiber (D.family c) (stop p c i)

abbrev cuspCart (i : Bool) := lineFiberCart (D.family c) (stop p c i)

abbrev cuspInc (i : Bool) := lineFiberInc (D.family c) (stop p c i)

abbrev cuspProj (i : Bool) := D.cuspInc c i ≫ D.projFamily c

instance (i : Bool) : Etale (D.cuspProj c i).hom := rampProj_etale _ _

instance (i : Bool) : IsAffine (D.cusp c i).X := affine_bc ..

lemma cusp_dim (i : Bool) : Dim (D.cusp c i) (T.d + 1) := (D.family_dim c).bc _

variable {c} (hc : c ≠ 0)

def cuspModel (i : Bool) : Cart (generic p) (D.cusp c i) (D.endFiber i) :=
  ((D.cuspCart c i).comp (D.familyCart c)).factor (D.endFiberCart i) _
    (eval_stretch hc i).symm

@[reassoc] lemma cuspModel_fac (i : Bool) :
    (D.cuspModel hc i).hom ≫ (D.endFiberInc i).hom =
      (D.cuspInc c i).hom ≫ (D.familyCart c).hom :=
  Cart.factor_hom ..

lemma comm_cuspProj (i : Bool) :
    (D.cuspModel hc i).Comm (L.all.cart (generic p))
      (D.cuspProj c i) (D.endFiberInc i ≫ D.proj) := by
  change ((D.cuspInc c i).hom ≫ (D.projFamily c).hom) ≫ _ =
    _ ≫ (D.endFiberInc i).hom ≫ D.proj.hom
  rw [Category.assoc, projFamily_fac, cuspModel_fac_assoc]

/-- Entry of domain into fiber over cusp. -/
def entryQ (i : Bool) : L.domQ i ⟶ D.cusp c i :=
  ((L.dom i).cart (generic p)).liftMap (D.cuspModel hc i) (D.enter i)

lemma comm_entryQ (i : Bool) :
    ((L.dom i).cart (generic p)).Comm (D.cuspModel hc i) (D.entryQ hc i) (D.enter i) :=
  Cart.comm_liftMap ..

instance (i : Bool) : IsOpenImmersion (D.entryQ hc i).hom :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (D.comm_entryQ hc i).pb inferInstance

@[reassoc] lemma entryQ_proj (i : Bool) :
    D.entryQ hc i ≫ D.cuspProj c i = L.subQ i := by
  have e := (D.comm_entryQ hc i).comp (D.comm_cuspProj hc i)
  rw [enter_inc_assoc, D.slide] at e
  exact e.unique (comm_baseChange ..)

end Door

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts
