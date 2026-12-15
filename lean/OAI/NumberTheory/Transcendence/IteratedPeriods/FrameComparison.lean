module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyBaseChange
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.IteratedPeriods.FiberFiltrations
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import all OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.BettiMarking

/-!
# Fiber frames and comparison

Weights and Hodge filtrations on geometric fibers are compatible with
base change. A local de Rham frame and a rational Betti marking
determine the comparison of the fiber and the archimedean realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber

open AlgebraicGeometry CategoryTheory Cell Geo

private lemma back {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {a : V →ₗ[ℂ] W} {P : Submodule ℂ V} {Q : Submodule ℂ W}
    (h : Function.Injective a) (m : P.map a = a.range ⊓ Q) (v : V) :
    v ∈ P ↔ a v ∈ Q := by
  have e : v ∈ P ↔ a v ∈ P.map a := by
    simp [Submodule.mem_map, h.eq_iff]
  rw [e,m,Submodule.mem_inf,and_iff_right (show a v ∈ a.range from ⟨_,rfl⟩)]

variable [Mixed] {S T : Scheme.{0}} {X : Cell (SFT S)} {x : S.pt ℂ}

lemma field {k : Type} [Field k] {Y : Cell (SchFT k)}
    {u : Sp k ⟶ S} {y : k →+* ℂ} {f : Along Y X u}
    (c : f.IsCart) (p : u.pt (Sp.pt y) = x) (i j : ℤ) (v) :
    (f.pullB ℂ i p v ∈ Y.W y ℂ i j ↔ v ∈ W X x i j) ∧
    (f.pullB ℂ i p v ∈ Y.F y i j ↔ v ∈ F X x i j) := by
  have e : Sp.map y ≫ u = x.hom := by rw [← p, Scheme.pt.hom_pt, Sp.hom_pt]
  let g := c.lift (X.bc x.hom) (Sp.map y) e
  let q := hol_pt_comp (RingHom.id_comp y)
  have m := g.mapsHodge_pullB i (RingHom.id_comp y)
  have inj := ((c.isCart_lift (X.isCart_bc _) _ e).bijective_pullB ℂ i q).injective
  rw [back inj (m.map_W j), back inj (m.map_F j), ← Along.pullB_comp' ℂ i q p _ e]
  rw [c.lift_comp']
  exact ⟨Submodule.mem_comap.symm, Submodule.mem_comap.symm⟩

lemma along {Y : Cell (SFT T)}
    {u : T ⟶ S} {y : T.pt ℂ} {f : Along Y X u}
    (c : f.IsCart) (p : u.pt y = x) (i j : ℤ) (v) :
    (f.pullB ℂ i p v ∈ W Y y i j ↔ v ∈ W X x i j) ∧
    (f.pullB ℂ i p v ∈ F Y y i j ↔ v ∈ F X x i j) := by
  have a := field ((Y.isCart_bc y.hom).comp c) (Along.pt_comp' (idpt_pt y) p rfl) i j v
  rw [Along.pullB_comp ℂ i (idpt_pt y) p] at a
  exact ⟨Submodule.mem_comap.trans a.1, Submodule.mem_comap.trans a.2⟩

omit [Mixed] in
private lemma transfer {V V' W W' : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    (e : V ≃ₗ[ℂ] V') (d : W ≃ₗ[ℂ] W')
    (f : V →ₗ[ℂ] W) {f' : V' →ₗ[ℂ] W'} {P : Submodule ℂ V'} {Q : Submodule ℂ W'}
    (sq : ∀ x, f' (e x) = d (f x)) (r : P.map f' = f'.range ⊓ Q) :
    (P.comap e.toLinearMap).map f = f.range ⊓ Q.comap d.toLinearMap := by
  ext v
  have map (U : Submodule ℂ V') :
      v ∈ (U.comap e.toLinearMap).map f ↔ d v ∈ U.map f' := by
    rw [Submodule.mem_map, Submodule.mem_map, e.surjective.exists]
    exact exists_congr fun _ => and_congr_right fun _ => by rw [sq,d.injective.eq_iff]
  have ran := map ⊤
  rw [Submodule.comap_top,Submodule.map_top,Submodule.map_top] at ran
  rw [map,r,Submodule.mem_inf,Submodule.mem_inf,ran]
  rfl

lemma strict {Y : Cell (SFT S)} (f : Y ⟶ X) (x : S.pt ℂ) (i j : ℤ) :
    (W X x i j).map (pullB x ℂ i f) =
      (pullB x ℂ i f).range ⊓ W Y x i j ∧
    (F X x i j).map (pullB x ℂ i f) =
      (pullB x ℂ i f).range ⊓ F Y x i j := by
  have m := mapsHodge_pullB (RingHom.id ℂ) i (bchMap x.hom f)
  have sq := (Along.comm_bc x.hom f).pullB ℂ i (idpt_pt x)
  exact ⟨transfer _ _ _ sq (m.map_W j),transfer _ _ _ sq (m.map_F j)⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFiber

end
end

/-!
# FamilyCalibration

Existence and compatibility of frames, marked flags, comparison matrices,
integral structures and weight travel. Uses the cohomology-and-base-change
results, mixed Hodge strictness, and archimedean systems on cell cohomology.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Groups Cell Geo Module Matrix LogFam MumfordTate

variable {ι : Type} {B : RationalPrincipalOpen ι} {n : Type}

namespace CohomologyFamily

variable (X : CohomologyFamily B) {x y : B.domain}

public abbrev high (w : ℤ) : CohomologyFamily B where
  cell := (X.cell.through (X.d-w-1)).high
  d := X.d
  good := ⟨fun i => X.good.smooth i.val, fun i => X.good.projective i.val⟩

public abbrev cut_proj (w : ℤ) : X.cell ⟶ (X.high w).cell :=
  (X.cell.through (X.d-w-1)).proj

local notation "Πp" => Path.Homotopic.Quotient

public lemma transport_mem_weight_iff (flags : CohomologyFiberFiltrations) (p : Πp x y) (w) (v) :
    X.transport ℂ p v ∈ CohomologyFiber.W X.cell (B.toPoint y) X.d w ↔
      v ∈ CohomologyFiber.W X.cell (B.toPoint x) X.d w := by
  rw [flags.cut _ _ _ _ X.good, flags.cut _ _ _ _ X.good]
  refine ((X.high w).transport ℂ p).surjective.exists.trans (exists_congr fun u => ?_)
  have e : pullB (B.toPoint y) ℂ X.d (X.cut_proj w) ((X.high w).transport ℂ p u) =
      X.transport ℂ p (pullB (B.toPoint x) ℂ X.d (X.cut_proj w) u) :=
    X.stiff.pullS_tr ℂ X.d (X.high w).stiff p (X.cut_proj w) _
  rw [e,(X.transport ℂ p).injective.eq_iff]

lemma integral_transportFrame (p : Πp x y) {b : X.Mark n x} (h : X.Integral b) :
    X.Integral (X.transportFrame p b) :=
  PeriodRelations.Adelic.Relative.transportZ h (X.transport ℤ p) ((X.transport ℚ p).toLinearMap.restrictScalars ℤ)
    (X.stiff.postS_tr ℤ X.d (algebraMap ℤ ℚ).toAddMonoidHom p)
    (by rw [Set.range_eq_univ.mpr (X.transport ℤ p).surjective, Submodule.span_univ])
    (X.transportFrame_apply p b)

variable [Fintype n]

lemma weight_transportFrame (flags : CohomologyFiberFiltrations) (p : Πp x y) (b : X.Mark n x) :
    X.W (X.transportFrame p b) = X.W b := by
  ext w v
  simp only [CohomologyFamily.W,Submodule.mem_comap,vec_transportFrame,X.transport_mem_weight_iff flags]

variable {k : Type} [Field k] {s : k →+* ℂ}
  {φ : B.R →+* k} {Y : Cell (SchFT k)}
  {f : Along Y X.cell (Sp.map φ)}

section
variable (h : s.comp φ = B.evaluate x)
  (b : X.Mark n x) (r : Y.Frames s X.d n)
  (hr : ∀ i, r.b i = f.pullB ℚ X.d (pt_eq h) (b i))
include hr

omit [Fintype n] in
lemma fiberFrames_castB (i) :
    r.bc i = f.pullB ℂ X.d (pt_eq h) (X.castB x (b i)) := by
  rw [Frames.bc, hr]
  exact f.coeffB_pullB X.d _ (algebraMap ℚ ℂ) (b i)

lemma fiberFrames_vec (v) :
    r.B v = f.pullB ℂ X.d (pt_eq h) (X.vec b v) := by
  simp only [Frames.B_apply, X.fiberFrames_castB h b r hr, vec_def, map_sum, map_smul]

lemma fiberFrames_filtrations [Mixed] (c : f.IsCart) :
    r.W = X.W b ∧ r.F = X.F b := by
  constructor
  · ext w v
    rw [Frames.mem_W, X.fiberFrames_vec h b r hr]
    exact (CohomologyFiber.field c (pt_eq h) X.d w _).1
  · ext p v
    rw [Frames.mem_F, X.fiberFrames_vec h b r hr]
    exact (CohomologyFiber.field c (pt_eq h) X.d p _).2

end

section
variable [Mixed] [ArchTheory] [DecidableEq n]

lemma bettiFrame_mhs (b : X.Mark n x) :
    Function.Bijective (X.vec b) ∧ ∃ M : MHS n, M.W = X.W b ∧ M.F = X.F b := by
  let c := X.cell.isCart_bc (Sp.map (B.evaluate x))
  let h := RingHom.id_comp (B.evaluate x)
  let r := Frames.ofB (b.map (c.pullBEquiv ℚ X.d (pt_eq h)))
  have hr := b.map_apply (c.pullBEquiv ℚ X.d (pt_eq h))
  refine ⟨?_, r.mhs, X.fiberFrames_filtrations h b r hr c⟩
  have bc := c.bijective_pullB ℂ X.d (pt_eq h)
  apply (bc.of_comp_iff' _).mp
  exact (congrArg Function.Bijective (funext (X.fiberFrames_vec h b r hr))).mp r.bijective_B

lemma isMHS_of_hodgeAction (b : X.Mark n x) (Z : RSys ⊤ HT n)
    (t : ∀ v, Z.T v = X.hodgeAction b v) :
    Z.IsMHS id ∧ Z.W id = X.W b ∧ Z.F id = X.F b := by
  obtain ⟨M,w,f⟩ := (X.bettiFrame_mhs b).2
  have h : Z.HasMHS id M :=
    ⟨fun v => by rw [id_eq,t,MHS.action,w,f]; rfl,fun _ => definedOver_top _⟩
  exact ⟨h.isMHS,h.W_eq.trans w,h.F_eq.trans f⟩

end

section
variable [Mixed] [DecidableEq n]
variable (c : f.IsCart) {h : s.comp φ = B.evaluate x}
  {e : X.Frame n} {b : X.Mark n x} {r} (hr : X.HasFiberFrames f h e b r)
include c hr

lemma displays_iff_eq_period (P : GL n ℂ) :
    X.Displays e b P ↔ P = r.period := by
  have d (i) : r.dc i = f.pullB ℂ X.d (pt_eq h) (X.period x (e i)) := by
    rw [Frames.dc,hr.d, ← periodN_field]
    exact f.periodN_pullN h _
  have dpy : X.Displays e b P ↔ Expresses P.val r.bc r.dc := by
    have inj := (c.bijective_pullB ℂ X.d (pt_eq h)).injective
    constructor
    · intro hp
      exact ⟨fun j => by simp only [d,X.fiberFrames_castB h b r hr.b,hp j,map_sum,map_smul]⟩
    · intro hp j
      apply inj
      simpa only [d,X.fiberFrames_castB h b r hr.b,map_sum,map_smul] using hp.eq j
  rw [dpy]
  exact ⟨fun z => Units.ext (z.unique r.expresses_period r.formsBasis_dc.linearIndependent),
    fun z => z.symm ▸ r.expresses_period⟩

lemma comparison_eq_period : X.comparison e b = r.period := by
  have s : ∃ P, X.Displays e b P := ⟨_,(X.displays_iff_eq_period c hr _).mpr rfl⟩
  rw [CohomologyFamily.comparison,dite_eq_left s]
  exact (X.displays_iff_eq_period c hr _).mp s.choose_spec

lemma realization_eq_arch : r.arch ⊤ = X.realization e b := by
  obtain ⟨w,f⟩ := X.fiberFrames_filtrations h b r hr.b c
  have hd : r.hod = X.hodgeAction b := by rw [Frames.hod,w,f]; rfl
  rw [realization,X.comparison_eq_period c hr,← hd]
  rfl

end

variable [Mixed] [EvalFacts] [Fintype ι]

public lemma bc_pull {R : Type} [CommRing R] {σ : B.R →+* R} {Z : Cell (SchFT R)}
    {g : Along Z X.cell (Sp.map σ)} (c : g.IsCart) :
    IsBC σ (g.pullN X.d) :=
  (CohomologyBaseChange.full X.good X.d).1 _ c

public lemma period_baseChange (x : B.domain) :
    IsBC (B.evaluate x) (X.period x) :=
  (CohomologyBaseChange.full X.good X.d).1.per X.good x

omit [Fintype n] in
lemma exists_fiberFrames (c : f.IsCart) (h : s.comp φ = B.evaluate x) (e : X.Frame n) (b : X.Mark n x) :
    ∃ r, X.HasFiberFrames f h e b r := by
  have d : IsBC φ ((Y.fromN X.d).comp (f.pullN X.d)) :=
    ((IsBC.iff_bijective_id (Y.fromN X.d)).mpr
      (c.qiso_dRunit_of_cart X.good.smooth s X.d)).comp (X.bc_pull c)
  exact ⟨⟨b.map (c.pullBEquiv ℚ X.d (pt_eq h)), d.basis e⟩, d.basis_apply e, b.map_apply _⟩

variable [ArchTheory]

lemma well [DecidableEq n] (flags : CohomologyFiberFiltrations) : FiberComparison X n where
  vec_bij b := (X.bettiFrame_mhs b).1
  displays e {x} b P := by
    let c := X.cell.isCart_bc (Sp.map (B.evaluate x))
    obtain ⟨r,hr⟩ := X.exists_fiberFrames c (RingHom.id_comp _) e b
    rw [X.comparison_eq_period c hr]
    exact X.displays_iff_eq_period c hr P
  exists_reads _ := X.exists_fiberFrames
  arch c _ := X.realization_eq_arch c
  flags c h b r hr := X.fiberFrames_filtrations h b r hr c
  opposed b := by
    obtain ⟨M,w,f⟩ := (X.bettiFrame_mhs b).2
    rw [← w,← f]
    exact M.opposed
  rational b w := by
    obtain ⟨M,e,-⟩ := (X.bettiFrame_mhs b).2
    rw [← e]
    exact M.defined_W w
  isMHS e _ b := (X.isMHS_of_hodgeAction b (X.realization e b) (fun _ => rfl)).1
  realization_W e _ b := (X.isMHS_of_hodgeAction b (X.realization e b) (fun _ => rfl)).2.1
  realization_F e _ b := (X.isMHS_of_hodgeAction b (X.realization e b) (fun _ => rfl)).2.2
  trivialComparison_isMHS b := (X.isMHS_of_hodgeAction b (X.trivialComparison b) (fun _ => rfl)).1
  trivialComparison_W b := (X.isMHS_of_hodgeAction b (X.trivialComparison b) (fun _ => rfl)).2.1
  trivialComparison_F b := (X.isMHS_of_hodgeAction b (X.trivialComparison b) (fun _ => rfl)).2.2
  W_transportFrame := X.weight_transportFrame flags
  integral_transportFrame := X.integral_transportFrame
  exists_integral e x := by
    obtain ⟨d,b,h⟩ := X.cell.exists_integralBasis (B.toPoint x) X.d
    exact ⟨_,h.reindex ((X.cell.castBasis _ _ ℚ ℂ b).indexEquiv ((X.period_baseChange x).basis e))⟩

end CohomologyFamily

public theorem FamilyCalibration.of_fiberFiltrations [Mixed] [EvalFacts] [ArchTheory] (flags : CohomologyFiberFiltrations) :
    FamilyCalibration := by
  intro ι _ B X
  exact {
    well := fun _ _ _ => X.well flags
    rank := fun x => X.cell.exists_integralBasis (B.toPoint x) X.d
    frame := by
      intro n _ e R _ σ Y f c _
      exact ⟨(X.bc_pull c).basis e,(X.bc_pull c).basis_apply e⟩
    shrink := by
      classical
      intro n _ x b S
      have u := (CohomologyBaseChange.full X.good X.d).2
      have : Module.Finite B.R X.HN := CohomologyBaseChange.finite .all X.good X.d
      let T := insert x S
      have tx : x ∈ T := Finset.mem_insert_self ..
      have : Nonempty ↥T := ⟨⟨x,tx⟩⟩
      have hd (y : T) : Fintype.card n = FiberRank.dimension X.HN y.val := by
        rw [u y.val x, FiberRank.dimension_of_isBaseChange (X.period_baseChange x)]
        exact (finrank_eq_card_basis (X.cell.castBasis _ _ ℚ ℂ b)).symm
      obtain ⟨r,h,a,k⟩ := FiberRank.sections_basis_on_finite_fibers u _ (fun y : T => X.period_baseChange y.val) hd
      obtain ⟨d,p,hp⟩ := IsLocalization.Away.surj B.poly r
      have ne (y : T) : MvPolynomial.aeval y.val.val p ≠ 0 := by
        rw [← B.evaluate_poly y.val p, ← hp,map_mul,map_pow,B.evaluate_poly]
        exact mul_ne_zero (h y) (pow_ne_zero d y.val.property)
      refine ⟨p,fun y hy => ne ⟨y,Finset.mem_insert_of_mem hy⟩,fun e => ne ⟨x,tx⟩ (by rw [e,map_zero]),a,?_⟩
      intro R _ σ Y f c v
      rw [← hp,map_mul] at v
      exact k (X.bc_pull c) (IsUnit.mul_iff.mp v).1
  }

/-- Cohomology families have compatible integral Betti and de Rham frames. -/
public theorem FamilyCalibration.holds : FamilyCalibration :=
  @FamilyCalibration.of_fiberFiltrations Geo.Mixed.assembled LogFam.EvalFacts.assembled
    MumfordTate.ArchTheory.assembled CohomologyFiberFiltrations.holds

end OAI.NumberTheory.Transcendence.IteratedPeriods
