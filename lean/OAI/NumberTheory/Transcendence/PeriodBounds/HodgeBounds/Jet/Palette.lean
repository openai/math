module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Plate
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Shared.UnramExt
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Square
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RegularCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems SurfaceMetric Lift Curves PowerSeries Filter _root_.Topology TopologicalSpace Equiv

variable {A G : Type} [CommRing A] [Group G] {D : PuncturedLineData A}
  {T : Torsor D.B G} {a : A →+* ℂ}

namespace Belt

variable (z : Belt D T a)

abbrev scene := opus' _ z.S

def stage {Y : Type} {y : Y → T →+* ℂ} (dy : ∀ x, (y x).comp (origin D T) = a)
    (x : Y) : z.scene.Pt (.id _) :=
  letI := (origin D T).toAlgebra
  letI := (origin (D.map a) z.S).toAlgebra
  (z.change.solHomeomorph (.id _)).symm ⟨y x, DFunLike.congr_fun (dy x)⟩

variable {Y : Type} {y : Y → T →+* ℂ} (dy : ∀ x, (y x).comp (origin D T) = a)

lemma stage_inc (x) (t) : z.stage dy x (z.inc t) = y x t := by
  let := (origin D T).toAlgebra
  let := (origin (D.map a) z.S).toAlgebra
  exact z.change.sol_symm_apply _ _ t

lemma place (x) : z.scene.z (z.stage dy x) = y x (coord D T) := by
  rw [← z.stage_inc dy, z.coord_inc]
  rfl

lemma continuous_stage [TopologicalSpace Y] {x}
    (h : ∀ t, ContinuousAt (fun w => y w t) x) :
    ContinuousAt (z.stage dy) x := by
  let := (origin D T).toAlgebra
  let := (origin (D.map a) z.S).toAlgebra
  let g := z.change.solHomeomorph (.id ℂ)
  let f : Y → Sol a T := fun w => ⟨y w, DFunLike.congr_fun (dy w)⟩
  have cf : ContinuousAt f x :=
    Sol.isEmbedding.isInducing.continuousAt_iff.mpr (continuousAt_pi.mpr h)
  exact g.symm.continuous.continuousAt.comp cf

lemma price_place (x) (σ : qbar →+* ℂ) (l : List (qbar × T)) :
    z.stage dy x (price (z.root.comp σ) z.inc l) = price σ (y x) l := by
  let g := (z.stage dy x).toRingHom
  have hσ : g.comp (z.root.comp σ) = σ := by
    ext c
    exact (z.stage dy x).commutes (σ c)
  change g _ = _
  erw [price_map,hσ,show (⇑g ∘ z.inc) = ⇑(y x) from funext (z.stage_inc dy x)]

end Belt

/-- Curve through a single fiber of the cover *family*. -/
public structure LoopPlot (a : A →+* ℂ) (y : ℂ → T →+* ℂ) (w : ℂ) : Prop where
  pin : ∀ᶠ x in 𝓝 w, (y x).comp (origin D T) = a
  sit (t) : ContinuousAt (fun x => y x t) w
  move : AnalyticAt ℂ (fun x => y x (coord D T)) w

namespace LoopPlot

variable {y : ℂ → T →+* ℂ} {w : ℂ} (h : LoopPlot a y w)
include h

public lemma hol (t) : AnalyticAt ℂ (fun x => y x t) w := by
  obtain ⟨z⟩ := belt_exists D T a
  have m := z.scene.tame_eval (.id ℂ) (z.inc t)
  classical
  let r (x) := if (y x).comp (origin D T) = a then y x else y w
  have pin (x) : (r x).comp (origin D T) = a := by
    dsimp [r]; split
    · assumption
    · exact h.pin.self_of_nhds
  have eq (s) : (fun x => y x s) =ᶠ[𝓝 w] (fun x => r x s) :=
    h.pin.mono fun x hx => by dsimp only; rw [show r x = y x from ite_eq_left hx]
  refine AnalyticAt.congr ?_ (eq t).symm
  have an : AnalyticAt ℂ (z.scene.z ∘ z.stage pin) w := by
    simpa only [Function.comp_def,z.place] using h.move.congr (eq _)
  simpa only [Function.comp_def,z.stage_inc] using m.hol
    (z.continuous_stage _ fun s => (h.sit s).congr (eq s)) an

def bundled : T →+* analyticAtSubalgebra w :=
  (RingHom.pi y).codRestrict _ h.hol

variable [Fintype G] (f : Kit D T)
  (σ : qbar →+* ℂ) {X : Type} [DecidableEq X] (ρ : G →* Perm X)

def batch := price ((algebraMap ℂ _).comp σ) h.bundled

omit h in
def evalMap (w x : ℂ) : analyticAtSubalgebra w →+* ℂ :=
  (Pi.evalRingHom _ x).comp (analyticAtSubalgebra w).val.toRingHom

omit [Fintype G] in
lemma see (x) (l) : evalMap w x (h.batch σ l) = price σ (y x) l := by
  rw [batch,price_map]
  rfl

lemma see_row (i j) : (f.row ρ (h.batch σ) i j).val =
    fun x => f.row ρ (price σ (y x)) i j := by
  funext x
  exact congrArg (fun M => M i j) (f.row_map ρ _ (h.see σ x))

lemma see_col (i j) : (f.col ρ (h.batch σ) i j).val =
    fun x => f.col ρ (price σ (y x)) i j := by
  funext x
  exact congrArg (fun M => M i j) (f.col_map ρ _ (h.see σ x))

public lemma row (i j) :
    AnalyticAt ℂ (fun x => f.row ρ (price σ (y x)) i j) w := by
  rw [← h.see_row]
  exact (f.row ρ (h.batch σ) i j).property

public lemma col (i j) :
    AnalyticAt ℂ (fun x => f.col ρ (price σ (y x)) i j) w := by
  rw [← h.see_col]
  exact (f.col ρ (h.batch σ) i j).property

end LoopPlot

namespace LoopPlot

variable {y : ℂ → T →+* ℂ}
variable (h : LoopPlot a y 0) {s : ℂ}
  (hy : ∀ᶠ x in 𝓝 (0 : ℂ), y x (coord D T) = y 0 (coord D T) + s * x)
include h hy

lemma rolls :
    (taylorSeriesHom 0).toRingHom.comp h.bundled = slide D T (y 0) s := by
  apply IsSlide.eq_slide
  constructor
  · intro t
    exact constantCoeff_taylorSeries _ (fun x => y x t)
  · intro i
    refine (taylorSeries_congr ?_).trans (taylorSeries_const _ _)
    exact h.pin.mono fun x hx => DFunLike.congr_fun (hx.trans h.pin.self_of_nhds.symm) i
  · refine (taylorSeries_congr hy).trans ?_
    change taylorSeries 0 ((fun _ => y 0 (coord D T)) + (fun _ => s) * id) = _
    rw [taylorSeries_add analyticAt_const (analyticAt_const.mul analyticAt_id),
      taylorSeries_mul analyticAt_const analyticAt_id, taylorSeries_const,
      taylorSeries_const, taylorSeries_id, map_zero, add_zero]

variable (σ : qbar →+* ℂ)

lemma coat (l) :
    (taylorSeriesHom 0).toRingHom (h.batch σ l) = cut D T σ (y 0) s l := by
  rw [batch,price_map,cut, ← h.rolls hy]
  have hc : (taylorSeriesHom 0).toRingHom.comp ((algebraMap ℂ _).comp σ) =
      PowerSeries.C.comp σ :=
    RingHom.ext fun _ => (taylorSeriesHom 0).commutes _
  rw [hc]; rfl

variable [Fintype G] (f : Kit D T)
  {X : Type} [DecidableEq X] (ρ : G →* Perm X)

public lemma row_expansion (i j) :
    taylorSeries 0 (fun x => f.row ρ (price σ (y x)) i j) =
      f.row ρ (cut D T σ (y 0) s) i j := by
  rw [← h.see_row]
  exact congrArg (fun M => M i j) (f.row_map ρ _ (h.coat hy σ))

public lemma col_expansion (i j) :
    taylorSeries 0 (fun x => f.col ρ (price σ (y x)) i j) =
      f.col ρ (cut D T σ (y 0) s) i j := by
  rw [← h.see_col]
  exact congrArg (fun M => M i j) (f.col_map ρ _ (h.coat hy σ))

end LoopPlot

namespace Buoy

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {r : Roof p}
  (e : Buoy D T a r) (σ : qbar →+* ℂ)

lemma cash (K : Keeps) (l) : Kept r (fun x => price σ (e.eval x) l) := by
  obtain ⟨z⟩ := belt_exists D T a
  have eq : (U : Set ℂ) = (Jet.line (D.map a)).Base :=
    Set.ext fun w => (e.line w).trans <|
      Iff.trans (by simp [D.map_holes]) (mem_base _ _).symm
  have h := K r eq z.scene (z.stage e.base)
    (continuous_iff_continuousAt.mpr fun _ => z.continuous_stage _ fun t => (e.cont t).continuousAt)
    (fun x => (z.place ..).trans (e.value x))
    (price (z.root.comp σ) z.inc l)
  simpa only [z.price_place] using h

lemma socket (x : r.T) (s : ℂ) :
    ∃ f : ℂ → r.T, f 0 = x ∧ Tendsto f (𝓝 0) (𝓝 x) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), (r.b (f w)).val = (r.b x).val + s * w := by
  obtain ⟨c,hx,hc⟩ := ink_local r x
  have h (w) : c w = (r.b w).val := congrFun hc.symm w
  have hl : Tendsto (fun w => c x + s * w) (𝓝 (0 : ℂ)) (𝓝 (c x)) := by
    simpa using (show Continuous (fun w => c x + s * w) by fun_prop).tendsto (0 : ℂ)
  refine ⟨fun w => c.symm (c x + s * w), by simp [c.left_inv hx], ?_, ?_⟩
  · simpa only [Function.comp_def,c.left_inv hx] using
      (c.symm.continuousAt (c.map_source hx)).tendsto.comp hl
  · filter_upwards [hl.eventually (c.open_target.eventually_mem (c.map_source hx))]
      with w hw
    rw [← h, c.right_inv hw, ← h]

variable [Fintype G] (f : Kit D T)

lemma inked {X : Type} [DecidableEq X] (ρ : G →* Perm X) (x : r.T) (s : ℂ) :
    ink r x s (e.row f σ ρ) = f.row ρ (cut D T σ (e.eval x) s) ∧
    ink r x s (e.col f σ ρ) = f.col ρ (cut D T σ (e.eval x) s) := by
  obtain ⟨w,rfl,wc,he⟩ := socket x s
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ),
      e.eval (w z) (coord D T) = e.eval (w 0) (coord D T) + s * z := by
    simp_rw [e.value]; exact he
  have h : LoopPlot a (fun z => e.eval (w z)) 0 :=
    ⟨.of_forall (fun _ => e.base _), fun t => (e.cont t).continuousAt.comp wc,
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).congr
        (hz.mono fun _ h => h.symm)⟩
  refine ⟨Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_⟩
  · rw [ink_eq wc he]
    exact h.row_expansion hz σ f ρ i j
  · rw [ink_eq wc he]
    exact h.col_expansion hz σ f ρ i j

open scoped Matrix.Norms.L2Operator

open Matrix

lemma reads (K : Keeps) (hf : ∀ x, Live D T f σ (e.eval x)) : ∃ b, e.Reads f σ b := by
  obtain ⟨b,hb⟩ := club r (fun _ : Unit => Finset.univ (α := f.I × G))
    (fun _ i x => price σ (e.eval x) (f.F i.1 i.2))
    (fun _ i x => price σ (e.eval x) (f.F' i.1 i.2))
    (fun _ _ _ => e.cash σ K _) (fun _ _ _ => e.cash σ K _)
  refine ⟨b,hf,?_,fun ρ x s => (e.inked σ f ρ x s).1,
    fun ρ x s => (e.inked σ f ρ x s).2⟩
  intro X _ _ ρ
  refine hb () (fun i => (ρ i.2).pmat ℂ * slot _ _ _ i.1)
    (fun i => (slot _ _ _ i.1)ᵀ * (ρ i.2).pmat ℂ) ?_ ?_ ?_ ?_
    (fun x => (hf x).sound.mul _) ?_ ?_
  · exact fun _ _ => (l2_opNorm_mul ..).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) (norm_slot _)).trans (Equiv.norm_pmat_le _)
  · exact fun _ _ => (l2_opNorm_mul ..).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (norm_slot_transpose _)).trans (Equiv.norm_pmat_le _)
  · simp [row,Parts.row_blocks,beat,Matrix.sum_mul,Fintype.sum_prod_type]
  · simp [col,Parts.col_blocks,beat,Matrix.mul_sum,Fintype.sum_prod_type]
  · intro γ x; rw [row,row,← e.act]; exact ((hf x).deck _).row_eq ρ
  · intro γ x; rw [col,col,← e.act]; exact ((hf x).deck _).col_mul ρ

end Buoy

public theorem Anchorage.of_prerequisites (K : Keeps) : Anchorage where
  component e := e.component
  kept e σ := e.cash σ K
  reads e := fun hf => e.reads _ _ K hf

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Hoisting from a torsor

Produce a roof and marking through any complex point. Technique:
mark from a universal cover, then take the quotient (also useful
for arithmetic markings, via kernel). Applies including disconnected
torsor fibers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open SurfaceMetric MarkedSystems TopologicalSpace Set Curves

variable {A G : Type} [CommRing A] [Group G]

public lemma buoy_of_equivariance [Finite G] [Hoist]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ} {U : Opens ℂ}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : S → U} (reg : SurfaceMetric.Reg p) (hp : Hol p) (cap : Nonempty (Cap U))
    (ρ : deck p →* G) (pt : S → T →+* ℂ)
    (act : ∀ γ x, T.push (ρ γ) (pt x) = pt (γ.val x))
    (b : ∀ x, (pt x).comp (origin C T) = a)
    (c : ∀ x, pt x (coord C T) = p x)
    (l : ∀ w : ℂ, w ∈ U ↔ ∀ h ∈ C.holes, w ≠ a h)
    (d : ∀ t : T, Continuous (fun x => pt x t)) :
    ∃ (r : Roof p) (e : Buoy C T a r),
      (∀ x, e.eval (r.q x) = pt x) ∧ (∀ γ, e.ι (r.ψ γ) = ρ γ) := by
  obtain ⟨r,ker⟩ := Hoist.kernel_roof reg hp cap ρ.ker
    inferInstance (Subgroup.finiteIndex_ker _)
  let lift := r.ψ.liftOfSurjective (G₃ := G) r.ψ_surj
  let ι := lift ⟨ρ,ker.le⟩
  have twist γ : ι (r.ψ γ) = ρ γ :=
    congrArg (fun u => u.val γ) (lift.symm_apply_apply ⟨ρ,ker.le⟩)
  have mono : Function.Injective ι := by
    apply (injective_iff_map_eq_one _).mpr
    intro g h
    obtain ⟨γ,rfl⟩ := r.ψ_surj g
    exact ker.ge ((twist _).symm.trans h)
  have thru : Function.FactorsThrough pt r.q := by
    intro x y h
    obtain ⟨γ,hγ,rfl⟩ := (Hoist.q_iff reg r x y).mp h
    rw [← act, show ρ γ = 1 from ker.le hγ, Torsor.push_one]
  have quot := r.q_reg.cover.isQuotientMap r.q_reg.surj
  let e := pt ∘ quot.surjective.hasRightInverse.choose
  have mark x : e (r.q x) = pt x :=
    thru (quot.surjective.hasRightInverse.choose_spec _)
  refine ⟨r,⟨ι,mono,e,?_,?_,?_,?_,?_⟩,mark,twist⟩
  · intro y
    obtain ⟨x,rfl⟩ := quot.surjective y
    rw [mark]
    exact b _
  · intro y
    obtain ⟨x,rfl⟩ := quot.surjective y
    rw [mark, r.comm]
    exact c _
  · exact l
  · intro u
    refine quot.continuous_iff.mpr ?_
    simp only [Function.comp_def, mark]
    exact d _
  · intro g y
    obtain ⟨x,rfl⟩ := quot.surjective y
    obtain ⟨γ,rfl⟩ := r.ψ_surj g
    rw [twist, ← r.q_equiv, mark, mark]
    exact act γ x

section

variable {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ}

lemma push_law {x y : T →+* ℂ} (h : x.comp (algebraMap C.B T) = y.comp (algebraMap C.B T)) :
    ∃! g, T.push g x = y := by
  refine (existsUnique_congr ?_).mp
    (T.unique _ ⟨x,DFunLike.congr_fun h⟩ ⟨y,fun _ => rfl⟩)
  intro g
  rw [Sol.ext_iff, DFunLike.ext_iff]
  exact Iff.rfl

lemma rho [Algebra A T] [IsScalarTower A C.B T]
    {S : Type} [TopologicalSpace S] [PreconnectedSpace S] (o : S)
    {U : Type} {p : S → U} (e : C(S, Sol a T)) (m : U → Sol a C.B)
    (he : ∀ x, (e x).restrict C.B = m (p x)) :
    ∃ ρ : deck p →* G, ∀ γ x, T.push (ρ γ) (e x).toRingHom = (e (γ.val x)).toRingHom := by
  have cov : IsCoveringMap (Sol.restrict C.B : Sol a T → _) := Sol.isCoveringMap_restrict _
  have law (γ : deck p) : ∃! g, T.push g (e o).toRingHom = (e (γ.val o)).toRingHom := by
    apply push_law
    have h := (he o).trans (by rw [← deck_act γ o, ← he])
    exact congrArg Sol.toRingHom h
  choose g hg hu using law
  have turn (γ : deck p) (x : S) : T.push (g γ) (e x).toRingHom = (e (γ.val x)).toRingHom := by
    let σ := (T.act (g γ)⁻¹).toAlgHom.restrictScalars A
    suffices h : (fun x => (e x).comp σ) = (fun x => e (γ.val x)) from
      congrArg Sol.toRingHom (congrFun h x)
    refine cov.eq_of_comp_eq ((Sol.continuous_iff _).mpr ?_) (e.continuous.comp γ.val.continuous) ?_ o ?_
    · exact fun t => (Sol.continuous_apply (σ t)).comp e.continuous
    · funext y
      simp only [Function.comp_apply, he, deck_act]
      rw [← he]
      ext b
      exact congrArg (e y) ((T.act (g γ)⁻¹).commutes b)
    · ext t
      exact DFunLike.congr_fun (hg γ) t
  refine ⟨⟨⟨g,(hu 1 _ (T.push_one _)).symm⟩,?_⟩,turn⟩
  intro γ δ
  exact (hu _ (g γ * g δ) (by dsimp only; rw [T.push_mul,turn,turn]; rfl)).symm

lemma through [Finite G] [Hoist] (x : sea C T a) :
    ∃ (U : Opens ℂ) (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (p : S → U) (r : Roof p) (e : Buoy C T a r), x ∈ range e.into := by
  let holes := a '' (C.holes : Set A)
  have fin : holes.Finite := C.holes.finite_toSet.image a
  let U : Opens ℂ := ⟨holesᶜ, fin.isClosed.isOpen_compl⟩
  have u : (U : Set ℂ)ᶜ.Finite := (compl_compl holes).symm ▸ fin
  have l w : w ∈ U ↔ ∀ h ∈ C.holes, w ≠ a h := by
    simp [U,holes,eq_comm]
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (fin.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected
  obtain ⟨S,t,c,p,surf,simp,reg,hp⟩ := Hoist.universal U
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  have good (w : U) : ∀ h ∈ C.holes, IsUnit ((w : ℂ) - a h) :=
    fun h hh => (sub_ne_zero.mpr ((l _).mp w.property h hh)).isUnit
  let m (w : U) : Sol a C.B :=
    ⟨C.ptHom a w (good w), C.ptHom_base a w (good w)⟩
  have w (v) : m v C.w = v := C.ptHom_w _ _ (good v)
  have cm : Continuous m := (Sol.continuous_iff _).mpr <|
    C.continuous_family (fun u => (m u).toRingHom)
      (by simp [continuous_const]) (by simpa [w] using (continuous_subtype_val (p := (· ∈ U))))
  let := (origin C T).toAlgebra
  have : IsScalarTower A C.B T := IsScalarTower.of_algebraMap_eq' rfl
  rcases x with ⟨_,x,dx,rfl⟩
  let v : Sol a T := ⟨x,DFunLike.congr_fun dx⟩
  let b := v.restrict C.B
  have bw : b C.w ∈ U := (l _).mpr fun h hh => by
    have := (C.w_clear _ hh).map b
    simpa [isUnit_iff_ne_zero, sub_ne_zero] using this
  obtain ⟨o,ho⟩ := reg.surj ⟨_,bw⟩
  have h : b = m (p o) := by
    suffices b.toRingHom = (m (p o)).toRingHom by
      rw [DFunLike.ext_iff] at this
      exact Sol.ext this
    rw [ho]
    exact C.hom_ext (by simp) (w ⟨_,bw⟩).symm
  -- Same lifting lemma as e.g. Puiseux.Harbor.
  obtain ⟨e,eo,he⟩ := ((Sol.isCoveringMap_restrict C.B).existsUnique_continuousMap_lifts
    ⟨m ∘ p, cm.comp hp.continuous⟩ o v h).exists
  obtain ⟨ρ,act⟩ := rho o e m (p := p) (congrFun he)
  obtain ⟨r,g,mark,_⟩ := buoy_of_equivariance reg hp ⟨Sail.cap U u⟩ ρ
    (fun y => (e y).toRingHom) act
    (fun y => RingHom.ext (e y).commutes)
    (fun y => (DFunLike.congr_fun (congrFun he y) C.w).trans (w _)) l
    ((Sol.continuous_iff _).mp e.continuous)
  refine ⟨_,_,_,_,_,r,g,r.q o,Subtype.ext ?_⟩
  change ⇑(g.eval _) = _
  rw [mark,eo]

end

lemma whole_iff [Cover.Clopen] {k : Type} [Field k] [IsAlgClosed k]
    (C : PuncturedLineData k) (T : Torsor C.B G) (a : k →+* ℂ) :
    Whole T ↔ ConnectedSpace (sea C T a) := by
  refine ((connectedSpectrum_iff (opus' C T)).symm.trans (connected_spectrum_iff_sol a)).trans ?_
  have eq : sea C T a = range (fun x : Sol a (opus' C T) => ⇑x) := by
    ext f
    exact ⟨fun ⟨x,h,r⟩ => ⟨⟨x,DFunLike.ext_iff.mp h⟩,r⟩,
      fun ⟨x,r⟩ => ⟨x.toRingHom, RingHom.ext x.commutes, r⟩⟩
  rw [eq]
  exact Sol.isEmbedding.toHomeomorph.connectedSpace_iff

lemma island_sea [Algebra ℚ A] {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar}
    {z : Island C T b} (g : z.Good) (σ : qbar →+* ℂ) :
    ConnectedSpace (sea (C.map b) z.F σ) := by
  have := isConnected_iff_connectedSpace.mp (g.arch σ).1
  choose l hl using g.span
  let f (x : z.spot σ) (t : z.F) := price σ x.val.val (l t)
  have eq (y : z.F →+* ℂ) (hy : y.comp z.root = σ) (x : z.spot σ)
      (hx : ⇑(y.comp z.inc) = x.val.val) : ⇑y = f x := by
    funext t
    calc y t
      _ = y (price z.root z.inc (l t)) := by rw [hl]
      _ = f x t := by rw [price_map, hy, ← RingHom.coe_comp, hx]
  have mem (x : z.spot σ) : f x ∈ sea (C.map b) z.F σ := by
    obtain ⟨⟨_,x,rfl,h⟩,lit⟩ := x
    obtain ⟨y,⟨hy,hx⟩,_⟩ := g.factors h lit
    exact ⟨y,hy,eq _ hy _ (congrArg DFunLike.coe hx)⟩
  apply Function.Surjective.connectedSpace (f := fun x => ⟨_,mem x⟩)
  · rintro ⟨_,y,rfl,rfl⟩
    exact ⟨⟨⟨_,y.comp z.inc,rfl,g.line.map y⟩,g.lit.map y⟩,Subtype.ext (eq y rfl _ rfl).symm⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro t
    unfold f
    induction l t with
    | nil => exact continuous_const
    | cons p _ ih =>
      exact (continuous_const.mul ((continuous_apply p.2).comp
        (continuous_subtype_val.comp continuous_subtype_val))).add ih

lemma auto (a : A →+* ℂ) (C : PuncturedLineData A) (T : Torsor C.B G) (h : Whole T) :
    Function.Bijective T.act := by
  obtain ⟨x⟩ := T.nonempty (a.comp C.retraction)
  constructor
  · intro g g' he
    apply inv_injective
    apply (T.bijective_pushSol x).injective
    simp [Torsor.pushSol,he]
  · intro φ
    obtain ⟨g,hg⟩ := (T.bijective_pushSol x).surjective (x.comp φ.toAlgHom)
    refine ⟨g⁻¹,AlgEquiv.coe_toAlgHom_injective ?_⟩
    refine Algebra.FormallyUnramified.ext_of_idem x.toRingHom (fun e he he0 => ?_)
      (fun t => DFunLike.congr_fun hg t)
    exact (h.2 _ he).resolve_right (by rintro rfl; simp at he0)

lemma angles {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → U} {r : Roof p} [Finite G]
    {C : PuncturedLineData A} {T : Torsor C.B G} {a : A →+* ℂ} (e : Buoy C T a r) :
    (∀ x ∈ range e.into, range e.into = connectedComponent x) ∧
    (ConnectedSpace (sea C T a) ↔ Function.Surjective e.into) ∧
    (Function.Surjective e.into ↔ Function.Surjective e.ι) := by
  have f := e.component
  refine ⟨fun x hx => le_antisymm (f.conn.2.subset_connectedComponent hx)
    (f.clop.connectedComponent_subset hx), ⟨fun _ => ?_,
      fun h => h.connectedSpace f.emb.continuous⟩, ?_, f.full⟩
  · exact range_eq_univ.mp (f.clop.eq_univ f.conn.1)
  · intro h g
    obtain ⟨x⟩ := (inferInstance : Nonempty r.T)
    apply (f.stabilizer g x).mp
    have b : (T.push g (e.eval x)).comp (origin C T) = a := by
      refine Eq.trans ?_ (e.base x)
      ext t
      simp [origin]
    obtain ⟨y,hy⟩ := h ⟨_,_,b,rfl⟩
    exact ⟨y,DFunLike.coe_injective (congrArg Subtype.val hy)⟩

public theorem Bearings.of_prerequisites [Hoist] [Cover.Clopen] : Bearings where
  up u _ _ _ _ _ hp hh hf :=
    ⟨Hoist.cap_cover hh hp.cover hf ⟨Sail.cap _ u⟩, hp.finite hf⟩
  start C T a := by
    obtain ⟨x⟩ := T.nonempty (a.comp C.retraction)
    refine ⟨⟨_, x.toRingHom, ?_, rfl⟩⟩
    ext t
    simp [origin]
  through := Jet.through
  course := angles
  connected := whole_iff
  island g := (whole_iff _ _ _).mpr (island_sea g qbar.subtype)
  automorphisms := auto

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
