module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopBook
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopPassages
public import OAI.NumberTheory.Transcendence.Curves.Integrals.HolMat
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import OAI.NumberTheory.Transcendence.Shared.Matrix.UnitriangularGrowth
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
import OAI.NumberTheory.Transcendence.Shared.MatOp
import OAI.NumberTheory.Transcendence.Shared.PowBound
import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDisk

/-!
# Loop book for a punctured line

Combines archimedean holonomies, formal dlog series, disk transport,
path frames, and disk paths on ℓ-sheets.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves Continuation Matrix Kernel MatrixApprox Filter
open scoped Topology
open Real (exp)

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {α : Type} [Finite α] {p : ℕ} [Fact p.Prime]

local notation "inc" => algebraMap K ℂ
local notation "ι" => AlgHom.toRingHom (inclQbar K)

namespace Letter

variable {d : Letter K α} {ρ : qbar →+* ℂ_[p]}

/-! ## Dense disk vertices -/

structure Setup (d : Letter K α) (ρ : qbar →+* ℂ_[p]) where
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  incl : K ≤ F
  dense : Dense (F : Set ℂ)
  adm : d.Admissible ρ
  t : ℝ
  pos : 0 < t
  near : ‖ρ d.qb - ρ d.qa‖ ≤ exp (-t)

namespace Setup

attribute [instance] nf

lemma exists_setup (hd : d.Admissible ρ) : Nonempty (Setup d ρ) := by
  obtain ⟨F,_,incl,dense⟩ := exists_dense_nf K
  obtain ⟨r,h,g⟩ := exists_between hd.2.2
  have : 0 < r := lt_of_le_of_lt (by positivity) h
  exact ⟨⟨F,incl,dense,hd,-Real.log r,neg_pos.mpr (Real.log_neg this g),
    by simpa [Real.exp_log this] using h.le⟩⟩

variable (S : Setup d ρ)

structure Vertex where
  q : qbar
  mem : (q : ℂ) ∈ S.F
  ok : ‖ρ q - ρ d.qa‖ ≤ exp (-S.t)

lemma rad_lt : exp (-S.t) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr S.pos)

lemma safe (v : S.Vertex) : Safe (ρ ∘ d.qc) (ρ v.q) :=
  S.adm.2.1.shift (v.ok.trans_lt S.rad_lt)

lemma vertex_regular (v : S.Vertex) : d.L.d.eval₂ ι v.q ≠ 0 := by
  apply mt (congrArg ρ)
  rw [Polynomial.hom_eval₂,map_zero]
  exact regular ρ (S.safe v)

lemma both_dense : S.F.carrier ⊆ closure (Set.range (fun v : S.Vertex => (v.q : ℂ))) := by
  intro x hx
  let c : ℕ → qbar := fun n =>
    (d.qa + (p:qbar)^n * inclQbar S.F ⟨x,hx⟩) / (1 + (p:qbar)^n)
  have hfin : Tendsto (fun n => ρ (c n)) atTop (𝓝 (ρ d.qa)) := by
    have hp : Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap']
        exact Padic.norm_p_lt_one)
    simpa [c] using! ((tendsto_const_nhds (x := ρ d.qa)).add
      (hp.mul_const (ρ (inclQbar S.F ⟨x,hx⟩)))).div
      (hp.const_add 1) (by simp)
  have hcoe (n) : (c n : ℂ) = (d.qa + (p:ℂ)^n * x) / (1 + (p:ℂ)^n) := by
    simp [c]
  have hinf : Tendsto (fun n => (c n : ℂ)) atTop (𝓝 x) := by
    have hp : Tendsto (fun n : ℕ => (p : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [norm_inv,Complex.norm_natCast]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    have g (n) : (c n : ℂ) = ((p:ℂ)⁻¹ ^ n * d.qa + x) / ((p:ℂ)⁻¹ ^ n + 1) := by
      have : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [hcoe,inv_pow]
      field_simp
    simpa [g] using! ((hp.mul_const (d.qa : ℂ)).add_const x).div
      (hp.add_const 1) (by simp)
  apply mem_closure_of_tendsto hinf
  filter_upwards [hfin.eventually (Metric.closedBall_mem_nhds _ (Real.exp_pos (-S.t)))]
    with n hn
  rw [dist_eq_norm] at hn
  refine ⟨⟨_,?_,hn⟩,rfl⟩
  rw [hcoe]
  have hp := S.F.pow_mem (S.F.natCast_mem p) n
  exact S.F.div_mem (S.F.add_mem (S.incl (d.a d.z).property) (S.F.mul_mem hp hx))
    (S.F.add_mem S.F.one_mem hp)

def ground : Ground p where
  k := K
  L := d.L
  emb := ι
  V := S.Vertex
  pt := Vertex.q
  regular := S.vertex_regular
  z v := ⟨v.q,fun h => ((map_ne_zero qbar.val.toRingHom).mpr (S.vertex_regular v)) (by
    rw [Polynomial.hom_eval₂]
    exact (Line.mem_poles ..).mp h)⟩
  pt_eq _ := rfl
  dense z := by
    rw [closure_subtype,← Set.range_comp]
    exact closure_minimal S.both_dense isClosed_closure (S.dense z.val)
  ρ := ρ
  t := S.t
  tpos := S.pos
  int v := by
    rw [← dist_zero_right]
    refine (IsUltrametricDist.dist_triangle_max _ (ρ d.qa) _).trans ?_
    rw [dist_zero_right,dist_eq_norm]
    exact max_le (v.ok.trans S.rad_lt.le) S.adm.1
  close v w := by
    rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ (ρ d.qa) _).trans ?_
    rw [dist_comm _ (ρ v.q),dist_eq_norm,dist_eq_norm]
    exact max_le w.ok v.ok
  disk v _ h := regular ρ ((S.safe v).shift h)

def west : S.ground.V :=
  ⟨d.qa,S.incl (d.a d.z).property, by simpa using (Real.exp_pos (-S.t)).le⟩

def east : S.ground.V :=
  ⟨d.qb,S.incl (d.b d.z).property,S.near⟩

lemma disk_ok (δ : GK K) (h : (δ : GQ) ∈ GK S.F) :
    S.ground.FinitePlace (leftEmb ρ δ) where
  emb := RingHom.ext fun x => congrArg _ (fix_q δ x)
  pt v := congrArg _ (fix_q (K := S.F) ⟨_,h⟩ ⟨_,Vertex.mem v⟩)

lemma arch_ok (δ : GK K) (h : (δ : GQ) ∈ GK S.F) :
    S.ground.Arch (rightEmb δ) where
  emb := emb_base δ
  pt v := congrArg qbar.val (fix_q (K := S.F) ⟨_,h⟩ ⟨_,Vertex.mem v⟩)

end Setup

/-! ## Archimedean track -/

section
omit [NumberField K]
variable (d)

def sheet : Cover d.L := { carrier := d.L.R }

abbrev forms : α → KaehlerDifferential K d.sheet := poleDlog d.c
abbrev eqv : d.sheet.Pt inc ≃ₜ Curves.U (d.L.poles inc) := d.L.solEquiv inc
abbrev plane := Curves.U (d.L.poles inc)

def point (x : d.plane) : d.sheet.Fiber inc x :=
  ⟨d.eqv.symm x,congrArg Subtype.val (d.eqv.apply_symm_apply x)⟩

variable [DecidableEq α] (n : ℕ)

def archMat {x y : d.plane} (γ : πpath x y) : GL (Word α n) ℂ :=
  holMat d.forms n (γ.map (d.eqv.symm : C(↥d.plane,d.sheet.Pt inc)))

lemma arch_cast {x y x' y' : d.plane} (γ : πpath x y) (hx : x' = x) (hy : y' = y) :
    d.archMat n (γ.cast hx hy) = d.archMat n γ := by
  subst x' y'; simp

abbrev down (x y) := PathBasis.viaHomeo d.eqv x y

lemma arch_map {x y : d.sheet.Pt inc} (γ : πpath x y) :
    d.archMat n (γ.map d.forgetLine) = holMat d.forms n γ := by
  exact (holMat_cast ..).symm.trans
    (congrArg _ ((d.down x y).symm_apply_apply γ))

lemma arch_lift {x y : d.plane} (γ : πpath x y) (a : d.sheet.Fiber inc x) :
    d.archMat n γ = holMat d.forms n (d.sheet.lift γ a) := by
  rw [← arch_map]
  change _ = d.archMat n ((d.sheet.lift γ a).map (d.sheet.projC inc))
  rw [Cover.proj_lift,arch_cast]

lemma arch_forward (x : d.plane) (t) :
    d.archMat n (direct x (toU _ t)) = d.sheet.forward d.forms n x (d.point x) t :=
  d.arch_lift n _ _

lemma arch_analytic (x : d.plane) (i j) :
    AnalyticAt ℂ (fun t => (d.archMat n (direct x (toU _ t))).val i j) (x : ℂ) := by
  simp_rw [arch_forward]
  exact Cover.analytic_forward _ _ _ _ _ (by simp) i j

def system : Continuation.System (d.L.poles inc) (Word α n) where
  T γ := (d.archMat n γ).val
  refl x := by simp [archMat]
  trans γ η := by simp [archMat,holMat_trans]
  analytic := d.arch_analytic n
  analytic_rev x i j := by
    have h (y) : d.archMat n (direct y x) = (d.archMat n (direct x y))⁻¹ := by
      rw [← direct_symm,archMat,πpath.map_symm,holMat_symm,archMat]
    simp_rw [h]
    exact analyticAt_GL_inv _ (d.arch_analytic n x) i j

lemma growth :
    ∃ N : ℕ, ∀ s : ℝ, 2 ≤ s → ∀ {x y},
      Edge s x y → ∀ i j, ‖(d.system n).T (direct x y) i j‖ ≤ s ^ N := by
  obtain ⟨N,h⟩ := d.sheet.holMat_growth d.forms n inc
  refine ⟨N,fun s hs x y e => ?_⟩
  change ∀ i j, ‖(d.archMat ..).val i j‖ ≤ _
  rw [d.arch_lift _ _ (d.point x)]
  exact h s hs _ _ e _

end

/-! ## Formal frames -/

open PowerSeries Series
variable {R R' : Type} [Field R] [Field R'] [DecidableEq α] (n : ℕ)

def fundamental (c : α → R) (x : R) : GL (Word α n) R⟦X⟧ :=
  ((isUnit_of_aug_one (aug_frame n c x)).map leftMatrix).unit

lemma fundamental_val (c : α → R) (x : R) :
    (fundamental n c x).val = leftMatrix (frame n c x) := rfl

lemma fundamental_map (c : α → R) (x : R) (τ : R →+* R') :
    GeneralLinearGroup.map (PowerSeries.map τ) (fundamental n c x) =
      fundamental n (τ ∘ c) (τ x) := by
  apply Units.ext
  change (fundamental ..).val.map _ = _
  rw [fundamental_val,map_leftMatrix,map_frame,fundamental_val]

section
omit [NumberField K]
variable (d) {τ : K →+* R}

omit [DecidableEq α] in
lemma form_series (x : R) (a : d.sheet.Fiber τ x) (i : α) :
    d.sheet.taylor a.val (d.sheet.ω.symm (d.forms i)) = dlog x (τ (d.c i)) := by
  let u : d.sheet.carrierˣ := poleUnit d.c i
  have hu : u.val = d.sheet.t - algebraMap _ _ (d.c i) := poleUnit_val ..
  have hω : d.sheet.ω.symm (d.forms i) = (u⁻¹).val := by
    rw [LinearEquiv.symm_apply_eq,Cover.ω_apply]
    have h : d.forms i = (u⁻¹).val • KaehlerDifferential.D K _ u.val := poleDlog_eq ..
    rw [h,hu,map_sub,Derivation.map_algebraMap,sub_zero]
  have hx : x ≠ τ (d.c i) := by
    rw [← a.property]
    exact sub_ne_zero.mp (isUnit_t_sub d.c a.val i).ne_zero
  rw [hω]
  refine (u.isUnit.map (d.sheet.taylor a.val)).mul_left_cancel ?_
  rw [← map_mul,Units.mul_inv,map_one,hu,map_sub,Cover.taylor_t,a.property,
    Cover.taylor_algebraMap,mul_comm]
  rw [add_comm,add_sub_assoc,← map_sub,dlog_mul hx]

lemma fundamental_eq (x : R) (a : d.sheet.Fiber τ x) :
    fundamental n (τ ∘ d.c) x = d.sheet.holMatSeries d.forms n a.val := by
  apply Units.ext
  rw [fundamental_val,Cover.holMatSeries_val,Cover.holSeries]
  simp_rw [d.form_series x a]; rfl

lemma system_H (x : d.plane) :
    (d.system n).H x = (fundamental n (inc ∘ d.c) x).val := by
  rw [d.fundamental_eq _ _ (d.point x)]
  ext1 i j
  rw [← Cover.taylor_forward]
  change taylorSeries _ (fun z => (d.archMat ..).val i j) = _
  simp_rw [arch_forward]

end

lemma system_IH {A : Finset ℂ} {J : Type} [DecidableEq J] [Fintype J]
    (s : Continuation.System A J) (x) :
    s.I x * s.H x = 1 := by
  ext1 i j
  have h (y) : s.T (direct y x) * s.T (direct x y) = 1 := by
    rw [← direct_symm x y,← s.trans]
    simp [s.refl]
  simp only [Matrix.mul_apply,System.I,System.H,of_apply]
  simp_rw [← taylorSeries_fun_mul (s.analytic_rev _ _ _) (s.analytic _ _ _)]
  rw [← taylorSeries_fun_sum]
  · simp_rw [← Matrix.mul_apply,h]
    simp [Matrix.one_apply]
  · exact fun k _ => (s.analytic_rev _ _ _).mul (s.analytic _ _ _)

omit [NumberField K] in
lemma system_I (x : d.plane) :
    (d.system n).I x = ((fundamental n (inc ∘ d.c) x)⁻¹).val := by
  symm
  apply Units.inv_eq_of_mul_eq_one_left
  rw [← d.system_H]
  exact system_IH ..

lemma cheap {J : Type} [Finite J] {M : Matrix J J qbar⟦X⟧}
    (h : ∀ i j, Arith.LinearJetHeight (M i j)) : SeriesCheap M := by
  obtain ⟨C,hC,b⟩ := Arith.LinearJetHeight.family (F := Function.uncurry M) (fun _ => h _ _)
  exact ⟨C+1,by positivity,fun n => (b n).trans (by gcongr; linarith)⟩

namespace Setup
variable (S : Setup d ρ)
-- S after n

def alg (v : S.ground.V) := fundamental n d.qc (S.ground.pt v)

lemma alg_height [Cover.WindowKit] (v : S.ground.V) :
    SeriesCheap (S.alg n v).val ∧ SeriesCheap ((S.alg n v)⁻¹).val := by
  let a : d.sheet.Fiber ι (S.ground.pt v) :=
    ⟨polePt d.c _ _ ((poleLine_eval ..).mp (S.ground.regular v).isUnit),polePt_t ..⟩
  rw [show S.alg n v = _ from d.fundamental_eq n _ a]
  exact ⟨cheap (Cover.holMatSeries_height _ _ _ _),cheap (Cover.holMatSeries_inv_height _ _ _ _)⟩

lemma alg_arch (v) {σ} (h : S.ground.Arch σ) :
    GeneralLinearGroup.map (PowerSeries.map σ) (S.alg n v) =
      fundamental n (inc ∘ d.c) (S.ground.z v) := by
  rw [alg,fundamental_map,h.pt]
  congr 1
  exact funext fun i => RingHom.congr_fun h.emb (d.c i)

omit [DecidableEq α] in
lemma disk_safe (v) : Safe (ρ ∘ d.qc) (S.ground.w v) := S.safe v

def lift (v : S.ground.V) : GL (Word α n) (Tate ℂ_[p] S.ground.r) :=
  ((isUnit_of_aug_one (aug_diskFrame n (S.disk_safe v) S.ground.r_lt)).map leftMatrix).unit

lemma lift_val (v) :
    (S.lift n v).val = leftMatrix (diskFrame n (S.disk_safe v) S.ground.r_lt) := rfl

lemma alg_disk (v) {σ} (h : S.ground.FinitePlace σ) :
    GeneralLinearGroup.map (PowerSeries.map σ) (S.alg n v) =
      GeneralLinearGroup.map Tate.forget.toRingHom (S.lift n v) := by
  have eqn : σ ∘ d.qc = ρ ∘ d.qc := funext fun i => RingHom.congr_fun h.emb (d.c i)
  rw [alg,fundamental_map,h.pt,eqn]
  apply Units.ext
  change _ = (S.lift n v).val.map _
  rw [fundamental_val,lift_val,map_leftMatrix,map_diskFrame]

def link (x y) := leftMatrix (disk n (ρ ∘ d.qc) (S.ground.w x) (S.ground.w y))

lemma shift (x y) :
    ((S.lift n y)⁻¹).val *
      (S.lift n x).val.map (Tate.translate (S.ground.close_r x y)).toRingHom =
    (S.link n x y).map (algebraMap ℂ_[p] _) := by
  apply (S.lift n y).isUnit.mul_left_cancel
  rw [← mul_assoc,Units.mul_inv,one_mul,lift_val,lift_val,link,map_leftMatrix,map_leftMatrix,
    translate_diskFrame,map_mul]

omit [DecidableEq α] in
lemma in_disk (x y) : ‖S.ground.w y - S.ground.w x‖ < 1 :=
  (S.ground.close_r x y).trans_lt S.ground.r_lt

lemma trans (x y z) : S.link n y z * S.link n x y = S.link n x z := by
  rw [link,link,link,← map_mul,disk_trans n (S.disk_safe x) (S.in_disk x y) (S.in_disk y z)]

def track [Cover.WindowKit] : Track S.ground (Word α n) where
  c := d.system n
  growth := by
    obtain ⟨N,h⟩ := d.growth n
    refine ⟨N,fun r hr x y e i j => ?_⟩
    rw [mul_comm,Real.exp_nat_mul]
    exact h _ (by linarith [Real.add_one_le_exp r]) e i j
  H x := (S.alg n x).val
  I x := ((S.alg n x)⁻¹).val
  cheapH x := (S.alg_height n x).1
  cheapI x := (S.alg_height n x).2
  archH h x := (congrArg Units.val (S.alg_arch n x h)).trans (d.system_H ..).symm
  archI h x := (congrArg (fun m => (m⁻¹).val) (S.alg_arch n x h)).trans (system_I ..).symm
  diskH x := (S.lift n x).val
  diskI x := ((S.lift n x)⁻¹).val
  finiteH h x := congrArg Units.val (S.alg_disk n x h)
  finiteI h x := congrArg (fun m => (m⁻¹).val) (S.alg_disk n x h)
  B := S.link n
  shift := S.shift n
  trans := S.trans n

end Setup

/-! ## Disk twist -/

lemma twist_left {A : Type} [CommRing A] (u : (TWords R α n)ˣ) (τ : R →+* A)
    (y : TWords A α n) :
    Commute ((((adjoint u)⁻¹).val * leftMatrix u.val).map τ) (leftMatrix y) := by
  have h : ((adjoint u)⁻¹).val * leftMatrix u.val =
      toMatrix (LinearMap.mulRight R u.val) := by
    apply (adjoint u).isUnit.mul_left_cancel
    rw [← mul_assoc,Units.mul_inv,one_mul,leftMatrix_eq,adjoint,toGL_val,← toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro x
    change u.val * x = u.val * (x * u.val) * (u⁻¹).val
    simp [mul_assoc]
  rw [h,(toMatrix_map_iff _ (LinearMap.mulRight A (Series.map τ u.val)) τ).mpr
    (fun x => map_mul (Series.map τ) x u.val),leftMatrix_eq]
  show _ * _ = _ * _
  rw [← toMatrix_comp,← toMatrix_comp]
  congr 1
  exact LinearMap.ext fun _ => mul_assoc ..

lemma Setup.twist (S : Setup d ρ) (σ : qbar →+* ℂ_[p]) (v) :
    let m := (((d.pair ρ n).tr⁻¹).val * S.link n S.west S.east).map PowerSeries.C
    Commute m ((S.alg n v).val.map (PowerSeries.map σ)) ∧
      Commute m (((S.alg n v)⁻¹).val.map (PowerSeries.map σ)) := by
  intro m
  suffices h : Commute m (GeneralLinearGroup.map (PowerSeries.map σ) (S.alg n v)).val from
    ⟨h,h.units_inv_right⟩
  rw [Setup.alg,fundamental_map,fundamental_val]
  exact twist_left n (d.U ρ n) PowerSeries.C _

/-! ## Growth on short loops -/

section
omit [NumberField K]
variable (d)
variable (b : PathBasis (OAI.NumberTheory.Transcendence.Sol (algebraMap K ℂ) d.L.R) α)
variable (z : OAI.NumberTheory.Transcendence.Sol (algebraMap K ℂ) d.L.R)

/-- Integral Betti transport of downstairs loops. -/
def turn (γ : πpath (d.forgetLine z) (d.forgetLine z)) : GL (Word α n) ℤ :=
  action b n ((d.down z z).symm γ)

lemma turn_down (γ) : d.turn n b z (d.down z z γ) = action b n γ :=
  congrArg (action b n) ((d.down z z).symm_apply_apply γ)

lemma turn_inverse (γ) : d.turn n b z γ.symm = (d.turn n b z γ)⁻¹ := by
  obtain ⟨g,rfl⟩ := (d.down z z).surjective γ
  have h : (d.down z z g).symm = d.down z z g.symm := (πpath.map_symm ..).symm
  rw [h,turn_down,turn_down]
  exact action_symm b n g

lemma span_turn :
    Submodule.span ℤ (Set.range (fun γ =>
      (d.turn n b z γ).val *ᵥ seed α n)) = ⊤ := by
  apply top_unique
  rw [← span_seed b n z]
  apply Submodule.span_mono
  rintro _ ⟨γ,rfl⟩
  exact ⟨d.down z z γ, congrArg (fun g => g.val *ᵥ seed α n) (d.turn_down n b z γ)⟩

def grade {n : ℕ} (w : Word α n) : Grade := OrderDual.toDual w.val.length

lemma upper {x y} (γ : πpath x y) :
    ((d.system n).T γ).BlockUnitriangular grade := by
  change (d.archMat n γ).val.BlockUnitriangular _
  rw [archMat,holMat_val]
  apply blockUnitriangular_leftMatrix
  rw [regularHolonomy,aug_apply,holonomy_nil]

lemma turn_upper (γ) : (d.turn n b z γ).val.BlockUnitriangular grade := by
  let p := (d.down z z).symm γ
  have eq : (d.turn n b z γ).val = leftMatrix (b.bettiLabel ℤ n p).val :=
    (congrArg Units.val (b.transportGL_same_eq z p)).trans (labelGL_val _)
  rw [eq]
  exact blockUnitriangular_leftMatrix _ (b.aug_betti ..)

lemma short_bound (s B : ℝ) (hb : 0 ≤ B)
    (h : ∀ {x y}, Edge s x y → ∀ i j, ‖(d.system n).T (direct x y) i j‖ ≤ B)
    {x y m} {γ : πpath x y} (hg : Short s m γ) :
    ∀ i j, ‖(d.system n).T γ i j‖ ≤ (1 + m * (Fintype.card (Word α n) * B)) ^
      Fintype.card (Word α n) := by
  obtain ⟨l,hl,eqn,each⟩ :
      ∃ l : List (Matrix (Word α n) (Word α n) ℂ), l.length = m ∧
        l.prod = (d.system n).T γ ∧
        ∀ A ∈ l, A.BlockUnitriangular grade ∧ ∀ i j, ‖A i j‖ ≤ B := by
    induction hg with
    | refl => exact ⟨[],rfl,((d.system n).refl _).symm,by simp⟩
    | step _ e ih =>
      obtain ⟨l,hj,hp,hh⟩ := ih
      rw [System.trans,← hp]
      refine ⟨_ :: l,by simp [hj],List.prod_cons,?_⟩
      exact List.forall_mem_cons.mpr ⟨⟨d.upper ..,h e⟩,hh⟩
  rw [← eqn,← hl]
  exact entry_norm_prod_le l hb (fun A h => (each A h).1) (fun A h => (each A h).2)

abbrev period := b.compGL (poleDlog d.c) n z z

variable [CurveTopo] [FreeLine] [Curves.Perfect]

lemma matches_turn (γ) :
    (d.system n).T γ = (dress (d.period n b z) (d.turn n b z γ)).val := by
  obtain ⟨g,rfl⟩ := (d.down z z).surjective γ
  rw [turn_down]
  exact (congrArg Units.val (d.arch_map n g)).trans (dress_action d.c b n g).symm

open scoped Matrix.Norms.Operator

lemma undress (γ) (i j) :
    let P := d.period n b z
    ((d.turn n b z γ).val i j).natAbs ≤
      ‖(P⁻¹).val‖ * ‖(d.system n).T γ‖ * ‖P.val‖ := by
  intro P
  let g := d.turn n b z γ
  have eqn : (igl ℂ g).val = (P⁻¹).val * (d.system n).T γ * P.val := by
    rw [d.matches_turn n b z]
    exact congrArg Units.val
      (show igl ℂ g = P⁻¹ * (P * igl ℂ g * P⁻¹) * P by group)
  calc
    _ = ‖(igl ℂ g).val i j‖ := by change ((g.val i j).natAbs : ℝ) = ‖(g.val i j : ℂ)‖; simp
    _ ≤ _ := (entry_le_opNorm ..).trans (by
      rw [eqn]
      exact (norm_mul_le ..).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)))

lemma turn_growth :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ γ (m : ℕ),
      (m : ℝ) ≤ (s : ℝ)^401 → Short s m γ → Upper grade C s (d.turn n b z γ) := by
  obtain ⟨N,hN⟩ := d.growth n
  let k := Fintype.card (Word α n)
  let P := d.period n b z
  have h : PowBound (fun s : ℝ => ‖(P⁻¹).val‖ *
      (k * (1 + s ^ 401 * (k * s ^ N)) ^ k) * ‖P.val‖) (fun s => s) := by fun_prop
  obtain ⟨C,hC,c⟩ := (h.bound.and (eventually_gt_atTop 0)).exists
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_ge_atTop 2] with s hs γ m hm hg
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have sg := d.short_bound n s ((s:ℝ)^N) (by positivity) (hN _ hs') hg
  refine ⟨d.turn_upper ..,?_⟩
  intro i j
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow]
  refine (d.undress n b z γ i j).trans (le_trans ?_ (hC _ hs'))
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (opNorm_le_card (by positivity) ?_) (norm_nonneg _)) (norm_nonneg _)
  intro i j
  exact (sg i j).trans (by unfold k; gcongr)

end

/-! ## The book and sheets -/

variable [CurveTopo] [FreeLine] [Curves.Perfect]
  [CurveComponents] [ProGalois] [Cover.WindowKit]

namespace Setup
variable (S : Setup d ρ) (ℓ : Nat.Primes)

def book : Book (d.pair ρ n) ℓ where
  G := S.ground
  T := S.track n
  x := S.west
  y := S.east
  left := d.turn n d.l d.x
  right := d.turn n d.r d.y
  iso := d.matches_turn n d.l d.x
  iso' := d.matches_turn n d.r d.y
  inverse := d.turn_inverse n d.l d.x
  back := (S.trans n S.east S.west S.east).trans (by rw [link,disk_refl,map_one])
  twist := S.twist n
  seed := seed α n
  fixed := d.fixed_seed ρ n ℓ
  span := d.span_turn n d.l d.x
  b := grade
  C := (d.turn_growth n d.r d.y).choose
  pos := (d.turn_growth n d.r d.y).choose_spec.1
  growth := (d.turn_growth n d.r d.y).choose_spec.2
  F := S.F
  finite := S.nf
  disk := S.disk_ok
  arch δ σ hδ hσ := S.arch_ok (σ*δ) (mul_mem hσ hδ)
variable {n} {ℓ} {k : ℕ} (D : d.L.PathSheet d.a α n (ℓ.val^k))
  [Cover.DiskKit] (hℓ : ℓ.val ≠ p)

def deck : Deck S.ground where
  A := D.E
  hc := D.E.isCoveringMap inc
  deg_pos := deg_pos D
  split := (D.regular ι).1
  reg := D.regular ι
  unit := deg_unit D hℓ
  connect h x y := disk_connect _ D hℓ (by
    rw [h.pt,h.pt]
    exact S.in_disk _ _) (by
      erw [h.pt,h.emb]
      exact S.ground.disk x)

def labels : (S.book n ℓ).Labelling (S.deck D hℓ) k where
  frame := tag D
  left i γ := by
    obtain ⟨g,rfl⟩ := (d.down d.x d.x).surjective γ
    exact (tag_step D g i).trans (by rw [← d.turn_down n d.l d.x g]; rfl)
  right δ σ hδ _ i j γ e := by
    obtain ⟨g,rfl⟩ := (d.down d.y d.y).surjective γ
    exact (tag_pass ρ D δ σ
      ((S.deck D hℓ).connect (S.disk_ok δ hδ) S.west S.east)
      i j g e).trans (by rw [← d.turn_down n d.r d.y g]; rfl)
include hℓ in
lemma ready [Line.PathSheets] : (S.book n ℓ).Ready := by
  refine ⟨Nat.card (Word α n),fun k => ?_⟩
  obtain ⟨D⟩ := Line.PathSheets.nonempty d.l d.a n (ℓ.val ^ k)
  exact ⟨S.deck D hℓ,deg_size D,⟨S.labels D hℓ⟩⟩

end Setup
end Letter

public theorem Drive.assemblyStep
    [CurveTopo] [FreeLine] [Curves.Perfect] [CurveComponents] [ProGalois]
    [Cover.WindowKit] [Cover.DiskKit] [Line.PathSheets] (rule : BookRule) : Drive := by
  intro K _ p _ ρ α _ _ d hd n ℓ hℓ
  obtain ⟨S⟩ := Letter.Setup.exists_setup hd
  exact rule (S.book n ℓ) (S.ready hℓ)

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
