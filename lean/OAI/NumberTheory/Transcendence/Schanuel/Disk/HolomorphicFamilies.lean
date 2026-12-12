module

public import OAI.NumberTheory.Transcendence.Schanuel.Disk.Submean
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellSum
public import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Holomorphic ribbons

Like pads but without cost restriction. Thus even fixed doors of unbounded
operator cost (involving diagonal scores) can act without the need for
approximations, and we still have good closure properties and volume
comparisons.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

open Menu Presentation Circuit

variable {ι : Type} [Sound] {W : Env ι}
variable {A B : ThermalReg W.thermalScale}
local notation "𝔻" => closedBall (0 : ℂ) 1

def Ribbon (s : (ι → ℂ) → Cell W A) : Prop :=
  ∃ (X : ThermalReg W.thermalScale) (x : Cell W X)
    (M : ∀ i, ℂ → Matrix (A i) (X i) ℂ),
    (∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) 𝔻) ∧
    ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (s z) (fun i => M i (z i))

theorem Pad.ribbon (S : Pad W A) : Ribbon S :=
  ⟨S.src,S.x,S.mat,S.hol,S.pushes⟩

open scoped Kronecker Matrix.Norms.L2Operator

namespace Ribbon

variable {s : (ι → ℂ) → Cell W A}

theorem eq_of_eventuallyEq (hs : Ribbon s)
    {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (h : z =ᶠ[W.U] w) : s z = s w := by
  obtain ⟨_,_,_,_,p⟩ := hs
  exact ((p z hz).congr' (p w hw).surj (h.mono fun _ => congrArg _)).unique (p w hw)

theorem const (a : Cell W A) : Ribbon (fun _ => a) :=
  ⟨_,a,fun _ _ => 1, fun _ _ _ => analyticOnNhd_const, fun _ _ => .refl _⟩

theorem comp (hs : Ribbon s) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) 𝔻) (hm : ∀ i, Set.MapsTo (f i) 𝔻 𝔻) :
    Ribbon (fun z => s (fun i => f i (z i))) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  exact ⟨X,x,fun i z => M i (f i z), fun i j k => (h i j k).comp (hf i) (hm i),
    fun _ hz => p _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (hz i))))⟩

theorem push (hs : Ribbon s) {M : ∀ i, ℂ → Matrix (B i) (A i) ℂ}
    (hM : ∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) 𝔻)
    {t : (ι → ℂ) → Cell W B}
    (p : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes (s z) (t z) (fun i => M i (z i))) :
    Ribbon t := by
  obtain ⟨X,x,N,hN,p'⟩ := hs
  exact ⟨X,x,fun i z => M i z * N i z,
    fun i j k z hz => analyticAt_matrix_mul (M i) (N i)
      (fun _ _ => hM i _ _ z hz) (fun _ _ => hN i _ _ z hz) j k,
    fun z hz => (p' z hz).trans (p z hz)⟩

theorem gate [HasCellAction] (hs : Ribbon s) (g : A ⇝ B) :
    Ribbon (fun z => run g (s z)) :=
  hs.push (M := fun i _ => g.mat i) (fun _ _ _ => analyticOnNhd_const)
    (fun _ _ => Cell.pushes_run ..)

theorem tensor [HasCellAction] [HasInterchange] (hs : Ribbon s)
    {t : (ι → ℂ) → Cell W B} (ht : Ribbon t) :
    Ribbon (fun z => s z ⊠ t z) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  obtain ⟨Y,y,N,k,q⟩ := ht
  exact ⟨_,x ⊠ y, fun i z => M i z ⊗ₖ N i z, fun _ _ _ => (h _ _ _).mul (k _ _ _),
    fun z hz => (p z hz).pack (q z hz)⟩

/-- An exponential scalar matrix acts exactly by shift in a cloud. -/
theorem pushes_shift (x : Cell W A)
    {c : ι → ℂ} {r : ℝ} (hc : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
    Pushes x (ShiftedLattice.shift x r) (fun i => Complex.exp (c i / W.t i) • 1) := by
  have toll {c : ι → ℂ} {r : ℝ} (h : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
      Toll W.thermalScale (fun i => ‖Complex.exp (c i / W.t i)‖) r := by
    intro a ha
    filter_upwards [h.eventually (ge_mem_nhds ha)] with i hi
    rw [Complex.norm_exp, Complex.div_ofReal_re]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hi (W.t_pos i).le)
  refine Pushes.of_inverse (U := fun i => Complex.exp ((-c i) / W.t i) • 1)
    ?_ ((Sends.refl x).smul (toll hc))
    (shift_sends.mpr ((Sends.refl x).smul (toll hc.neg)))
  intro i
  rw [smul_mul_assoc, Matrix.one_mul, smul_smul, neg_div, ← Complex.exp_add]
  simp

theorem vary (hs : Ribbon s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f 𝔻) :
    Ribbon (fun z => shift (s z) (f (limUnder W.U z)).re) := by
  refine hs.push (M := fun i z => Complex.exp (f z / W.t i) • 1)
    (fun _ _ _ => hf.div_const.cexp.mul analyticOnNhd_const)
    (fun z hz => pushes_shift _ ?_)
  have hz' : ∀ᶠ i in W.U, z i ∈ 𝔻 :=
    Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (hz i)
  obtain ⟨ζ,hζ,k⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' (W.U.map z) hz'
  change Tendsto z W.U (𝓝 ζ) at k
  rw [k.limUnder_eq]
  exact (Complex.continuous_re.tendsto _).comp
    ((hf.continuousOn ζ hζ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨k,hz'⟩))

end Ribbon

section
omit [Sound]
variable {w : ThermalScale ι} {X : ThermalReg w}

/-- Doors at menu points given by holomorphic matrices on the disk.
Require neither invertibility nor cost bounds elsewhere. -/
def HolGate (g : Menu w.U → (X ⇝ X)) : Prop :=
  ∃ f : ∀ i, ℂ → Matrix (X i) (X i) ℂ,
    (∀ i j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1)) ∧
    ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)

theorem HolGate.const (g : X ⇝ X) : HolGate (fun _ => g) :=
  ⟨fun i _ => g.mat i, fun _ _ _ => diffContOnCl_const,
    fun _ => Eventually.of_forall fun _ => rfl⟩

theorem HolGate.par_id {g : Menu w.U → (X ⇝ X)} (hg : HolGate g) (Y : ThermalReg w) :
    HolGate (fun m => g m ⨷ (idG : Y ⇝ Y)) := by
  obtain ⟨f,hf,e⟩ := hg
  exact ⟨fun i z => f i z ⊗ₖ 1, fun _ _ _ => (hf _ _ _).smul diffContOnCl_const,
    fun m => (e m).mono fun i hi => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, hi]⟩

theorem HolGate.of_eventually {g : Menu w.U → (X ⇝ X)} {f : ∀ i, ℂ → Matrix (X i) (X i) ℂ}
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) 𝔻 ∧ AnalyticOnNhd ℂ (f i) (ball 0 1))
    (h : ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)) :
    HolGate g := by
  classical
  have k : ∀ᶠ i in w.U, DiffContOnCl ℂ (f i) (ball 0 1) :=
    hf.mono fun _ hi => .mk_ball hi.2.differentiableOn hi.1
  refine ⟨fun i => if DiffContOnCl ℂ (f i) (ball 0 1) then f i else fun _ => 0,
    fun i j l => ?_, fun m => ?_⟩
  · dsimp only; split
    · rename_i hi
      exact (Matrix.entryLinearMap ℂ ℂ j l).toContinuousLinearMap.differentiable
        |>.comp_diffContOnCl hi
    · exact diffContOnCl_const
  · filter_upwards [k,h m] with i hi e
    rw [ite_eq_left hi, e]

end

/-- Volume transfer for menu data given by a holomorphic output.
We require full rank throughout, but identity as a cell only on the menu. -/
theorem subm_vol (s : Menu W.U → Cell W A)
    (x : Cell W B) {M : ∀ i, ℂ → Matrix (A i) (B i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    (hs : ∀ i z, ‖z‖ ≤ 1 → Surj (M i z))
    (p : ∀ m, Pushes x (s m) (fun i => M i (m.arg i))) :
    Subm (fun m => vol (s m)) := by
  obtain ⟨f,hf,h⟩ := exists_subharmonicLimit_trim (fun _ => one_pos)
    (x.val.rescale (p mid).peer.fits) A hd hs
  refine Subm.of_subharmonicLimit hf (fun m => OAI.Analysis.trim_tendsto_iff.mp ?_)
  rw [h _ m.norm_le, (p m).push, ← Cell.liftH_vol, liftH_ht]

/-- Volume comparison when acting by a holomorphic gate and adjoining to
another ribbon. The joined output matrix always has full rank, even if the
gate matrix is singular off the menu. -/
theorem Ribbon.subm_join [HasCellAction]
    {s t : (ι → ℂ) → Cell W A} (hs : Ribbon s) (ht : Ribbon t)
    {g : Menu W.U → (A ⇝ A)} (hg : HolGate (X := A) g) :
    Subm (fun m => vol (run (g m) (s m.arg) ⊔ t m.arg)) := by
  obtain ⟨X,x,M,hM,p⟩ := hs
  obtain ⟨Y,y,N,hN,q⟩ := ht
  obtain ⟨f,hf,e⟩ := hg
  have hpeer := (p 0 (by simp)).peer.trans (q 0 (by simp)).peer.symm
  let L i z := Matrix.fromCols (f i z * M i z) (N i z)
  have sur i z (hz : ‖z‖ ≤ 1) : Surj (L i z) := by
    obtain ⟨R,hR⟩ := ((q (fun _ => z) (fun _ => hz)).surj i).right
    refine Surj.of_right (N := Matrix.fromRows 0 R) ?_
    rw [Matrix.fromCols_mul_fromRows, hR, Matrix.mul_zero, zero_add]
  refine subm_vol _ (x.plus y hpeer) ?_ sur (fun m => ?_)
  · rintro i j (k|k)
    · exact diff_mul (hf i)
        (fun _ _ => (hM i _ _).differentiableOn.diffContOnCl_ball Set.Subset.rfl) j k
    · exact (hN i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl
  · exact (((p _ m.norm_le).trans (Cell.pushes_run (g m) _)).cols (q _ m.norm_le)).congr'
      (fun i => sur _ _ (m.norm_le i))
      ((e m).mono fun i hi => by simp only [hi, L])

/-! ## Permuting pads -/

section
omit [Sound]
variable {w : ThermalScale ι}

theorem boundedSurj_perm (X Y : ThermalReg w) (e : ∀ i, X i ≃ Y i) :
    BoundedSurj w X Y (MatrixIso.perm (X := X) (Y := Y) e).mat 0 := by
  let g : X ⇝ Y := MatrixIso.perm e
  refine ⟨g.peer, Fare.of_bound ?_, g.back, g.forward, Fare.of_bound ?_⟩ <;>
    exact Eventually.of_forall fun i => by rw [zero_div, Real.exp_zero]; exact Equiv.norm_pmat_le _

theorem boundedSurj_swap (X Y : ThermalReg w) :
    BoundedSurj w (X ◇ Y).toReg (Y ◇ X).toReg (swapG : X ◇ Y ⇝ _).mat 0 :=
  boundedSurj_perm ..

theorem boundedSurj_assoc (X Y Z : ThermalReg w) :
    BoundedSurj w ((X ◇ Y) ◇ Z).toReg (X ◇ (Y ◇ Z)).toReg
      (assocG : (X ◇ Y) ◇ Z ⇝ _).mat 0 :=
  boundedSurj_perm ..

end

namespace Pad

def gate [HasCellAction] (S : Pad W A) (g : A ⇝ B) {r : ℝ}
    (h : BoundedSurj W.thermalScale A B g.mat r) :
    Pad W B where
  val z := run g (S z)
  src := S.src
  x := S.x
  mat i z := g.mat i * S.mat i z
  hol i j k z hz := analyticAt_matrix_mul (fun _ => g.mat i) (S.mat i)
    (fun _ _ => analyticAt_const) (fun _ _ => S.hol i _ _ z hz) j k
  cost := S.cost + r
  boundedSurj _ hz := (S.boundedSurj _ hz).trans h
  pushes _ hz := (S.pushes _ hz).trans (Cell.pushes_run ..)

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk
