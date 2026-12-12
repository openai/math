module

public import OAI.Yamabe.TorusCap.WallGuard
public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.TorusCap.FlagSide
public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.LowRepresentation
public import OAI.Yamabe.TorusCap.LowModes.Action
public import OAI.Yamabe.Degree.ComplexDegree
public import OAI.Yamabe.TorusCap.LowModePolarization
public import OAI.Yamabe.Gauge.ActionOperations
import OAI.Yamabe.TorusCap.CharacterProduct.DegreeComparison
import OAI.Yamabe.TorusCap.Chambers.WallPolarization
import OAI.Yamabe.TorusCap.LowModes.Representations
import OAI.Yamabe.Degree.AbsoluteDegree
import OAI.Yamabe.TorusCap.FlagEuler
import OAI.Yamabe.Monopole.TorusMatter

/-!
The weight coordinates of the spinor give equivariant complex line factors realizing the
rank-one wall relations.
-/

namespace OAI

noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Degree Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G H X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ} {A : Set X}
open Yamabe.Monopole Chambers

variable {jg : ComplexStructure (Lie G)} {jh : ComplexStructure (Lie H)} {jx : ComplexStructure X} {jy : ComplexStructure Y}
variable {u : Wall} {πb : G →G CentralizerGroup u.t.roots} {inc : H →G G} {τ : H →G CentralizerGroup ∅}

namespace CharacterProduct

structure WallObservables (F : DegreeProblem a Y) (u : Wall) (inc : H →G G) where
  πb : G →G CentralizerGroup u.t.roots
  τ : H →G CentralizerGroup ∅
  side : FlagSide πb inc τ
  jh : ComplexStructure (Lie H)
  compatible : ∀ ξ, inc.dLie (jh ξ) = F.jg (inc.dLie ξ)
  boundary : ∀ ξ, πb.dLie (F.jg ξ) = centralizerStructure u.t.roots (πb.dLie ξ)
  z : X → ComplexAdjoint
  w : X → Spinor
  zs : ContDiff ℝ ∞ z
  ws : ContDiff ℝ ∞ w
  zm : ∀ x, z x ∈ LowModes.transverseSpace u.t
  wm : ∀ x, w x ∈ LowModes.spinorSpace u.t
  ze : ∀ g x, z (a.act g x) = ComplexAdjoint.gauge (πb g).val (z x)
  we : ∀ g x, w (a.act g x) = Spinor.gauge (πb g).val (w x)
  safe : ∀ x, F.equation x = 0 → 0 ≤ lowModeCubic (z x) (w x) → x ∈ F.constraintSet

namespace WallObservables

variable {F : DegreeProblem a Y} (m : WallObservables F u inc)

omit [CompleteSpace X] in
theorem gauge_val (h : H) : (m.πb (inc h)).val = (m.τ h).val := by
  rw [← m.side.comm]
  rfl

/-! ## Line observables -/

theorem root_covariant (r : Axis) (g : CentralizerGroup ∅) (z : ComplexAdjoint) :
    ComplexAdjoint.root r (ComplexAdjoint.gauge g.val z) = ↑(r.tchar g) * ComplexAdjoint.root r z := by
  obtain ⟨d, rfl⟩ := CentralizerGroup.diag_surjective g
  rw [Axis.tchar_diag]
  exact ComplexAdjoint.root_gauge_gauge ..

theorem weight_covariant (r : Weight) (g : CentralizerGroup ∅) (w : Spinor) :
    Spinor.gauge g.val w r = ↑(r.tchar g) * w r := by
  obtain ⟨d, rfl⟩ := CentralizerGroup.diag_surjective g
  rw [Weight.tchar_diag]
  exact Spinor.gauge_gauge ..

def root : Line (a.pull inc) where
  j := u.wallStructure (u.lower.coeff u.axis.castSucc)
  unit := u.wallStructure_cases _
  χ := u.lower.tchar.comp m.τ
  r x := ComplexAdjoint.root u.lower (m.z x)
  sm := ((ComplexAdjoint.root u.lower).restrictScalars ℝ).contDiff.comp m.zs
  act h x := by
    change ComplexAdjoint.root _ (m.z (a.act (inc h) x)) = _
    rw [m.ze, m.gauge_val]
    exact root_covariant ..

def weight (r : Weight) : Line (a.pull inc) where
  j := u.wallStructure (r.coeff u.axis.castSucc)
  unit := u.wallStructure_cases _
  χ := r.tchar.comp m.τ
  r x := m.w x r
  sm := by
    have he : (fun x => m.w x r) = ((Spinor.proj r).restrictScalars ℝ) ∘ m.w :=
      funext fun x => (Spinor.proj_apply ..).symm
    rw [he]
    exact (ContinuousLinearMap.contDiff _).comp m.ws
  act h x := by
    change m.w (a.act (inc h) x) _ = _
    rw [m.we, m.gauge_val]
    exact weight_covariant ..

def d (k : Fin (u.n + 1)) (i : Fin u.n) : Line (a.pull inc) :=
  m.weight (u.discard k i)

omit [CompleteSpace X] in
theorem adjacency (j i : Fin u.n) (h : i ≠ j) :
    m.d j.castSucc i = m.d j.succ i := by
  apply congrArg m.weight
  unfold Wall.discard
  have h₁ : j.castSucc.val = j.val := rfl
  have h₂ : j.succ.val = j.val + 1 := rfl
  split_ifs <;> first | rfl | omega

omit [CompleteSpace X] in
theorem d_left (i : Fin u.n) :
    m.d i.castSucc i = m.weight (u.weight i) := by
  rw [d, Wall.discard, ite_eq_right (show ¬ i.val < i.castSucc.val from Nat.lt_irrefl i.val)]

omit [CompleteSpace X] in
theorem d_right (j : Fin u.n) :
    m.d j.succ j = m.weight (u.weight j).flip := by
  rw [d, Wall.discard, ite_eq_left (show j.val < j.succ.val from Nat.lt_succ_self j.val)]

omit [CompleteSpace X] in
theorem band_slot (k : Fin (u.n + 1)) (x : X) :
    band (m.d k) x = u.slot k (m.w x) :=
  funext fun _ => (u.slot_apply ..).symm

/-! ## Euler certificate for endpoint lines -/

theorem root_coeff (u : Wall) :
    (u.lower.coeff u.axis.castSucc).natAbs = 2 := by
  unfold Wall.lower LowModes.lowerAxis
  split <;> simp [Axis.coeff]

omit [CompleteSpace X] in
theorem euler_of_char (L : Line (a.pull inc)) (k : Fin 4 → ℤ)
    {N : ℕ} (hN : N = 1 ∨ N = 2) (hk : (k u.axis.castSucc).natAbs = N)
    (hj : L.j = u.wallStructure (k u.axis.castSucc))
    (hc : ∀ h d, m.τ h = CentralizerGroup.diag ∅ d → L.χ h = DiagonalTorus.pairing k d) :
    EulerConditions inc F.jg L N := by
  obtain ⟨e, he⟩ := m.side.eulerLine u.roots_eq k N hN hk hc
  refine ⟨e, fun ξ => ?_⟩
  have hn : k u.axis.castSucc ≠ 0 := by omega
  rw [hj, u.wallStructure_apply hn]
  apply he
  rw [CentralizerGroup.dLie_sub, m.boundary]
  exact coe_centralizerStructure ..

omit [CompleteSpace X] in
theorem root_euler : EulerConditions inc F.jg m.root 2 := by
  refine m.euler_of_char _ u.lower.coeff (.inr rfl) (root_coeff u) rfl ?_
  intro h d hd
  change u.lower.tchar (m.τ h) = _
  rw [hd, Axis.tchar_diag]
  rfl

omit [CompleteSpace X] in
theorem weight_euler (r : Weight)
    (hc : (r.coeff u.axis.castSucc).natAbs = u.n - 1) :
    EulerConditions inc F.jg (m.weight r) (u.n - 1) := by
  have hn := u.n_valid
  refine m.euler_of_char _ r.coeff (by omega) hc rfl ?_
  intro h d hd
  change r.tchar (m.τ h) = _
  rw [hd, Weight.tchar_diag]
  rfl

/-! ## Extreme-slot matter equation -/

omit [CompleteSpace X] in
theorem descends (k : Fin (u.n + 1)) (hk : k = 0 ∨ k = .last u.n) :
    Descends inc (m.d k) := by
  obtain ⟨R, he, hc⟩ := u.exists_slotRep k hk
  refine ⟨R.pull m.πb, ?_, ?_⟩
  · intro g x
    rw [m.band_slot, m.band_slot, m.we]
    exact (he _ _).symm
  · intro h y
    change R.lin (m.πb (inc h)) _ = _
    rw [← m.side.comm]
    funext i
    rw [bandRep_lin]
    exact hc ..

/-! ## Diagram via cubic calculations -/

omit [CompleteSpace X] in
theorem diagram : Diagram F inc m.jh m.root m.d where
  compatible := m.compatible
  pos := by have := u.n_valid; omega
  adjacency := m.adjacency
  initial_eulerConditions := m.root_euler
  first j hj := by
    rw [m.d_right]
    exact m.weight_euler _ (u.natAbs_flip _ (.inl hj))
  last i hi := by
    rw [m.d_left]
    exact m.weight_euler _ (u.natAbs_weight _ (.inr hi))
  outer k hk := by
    refine ⟨m.descends k hk, ?_⟩
    intro x hx hd
    rw [m.band_slot] at hd
    exact m.safe x hx (u.cubic_end k hk _ _ (m.zm x) (m.wm x) hd).ge
  inner k i j hi hj := by
    rw [m.d_left, m.d_right]
    refine ⟨u.wallStructure_near i j (hi.trans hj.symm), ?_⟩
    constructor
    · exact fun h => u.char_mid i j (hi.trans hj.symm) (m.τ h)
    obtain ⟨κ, hκ, hp⟩ := u.cubic_mid k i j hi hj
    refine ⟨κ, hκ, ?_⟩
    intro x hx hd h
    rw [m.band_slot] at hd
    obtain ⟨r, hr, hc⟩ := hp _ _ (m.zm x) (m.wm x) hd
    apply m.safe x hx
    rw [hc]
    exact mul_nonneg hr h

/-! ## Reorder tests as flag equations -/

abbrev Low (u : Wall) (k : Fin (u.n + 1)) :=
  LowModes.LowSpinor (u.sector k) u.t × LowModes.LowTransverse u.t

/-- Move from flag coordinates to string coordinates in equation target. -/
def rekey (u : Wall) (k : Fin (u.n + 1)) :
    (Y × Low u k) ≃L[ℝ] Target Y u.n :=
  let ew := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℂ) (u.discardEquiv k)).symm
  letI : Unique ↥u.t.roots := ⟨⟨u.root⟩, u.eq_root⟩
  let ez := ContinuousLinearEquiv.funUnique (↥u.t.roots) ℝ ℂ
  ((ContinuousLinearEquiv.refl ℝ Y).prodCongr (ew.prodCongr ez)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm

omit [CompleteSpace Y] in
theorem rekey_apply (u : Wall) (k : Fin (u.n + 1)) (y : Y × Low u k) :
    rekey u k y = ((y.1, fun i => y.2.1 (u.discardEquiv k i)), y.2.2 u.root) :=
  rfl

variable (k : Fin (u.n + 1))

def lowRep : SmoothRepresentation H (Low u k) :=
  ((LowModes.lowSpinorRepresentation (u.sector k) u.t).prod (LowModes.lowTransverseRepresentation u.t)).pull m.τ

def low (x : X) : Low u k :=
  (LowModes.wLow (u.sector k) u.t (m.w x), LowModes.zLow u.t (m.z x))

omit [CompleteSpace X] in
theorem low_sm : ContDiff ℝ ∞ (m.low k) :=
  ((LowModes.wLow _ _).contDiff.comp m.ws).prodMk ((LowModes.zLow _).contDiff.comp m.zs)

omit [CompleteSpace X] in
theorem low_equiv : Equivariant (a.pull inc) (m.lowRep k) (m.low k) := by
  intro h x
  change m.low k (a.act (inc h) x) = _
  rw [low, m.we, m.ze, m.gauge_val, LowModes.wLow_gauge, LowModes.zLow_gauge]
  rfl

/-- Flag format with the actual complex structures. -/
def flag : DegreeProblem (a.pull inc) (Y × Low u k) :=
  m.diagram.liftedDiagram.row ((discardedSpinorStructure (u.sector k) u.t).prod (discardedRootStructure u.t))
    _ _ (m.low_equiv k) (m.low_sm k)

theorem rekey_intertwines (h : H) (y : Y × Low u k) :
    rekey u k ((m.flag k).representation.lin h y) =
      (m.diagram.problem k).representation.lin h (rekey u k y) := by
  rw [Diagram.problem, DegreeProblem.close_lin, rekey_apply, rekey_apply]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    dsimp only
    rw [bandRep_lin]
    exact diagonalRepresentation_lin (LowModes.spinorCharacter (u.sector k) u.t) (m.τ h) y.2.1 (u.discardEquiv k i)
  · dsimp only
    rw [Line.lin]
    exact diagonalRepresentation_lin (LowModes.transverseCharacter u.t) (m.τ h) y.2.2 u.root

theorem rekey_equation (x : X) :
    rekey u k ((m.flag k).equation x) = (m.diagram.problem k).equation x := by
  rw [rekey_apply]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    exact LowModes.wLow_apply _ _ (m.w x) (u.discardEquiv k i)
  · exact LowModes.zLow_apply _ (m.z x) u.root

theorem rekey_special (hs : u.IsThirdAxisDoublet) (y : Y × Low u k) :
    rekey u k ((m.flag k).jy y) =
      (m.diagram.problem k).jy (rekey u k y) := by
  rw [Diagram.problem, DegreeProblem.close_jy, rekey_apply, rekey_apply]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    exact (discardedSpinorStructure_apply (u.sector k) u.t y.2.1 (u.discardEquiv k i)).trans
      (u.wallStructure_special hs k i _).symm
  · exact (discardedRootStructure_apply u.t y.2.2 u.root).trans (u.wallStructure_lower _).symm

theorem flag_test : (m.flag k).ContainsZeros := by
  intro x hx
  apply m.diagram.valid k x
  rw [← m.rekey_equation, hx, map_zero]

theorem deg_natAbs :
    (m.flag k).absoluteDegree?.natAbs = (m.diagram.D k).natAbs := by
  rw [Diagram.D, DegreeProblem.natAbs _ (m.flag_test k), DegreeProblem.natAbs _ (m.diagram.valid k),
      absDegree?_zeros_post (m.flag k).exists_index.choose_spec
        ((m.flag k).isolatedLocus (m.flag_test k)) (rekey u k)
        (m.rekey_intertwines k) (m.rekey_equation k)]
  rfl

theorem deg_special (hs : u.IsThirdAxisDoublet) :
    (m.flag k).absoluteDegree? = m.diagram.D k :=
  (m.flag k).post (m.flag_test k) (rekey u k)
    (m.rekey_intertwines k) (m.rekey_equation k) (m.rekey_special k hs)

theorem law : WallLaw u (fun k => (m.flag k).absoluteDegree?) := by
  have zero (k) : (m.flag k).absoluteDegree? = 0 ↔ m.diagram.D k = 0 := by
    rw [← Int.natAbs_eq_zero, m.deg_natAbs, Int.natAbs_eq_zero]
  constructor
  · intro i hz
    exact (zero i).mpr (m.diagram.identities.zero_at u.n_valid i
      (fun j hj => (zero j).mp (hz j hj)))
  · intro hs
    simp only [m.deg_special _ hs]
    exact m.diagram.identities.doublet hs.2

end WallObservables

public theorem matter
    (side : FlagSide πb inc τ)
    (glob : FredholmEquation a b f i)
    (z : X → ComplexAdjoint) (w : X → Spinor)
    (zs : ContDiff ℝ ∞ z) (ws : ContDiff ℝ ∞ w)
    (zm : ∀ x, z x ∈ LowModes.transverseSpace u.t)
    (wm : ∀ x, w x ∈ LowModes.spinorSpace u.t)
    (ze : ∀ g x, z (a.act g x) = ComplexAdjoint.gauge (πb g).val (z x))
    (we : ∀ g x, w (a.act g x) = Spinor.gauge (πb g).val (w x))
    (hd : WallGuard a {x | f x = 0 ∧ 0 ≤ lowModeCubic (z x) (w x)} A)
    (hs : EssentiallyComplexSymbol a f jg jx jy)
    (hi : ∀ ξ, inc.dLie (jh ξ) = jg (inc.dLie ξ))
    (hb : ∀ ξ, πb.dLie (jg ξ) = centralizerStructure u.t.roots (πb.dLie ξ)) :
    WallLaw u (fun k =>
      let c := u.sector k
      let h := fun x => (f x, LowModes.wLow c u.t (w x), LowModes.zLow u.t (z x))
      let r := (LowModes.lowSpinorRepresentation c u.t).prod (LowModes.lowTransverseRepresentation u.t)
      complexDegree (a.pull inc) ((b.pull inc).prod (r.pull τ)) h (zeros h A)
        jh jx (jy.prod ((discardedSpinorStructure c u.t).prod (discardedRootStructure u.t)))) := by
  let F : DegreeProblem a Y :=
    { representation := b
      equation := f
      constraintSet := {x | f x = 0 ∧ 0 ≤ lowModeCubic (z x) (w x)}
      region := A
      exists_index := ⟨i, glob⟩
      guard := hd
      jg := jg
      jx := jx
      jy := jy
      symbol := hs }
  let m : WallObservables F u inc :=
    ⟨πb, τ, side, jh, hi, hb, z, w, zs, ws, zm, wm, ze, we, fun _ h p => ⟨h, p⟩⟩
  exact m.law

end CharacterProduct
end Yamabe.TorusCap

end

end OAI
