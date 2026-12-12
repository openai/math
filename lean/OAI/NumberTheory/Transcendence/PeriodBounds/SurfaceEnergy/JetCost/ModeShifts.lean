module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.MeromorphicTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplificationBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Jets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.SpanLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Width


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix
open scoped Kronecker

variable {ι J : Type}

section
variable {w : ThermalScale ι}

def wake (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma mat_wakeG (A B C : ThermalReg w) (i : ι) :
    (wakeG : (A ◇ B) ◇ C ⇝ _).mat i =
      (wake (A i) (B i) (C i)).pmat ℂ := by
  -- as Chairs.mat_over
  have t : (invG (assocG : (A ◇ C) ◇ B ⇝ _)).mat i =
      (Equiv.prodAssoc (A i) (C i) (B i)).symm.pmat ℂ := rfl
  rw [wakeG, MatrixIso.mat_seq, MatrixIso.mat_seq, t, MatrixIso.mat_assocG,
    MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_swapG, Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp [Matrix.one_apply, Equiv.pmat_apply, wake, ← ite_and, and_assoc]
  exact if_congr (and_assoc.symm.trans and_comm) rfl rfl

variable {X D E : ThermalReg w}

/-- Amplification on the register. -/
def berth (A : ThermalReg w) (M : PMat (X ◇ E) (X ◇ D)) :
    PMat ((X ◇ A) ◇ E) ((X ◇ A) ◇ D) :=
  fun i => (M i ⊗ₖ 1).submatrix
    (wake (X i) (A i) (E i)) (wake (X i) (A i) (D i))

lemma berth_apply (A : ThermalReg w) (M : PMat (X ◇ E) (X ◇ D)) (i) (x y a b j k) :
    berth A M i ((y,b),k) ((x,a),j) =
      if b = a then M i (y,k) (x,j) else 0 := by
  simp [berth, wake, Matrix.one_apply]

lemma fare_berth (A : ThermalReg w) {M : PMat (X ◇ E) (X ◇ D)} {r}
    (h : Fare w M r) :
    Fare w (berth A M) r :=
  add_zero r ▸ (h.kron Fare.one).submatrix
    (fun _ => (wake ..).injective) (fun _ => (wake ..).injective)

lemma Easy.berth {M : PMat (X ◇ E) (X ◇ D)} (h : Easy (X ◇ D) (X ◇ E) M)
    (A : ThermalReg w) :
    Easy ((X ◇ A) ◇ D) ((X ◇ A) ◇ E) (JetCost.berth A M) :=
  ⟨(ComparableDims.of_equiv (fun _ => wake ..)).trans
      ((h.amp A).peer.trans (ComparableDims.of_equiv fun _ => wake ..)),
    h.exists_fare.imp fun _ => fare_berth A⟩

lemma Rotates.amp {g : X ⇝ X} (h : Rotates g) (A : ThermalReg w) :
    Rotates (g ⨷ (idG : A ⇝ A)) := by
  intro i
  rw [MatrixIso.mat_par, MatrixIso.mat_idG, conjTranspose_kronecker,
    ← mul_kronecker_mul, h, conjTranspose_one, mul_one, one_kronecker_one]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

lemma Passage.berth {P : J ⊕ J → Port S} {U V : J → X ⇝ X}
    {l m : ι → ℕ+} {T : TransferMatrix X l m} (h : Passage P U V T)
    (A : ThermalReg w) :
    Passage P (fun j => U j ⨷ idG) (fun j => V j ⨷ idG) (JetCost.berth A T) where
  legal := h.legal
  left := h.left
  right := h.right
  input j := (h.input j).amp A
  output j := (h.output j).amp A
  norm := h.norm.imp fun _ => fare_berth A
  realizes := by
    obtain ⟨D,δ,η,hd,hd',he',hs⟩ := h.realizes
    refine ⟨D,δ,η,hd,hd',he',hs.mono fun i hi => ?_⟩
    rintro ⟨r,b⟩ ⟨x,a⟩ k
    by_cases e : b = a
    · subst b
      obtain ⟨f,hf,hg,hh⟩ := hi r x k
      refine ⟨f,hf,?_,?_⟩
      · simpa using hg
      · simpa [Fintype.sum_prod_type, JetCost.berth, wake, Matrix.one_apply] using hh
    · refine ⟨fun _ => 0,fun _ _ _ _ _ _ => ?_,fun _ => ⟨fun _ => 0, analyticAt_const, ?_⟩,?_⟩
      · simp [Function.comp_def, meromorphicOrderAt_const]
      · simp [e]
      · simp [analyticAt_const, Matrix.one_apply, Fintype.sum_prod_type,
          JetCost.berth, wake, e]

lemma wakeG_mul_berth (M : PMat (X ◇ E) (X ◇ D)) (A : ThermalReg w) (i) :
    (wakeG : (X ◇ A) ◇ E ⇝ _).mat i * berth A M i =
    (M i ⊗ₖ 1) * (wakeG : (X ◇ A) ◇ D ⇝ _).mat i := by
  rw [mat_wakeG, mat_wakeG, Equiv.pmat_mul, Equiv.mul_pmat]
  rfl

end

section
variable {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange]
  {X : ThermalReg W.thermalScale} {l m : ι → ℕ+} {T : TransferMatrix X l m}

lemma Easy.sLeak_modes (h : Easy _ _ T) {A : ThermalReg W.thermalScale}
    {x y : LocusState W (X ◇ A)} (hx : Ample x) (hy : Ample y) :
    sLeak (showModes x l) (showModes y m) (fun i => T i ⊗ₖ 1) =
    sLeak (x ⊠ sOrigin W _) (y ⊠ sOrigin W _) (JetCost.berth A T) :=
  (h.berth A).sLeak_run (h.amp A) wakeG wakeG (wakeG_mul_berth T A)
    (hx.pad _) (hy.pad _)

omit [HasInterchange] in
lemma showModes_pad (x : LocusState W X) (l : ι → ℕ+) (A : ThermalReg W.thermalScale) :
    showModes (x ⊠ sOrigin W A) l = (x ⊠ sOrigin W _) ⊠ sOrigin W A := by
  rw [showModes, run_seq, run_seq, run_assoc, run_par, run_id, run_swap, run_inv_assoc]

lemma Easy.sLeak_berth (h : Easy _ _ T)
    {x y : LocusState W X} (hx : Ample x) (hy : Ample y) (A : ThermalReg W.thermalScale) :
    sLeak ((x ⊠ sOrigin W A) ⊠ sOrigin W _) ((y ⊠ sOrigin W A) ⊠ sOrigin W _)
      (JetCost.berth A T) =
    sLeak (x ⊠ sOrigin W _) (y ⊠ sOrigin W _) T := by
  rw [← h.sLeak_modes (hx.pad _) (hy.pad _), showModes_pad, showModes_pad,
    h.sLeak_pad (hx.pad _) (hy.pad _)]

end

/-! ## Length API -/

variable {w : ThermalScale ι} {l m : ι → ℕ+} {a b : ℝ}

lemma exists_width (w : ThermalScale ι) (ha : 0 < a) :
    ∃ l, Sized w l ∧ widthOf w l = a :=
  let h := JetWidths.span_slice w ha
  ⟨_, h.sized, h.width⟩

lemma Sized.to_top (h : Sized w l) : Tendsto (fun i => (l i).val) w.U atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  exact (h.tendsto.pos_mul_atTop h.pos (inv_temp_lim _)).congr fun i => by
    rw [mul_comm (w.temp i), mul_inv_cancel_right₀ (w.temp_pos i).ne']

lemma Sized.lt_mul (h : Sized w l) (k : Sized w m) {a b : ℕ}
    (lt : a * widthOf w l < b * widthOf w m) :
    ∀ᶠ i in w.U, a * (l i).val < b * (m i).val := by
  filter_upwards [(h.tendsto.const_mul ↑a).eventually_lt
    (k.tendsto.const_mul ↑b) lt] with i hi
  rw [mul_left_comm _ (w.temp i), mul_left_comm (b : ℝ),
    mul_lt_mul_iff_right₀ (w.temp_pos i)] at hi
  exact_mod_cast hi

variable {X Y : ThermalReg w} {d : Bulk ι}

namespace SpanAt

lemma fare (h : SpanAt (modeBulk w) X a) (k : SpanAt (modeBulk w) Y b)
    {M : PMat Y X} {c : ι → ℝ} {r : ℝ}
    (hc : Tendsto (fun i => w.temp i * c i) w.U (𝓝 r))
    (hM : ∀ᶠ i in w.U, ∀ y x, ‖M i y x‖ ≤ Real.exp (c i)) :
    Fare w M r :=
  h.cheap k (JetWidths.toll_exp hc) hM

lemma fare_const (h : SpanAt (modeBulk w) X a) (k : SpanAt (modeBulk w) Y b)
    {M : PMat Y X} {c : ℝ}
    (hM : ∀ᶠ i in w.U, ∀ y x, ‖M i y x‖ ≤ c) :
    Fare w M 0 :=
  h.cheap k (Toll.const c) hM

end SpanAt

lemma SpanAt.at_env {W : Env ι} {X : ThermalReg W.thermalScale}
    (h : SpanAt d X a) :
    W.ratio X.bulk d = a :=
  h.ratio

lemma Passage.easy {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {P : J ⊕ J → Port S} {U V : J → X ⇝ X}
    {T : TransferMatrix X l m} (h : Passage P U V T) :
    Easy _ _ T :=
  ⟨(h.left.span.boost X).peer (h.right.span.boost X), h.norm⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
