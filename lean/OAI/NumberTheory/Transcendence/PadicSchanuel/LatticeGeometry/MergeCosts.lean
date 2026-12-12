module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PresentationBudget

/-!
# Comparing the costs of merged presentations

We compare normalized totals across places after merging two bounded-cost
presentations with a permitted recipe. The bound uses the costs of the two
presentations and the recipe, with an eventual error estimate.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]

/-- Arch value X, local value Y: agreement for same; arch dominates for arc. -/
def Favor (a : Bool) (X Y e : ℝ) : Prop :=
  Y ≤ X + e ∧ (a = false → X ≤ Y + e)

section
variable {a : Bool} {x y x' y' e : ℝ}

lemma Favor.sub (h : Favor a x y (e/2)) (k : Favor false x' y' (e/2)) :
    Favor a (x - x') (y - y') e := by
  constructor
  · linarith only [h.1,k.2 rfl]
  · intro ha
    linarith only [h.2 ha,k.1]

private lemma favor_of_same (h : |y - x| ≤ e) : Favor false x y e := by
  obtain ⟨_,_⟩ := abs_le.mp h
  exact ⟨by linarith, fun _ => by linarith⟩

private lemma Favor.scale {D C : ℝ} (hd : 0 < D) (hc : 0 < C)
    (h : Favor a x y (e / C * (C * D))) :
    Favor a (x / D) (y / D) e := by
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h
  constructor
  · rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    exact h.1
  · intro ha
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    exact h.2 ha

end

private lemma fee_thirds (j : CalibrationProblem p) (a : Bool) {ε : ℝ} (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.fee a (ε/3) n b + j.fee a (ε/3) n b) ≤ j.fee a ε n b := by
  cases a
  · exact j.common_thirds h n C
  · exact j.arc_thirds h n C

private lemma cost {c b u v : ℝ} (hc : c ≤ u) (hb : b ≤ u) (h : 2 + (u+u) ≤ v) :
    1 + (1 + (b + 0)) + c ≤ v := by
  linarith

variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

/-- Funded operands, legal recipe: valid merged slip with local cash. -/
private lemma finance {t r : Bundle X}
    (ht : Funded j f X X t) (hr : Funded j f X X r) {A : Recipe p a X} (h : d.Legal A) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
        let v := ((t (f.n i) b).merge (r (f.n i) b) (d.batch A i b)).rows
        v.Valid (j.plan.μ (f.n i)) (C * X.dim (f.n i) b) (ε * j.massFloor (f.n i))
            (j.fee a ε (f.n i) b) ∧
          HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) v.mat := by
  obtain ⟨C,hC,_,hc⟩ := ht.sum hr
  refine ⟨C,hC,fun ε hε => ?_⟩
  have hp : 0 < ε/3 := by positivity
  filter_upwards [hc _ hp,(ht.sum hr).localCash d hp,h.paid _ hp,h.pays _ hp] with i hi li ai pi
  filter_upwards [hi,li,ai,pi,fee_thirds j a hε (f.n i) 2,j.loc_thirds hε (f.n i) 2] with
    b hb lb ab pb fc lc
  constructor
  · exact (hb.push (ArithmeticPresentation.onto_cols _) ((HasHeightBound.all.mpr ab).cols HasHeightBound.one)).valid.mono le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [hε]) (j.massFloor_pos _).le)
      (cost (j.common_le_fee _ hp.le ..) le_rfl fc)
  · exact (ArithmeticPresentation.push_heightBound lb (ArithmeticPresentation.onto_cols _)
      ((HasHeightBound.here.mpr ⟨(j.loc_pos hp ..).le,pb⟩).cols HasHeightBound.one)).mono
      (cost le_rfl le_rfl lc)

private lemma compareRow (Y : ℕ → ℕ → Input p a → Type) [finiteY : ∀ n b τ, Fintype (Y n b τ)]
    (r : ∀ n b τ, Row Key (Y n b τ)) {D} (hd : j.plan.Fits D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let v := r (f.n i) b (d.input a i b)
      v.Valid (j.plan.μ (f.n i)) (D (f.n i) b) (ε * j.massFloor (f.n i))
          (j.fee a ε (f.n i) b) ∧
        HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) v.mat)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let v := r (f.n i) b (d.input a i b)
      Favor a ((v.eval (arch j f i b) (s.z i b)).total (bell j f i b))
        (d.lamp.value i b (v.eval (d.lamp.π i b) (d.point a i b))) (ε * D (f.n i) b) := by
  cases a
  · dsimp only [PairedEvaluations.input, CalibrationProblem.fee, PairedEvaluations.point] at h ⊢
    filter_upwards [@d.echo.same (fun n b => Y n b ()) (fun n b => finiteY n b ())
      (fun n b => r n b ()) D hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb => hb.1) ε hε] with i hi
    exact hi.mono fun _ hb => favor_of_same hb
  · classical
    filter_upwards [@d.echo.arc Y finiteY r D hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb =>
        ⟨hb.1,(HasHeightBound.here.mp hb.2).2⟩) ε hε] with i hi
    exact hi.mono fun _ hb => ⟨hb _ (d.radius_point true i _), by simp⟩

section
variable (s)

abbrev evalA (i : f.I) (b : ℕ) (t : Bundle X) : PP (X (f.n i) b) :=
  (t (f.n i) b).eval (arch j f i b) (s.z i b)

-- s implicit for evalP
variable {s} (d)

abbrev evalP (a : Bool) (i : f.I) (b : ℕ) (t : Bundle X) : PP (X (f.n i) b) :=
  (t (f.n i) b).eval (d.lamp.π i b) (d.point a i b)

end

/-- Final merger comparison: generator totals. -/
lemma score {t r : Bundle X} (ht : Funded j f X X t) (hr : Funded j f X X r)
    (hx : j.plan.Sized X) {A : Recipe p a X} (h : d.Legal A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, Favor a
      (((evalA s i b t).merge (evalA s i b r) (d.runArch A i b)).gen.total (bell j f i b) /
        X.dim (f.n i) b)
      (d.lamp.value i b
        ((evalP d a i b t).merge (evalP d a i b r) (d.runLoc A i b)).gen / X.dim (f.n i) b) ε := by
  obtain ⟨C,hC,hvalid⟩ := finance ht hr h
  have hc := zero_lt_one.trans_le hC
  let v := fun n b τ => (t n b).merge (r n b) (A n b τ)
  have hp := compareRow (fun n b τ => (v n b τ).K ⊕ X n b) (fun n b τ => (v n b τ).rows)
    ((Plan.Fits.const C).mul hx.fits) hvalid (div_pos hε hc)
  filter_upwards [hp] with i hi
  filter_upwards [hi] with b hb
  apply Favor.scale (X.dim_pos ..) hc
  unfold evalA evalP PairedEvaluations.runArch PairedEvaluations.runLoc
  rw [← ArithmeticPresentation.eval_merge, ← ArithmeticPresentation.eval_merge]
  exact hb

lemma legalZero (d : PairedEvaluations u s) (X : Rack) : d.Legal (0 : Recipe p false X) where
  paid _ hε := .of_forall fun _ => .of_forall fun _ =>
    Laurent.Paid.zero.mono (j.fee_pos _ hε ..).le
  pays _ hε := .of_forall fun _ => .of_forall fun _ =>
    Laurent.Pays.zero.mono (j.loc_pos hε ..).le

lemma runZero (d : PairedEvaluations u s) (X : Rack) :
    d.runArch (0 : Recipe p false X) = 0 ∧ d.runLoc (0 : Recipe p false X) = 0 :=
  ⟨funext fun _ => funext fun _ => Laurent.run_zero ..,
   funext fun _ => funext fun _ => Laurent.run_zero ..⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
