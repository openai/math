module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.MeshEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.JetEvaluation
public import OAI.Analysis.TaylorTruncation
import OAI.NumberTheory.Transcendence.Shared.JetMat


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Matrix OAI.Analysis

variable {k : ℕ+} {J : Type}

structure ModeBand (k : ℕ+) where
  d : Wing
  i : Fin k
deriving Fintype, DecidableEq

namespace ModeBand

abbrev r (a : ModeBand k) := a.d.offset a.i
abbrev m (a : ModeBand k) (n : ℕ+) := a.d.mark a.i n
abbrev x (a : ModeBand k) (M : ℝ) := a.d.edge M a.i

variable (a b : ModeBand k) (n : ℕ+)

lemma earlier_or_self (h : a.r ≤ b.r) : a.r < b.r ∨ a = b := by
  rcases h.lt_or_eq with h|h
  · exact .inl h
  · obtain ⟨_,_⟩ := Wing.offset_inj h
    right
    cases a; cases b; congr

def delta (i : Fin n) : ℤ := -a.m n + (b.m n + (i : ℕ))

lemma delta_abs (i : Fin n) : |a.delta b n i| ≤ 2 * (k * n : ℕ+).val := by
  rw [delta, ← b.d.mode_take b.i]
  have e := a.d.abs_mark a.i n
  have f : |b.d.mode (b.d.take n (b.i,i))| ≤ (k * n : ℕ+).val := by
    exact_mod_cast mode_le b.d (b.d.take n (b.i,i))
  rw [abs_le] at *
  unfold m
  omega

lemma delta_nonneg (i : Fin n) (h : a.r ≤ b.r) : 0 ≤ a.delta b n i := by
  have : a.m n ≤ b.m n := mul_le_mul_of_nonneg_right h (by positivity)
  unfold delta
  omega

/-! ## Scalar matrices -/

def link (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun i j => taylorCoefficient z i (fun w => w ^ a.delta b n j)

lemma link_zero (h : a.r ≤ b.r) : a.link b n 0 = if b = a then 1 else 0 := by
  ext i j
  rw [link, of_apply, ← Int.toNat_of_nonneg (delta_nonneg a b n j h)]
  simp_rw [zpow_natCast]
  rw [taylorCoefficient_pow]
  split_ifs with he h' h'
  · subst b
    unfold delta at he
    rw [one_apply, ite_eq_left (Fin.ext (by omega))]
  · have : a.m n + n.val ≤ b.m n := Wing.jump n
      ((earlier_or_self a b h).resolve_right (Ne.symm h'))
    unfold delta at he
    omega
  · subst b
    unfold delta at he
    rw [one_apply, ite_eq_right (by omega)]
  · rfl

lemma diff_link (h : a.r ≤ b.r) (i j) : Differentiable ℂ (fun z => a.link b n z i j) := by
  simp_rw [link, of_apply]
  rw [← Int.toNat_of_nonneg (delta_nonneg a b n j h)]
  simp_rw [zpow_natCast]
  exact fun _ => (taylorCoefficient_analytic (analyticAt_id.pow _) _).differentiableAt

open PowerSeries in
def hat (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun i j => coeff i.val ((taylorSeries z fun w => w ^ (-a.m n)) * PowerSeries.X ^ j.val)

def seat (j : J) (i : Fin n) : MeromorphicJets.Raw J (k * n : ℕ+) (k * n : ℕ+) :=
  match b.d with
  | .minus => .inl (b.d.place n (j,b.i) i)
  | .plus => .inr (b.d.place n (j,b.i) i)

lemma dock (j : J) (i) : MeromorphicJets.dock (b.seat n j i) = j := by
  cases b; rename_i d _; cases d <;> rfl

lemma mode (j : J) (i) : MeromorphicJets.mode (b.seat n j i) = b.m n + (i : ℕ) := by
  rw [m, ← b.d.mode_take]
  cases b; rename_i d _; cases d <;> rfl

lemma covers (x : MeromorphicJets.Raw J (k * n : ℕ+) (k * n : ℕ+)) :
    ∃ (b : ModeBand k), ∃ j i, x = b.seat n j i := by
  rcases x with ⟨j,m⟩|⟨j,m⟩
  · obtain ⟨⟨i,l⟩,rfl⟩ := ((Wing.minus).take n).surjective m
    exact ⟨⟨.minus,i⟩, j, l, rfl⟩
  · obtain ⟨⟨i,l⟩,rfl⟩ := ((Wing.plus).take n).surjective m
    exact ⟨⟨.plus,i⟩, j, l, rfl⟩

lemma seat_eq (j j' : J) (i l) : a.seat n j i = b.seat n j' l ↔
    a = b ∧ i = l ∧ j = j' := by
  obtain ⟨d,m⟩ := a; obtain ⟨g,o⟩ := b
  cases d <;> cases g <;>
    simp [seat, Wing.place, -PNat.mul_coe, and_comm, and_left_comm]

lemma serial [DecidableEq J] (j : J) {z : ℂ} (hz : z ≠ 0) :
    ∑ b : ModeBand k, a.link b n z * probe (b.seat n j) =
      a.hat n z * MeromorphicJets.laurJet n (k * n : ℕ+) (k * n : ℕ+) j z := by
  ext i x
  obtain ⟨b,j',l,rfl⟩ := covers n x
  rw [Matrix.sum_apply, Finset.sum_eq_single b, mul_apply, Finset.sum_eq_single l]
  · by_cases e : j' = j
    · subst j'
      rw [probe_apply, ite_eq_left rfl, mul_one]
      have e₁ (m : ℤ) : AnalyticAt ℂ (fun w : ℂ => w ^ m) z := analyticAt_id.zpow hz
      have e₂ : (fun w => w ^ a.delta b n l) =ᶠ[𝓝 z]
          (fun w => w ^ (-a.m n) * w ^ (b.m n + (l : ℕ))) :=
        (eventually_ne_nhds hz).mono fun _ h => zpow_add₀ h _ _
      rw [link, of_apply, taylorCoefficient, taylorSeries_congr e₂,
        taylorSeries_fun_mul (e₁ _) (e₁ _), coeff_mul_jet n, mul_apply]
      simp only [hat, MeromorphicJets.laurJet, of_apply, dock, mode, ite_eq_left]
    · simp [mul_apply, probe_apply, seat_eq, MeromorphicJets.laurJet, dock,
        e, Ne.symm e, -PNat.mul_coe]
  · intro m _ hm; simp [probe_apply, seat_eq, hm, -PNat.mul_coe]
  · simp
  · intro c _ hc; simp [mul_apply, probe_apply, seat_eq, hc, -PNat.mul_coe]
  · simp

end ModeBand

/-- A fine enough mesh for a monomial Taylor bound. -/
structure Fine (k : ℕ+) (M ε : ℝ) : Prop where
  small : pitch k M ≤ ε
  norm_taylorCoefficient_le (n : ℕ+) {i : ℕ} (hi : i < n.val) {m : ℤ}
    (hm : |m| ≤ 2 * (k * n : ℕ+).val) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp t) (hn : m < 0 → Real.exp t ≤ ‖z‖) :
    ‖taylorCoefficient z i (fun w => w ^ m)‖ ≤ Real.exp (t * m + ε / M * (k * n : ℕ+).val)

variable {ι : Type} {w : ThermalScale ι} {p : ι → ℕ+} {M ε t : ℝ} {z : ι → ℂ}

lemma Span.epsilon (hp : Span w p (pitch k M)) (ε : ℝ) :
    Tendsto (fun i => w.temp i * (ε / M * (k * p i : ℕ+).val)) w.U (𝓝 ε) := by
  have h := hp.long.tendsto.const_mul (ε / M)
  rw [div_mul_cancel₀ _ hp.long.pos.ne'] at h
  exact h.congr fun i => mul_left_comm ..

lemma Fine.link (h : Fine k M ε) (hp : Span w p (pitch k M)) (ht : 0 ≤ t)
    (a b : ModeBand k) (hz : ∀ i, ‖z i‖ ≤ Real.exp t)
    (hn : b.r < a.r → ∀ i, Real.exp t ≤ ‖z i‖) :
    Fare w (fun i => a.link b (p i) (z i))
      (t * (-a.x M + (b.x M + pitch k M)) + ε) := by
  refine hp.modes.cheap hp.modes (toll_exp (f := fun i =>
    t * (-(a.m (p i) : ℝ) + ((b.m (p i) : ℝ) + (p i).val)) + ε / M * (long k p i).val) ?_)
    (.of_forall fun i u v => ?_)
  · exact ((((a.d.tendsto_mark a.i hp).neg.add ((b.d.tendsto_mark b.i hp).add
      hp.tendsto)).const_mul _).add (hp.epsilon ε)).congr fun i => by
        unfold ModeBand.m long
        ring
  · rw [ModeBand.link, of_apply]
    refine (h.norm_taylorCoefficient_le (p i) u.isLt (a.delta_abs ..) ht (hz i) ?_).trans ?_
    · exact fun he => hn (lt_of_not_ge fun e => he.not_ge (a.delta_nonneg _ _ _ e)) i
    · rw [Real.exp_le_exp]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ ht) le_rfl
      rw [ModeBand.delta]
      push_cast
      gcongr
      exact v.isLt.le

lemma Fine.hat (h : Fine k M ε) (hp : Span w p (pitch k M)) (ht : 0 ≤ t)
    (a : ModeBand k) (hz : ∀ i, ‖z i‖ = Real.exp t) :
    Fare w (fun i => a.hat (p i) (z i)) (t * (-a.x M) + ε) := by
  refine hp.modes.cheap hp.modes (toll_exp (f := fun i =>
    t * ((-a.m (p i) : ℤ) : ℝ) + ε / M * (k * p i : ℕ+).val) ?_)
    (.of_forall fun i u v => ?_)
  · exact (((a.d.tendsto_mark a.i hp).neg.const_mul _).add (hp.epsilon ε)).congr fun i => by
      rw [Int.cast_neg]
      unfold ModeBand.m
      ring
  · rw [ModeBand.hat, of_apply, PowerSeries.coeff_mul_X_pow']
    split
    · have hm : |-a.m (p i)| ≤ 2 * (k * p i : ℕ+).val := by
        rw [abs_neg]
        exact (a.d.abs_mark ..).trans (by omega)
      exact h.norm_taylorCoefficient_le (p i) (lt_of_le_of_lt (Nat.sub_le ..) u.isLt) hm ht (hz i).le
        (fun _ => (hz i).ge)
    · rw [norm_zero]; positivity

/-! ## The deformation -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Fintype J] [DecidableEq J] [Nonempty J]
  {s : MeromorphicJets.Seed S J} {P : J → Port S}

def ModeBand.ahead (a : ModeBand k) := Finset.univ.filter (fun b : ModeBand k => a.r ≤ b.r)
def ModeBand.behind (a : ModeBand k) := Finset.univ.filter (fun b : ModeBand k => ¬a.r ≤ b.r)

section
variable (s P) (X : ThermalReg w) (p : ι → ℕ+) (j : J) (a : ModeBand k)

abbrev coach : PMat (pad X p) (letter X J (long k p)) :=
  sluiceRow s P X p a.d (j,a.i)

lemma coach_probe :
    coach s P X p j a = overX X fun i =>
      probe (a.seat (p i) j) * s.graph P (long k p i) (long k p i) := by
  have e (i) := congrFun (arch_star (p := p) X a.d (j,a.i)) i
  unfold coach sluiceRow
  simp_rw [e]
  obtain ⟨d,b⟩ := a
  cases d
  · funext i
    change _ * 1 = _
    rw [Matrix.mul_one]
    dsimp only [overX]
    rw [probe_mul]
    congr 1
    ext
    simp [ModeBand.seat, MeromorphicJets.Seed.graph, Wing.read, probe_apply, one_apply, -PNat.mul_coe]
  · funext i
    dsimp only
    rw [graphMat, overX_mul_apply]
    dsimp only [overX]
    rw [Wing.read, probe_mul, probe_mul]
    rfl

lemma easy_coach (hp : Span w p (pitch k M)) (hc : MeromorphicJets.Current s P) :
    Easy _ _ (coach s P X p j a) := by
  have h := (arch_cleave hp X a.d).easy' (j,a.i)
  obtain ⟨d,b⟩ := a
  cases d
  · exact h.mul Easy.one
  · obtain ⟨_,g⟩ := current_decay hc
    exact h.mul (g.easy ..)

def coupling (z : ι → ℂ) (b : ModeBand k) : PMat (pad X p) (letter X J (long k p)) :=
  fun i => overX X (fun l => a.link b (p l) (z l)) i * coach s P X p j b i

/-- Forward Taylor jet for a folded finite Laurent sum. -/
def train (z : ι → ℂ) : PMat (pad X p) (letter X J (long k p)) :=
  ∑ b ∈ a.ahead, coupling s P X p j a z b

lemma train_zero : train s P X p j a 0 = coach s P X p j a := by
  rw [train, Finset.sum_eq_single a]
  · unfold coupling
    simp [ModeBand.link_zero _ _ _ le_rfl, overX, -PNat.mul_coe]
  · intro b hb hba
    unfold coupling
    simp [ModeBand.link_zero _ _ _ (Finset.mem_filter.mp hb).2, hba, overX, -PNat.mul_coe]
    rfl
  · simp [ModeBand.ahead]

lemma easy_train (hp : Span w p (pitch k M)) (hc : MeromorphicJets.Current s P) (h : Fine k M ε)
    (ht : 0 ≤ t) (hz : ∀ i, ‖z i‖ ≤ Real.exp t) :
    Easy _ _ (train s P X p j a z) := by
  refine Finset.sum_induction _ _ (fun _ _ e f => e.add f)
    (Easy.zero ((hp.long.shelf J).peer_left hp.modes X)) fun b hb => ?_
  exact (hp.modes.easy_over hp.modes X (h.link hp ht a b hz
    (fun l => False.elim (l.not_ge (Finset.mem_filter.mp hb).2)))).mul
    (easy_coach _ _ _ _ _ _ hp hc)

lemma train_point (z : ι → ℂ) (i) :
    train s P X p j a z i = train s P X p j a (fun _ => z i) i := by
  rw [train, train, Finset.sum_apply, Finset.sum_apply]
  rfl

lemma diff_train (i : ι) (u v) :
    Differentiable ℂ (fun z => train s P X p j a (fun _ => z) i u v) := by
  simp_rw [train, Finset.sum_apply, Matrix.sum_apply]
  refine Differentiable.fun_sum fun b hb => ?_
  simp_rw [coupling, Matrix.mul_apply, overX, kroneckerMap_apply]
  exact Differentiable.fun_sum fun _ _ => ((differentiable_const _).mul
    (ModeBand.diff_link _ _ _ (Finset.mem_filter.mp hb).2 _ _)).mul (differentiable_const _)

def horn (k : ℕ+) (z : ι → ℂ) : PMat (pad X p) (letter X J (long k p)) :=
  overX X fun i => MeromorphicJets.laurJet (p i) (long k p i) (long k p i) j (z i) *
    s.graph P (long k p i) (long k p i)

lemma only_forward (hz : ∀ i, z i ≠ 0) :
    train s P X p j a z =
      (fun i => overX X (fun l => a.hat (p l) (z l)) i * horn s P X p j k z i) -
        ∑ b ∈ a.behind, coupling s P X p j a z b := by
  rw [eq_sub_iff_add_eq, train, ModeBand.ahead, ModeBand.behind,
    Finset.sum_filter_add_sum_filter_not]
  funext i
  rw [Finset.sum_apply]
  simp_rw [coupling, coach_probe, horn, overX_mul_apply]
  dsimp only [overX]
  simp_rw [← Matrix.mul_assoc]
  rw [← ModeBand.serial _ _ _ (hz i), Matrix.sum_mul]
  ext
  rw [kroneckerMap_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rfl

end

/-! ## Inner and outer inclusions -/

variable [Sound] [HasCellAction] [HasInterchange] {W : Env ι} {X : ThermalReg W.thermalScale}

lemma sends_coach (hp : Span W.thermalScale p (pitch k M)) (hc : MeromorphicJets.Current s P)
    (A : J → Cell W X) (j : J) (a : ModeBand k) :
    Sends (page s P (long k p) A) (copies p (A j)) (coach s P X p j a) := by
  have h : Sends (sheet (long k p) A) (copies p (A j))
      (fun i => (arch X p a.d (j,a.i) i)ᴴ) := by
    rw [arch_star, ← shift_zero (copies ..)]
    apply sends_rip hp.long hp
    · apply (hp.long.shelf J).cheap hp.modes (.const 1)
      exact .of_forall fun _ _ _ => by rw [Wing.read, probe_apply]; split <;> simp
    · exact .of_forall fun _ _ _ e => by
        rw [Wing.read, probe_apply, ite_eq_right]
        exact fun f => e (congrArg Prod.fst f.symm)
  have g := (records_of_current hc X hp.long).easy
  obtain ⟨d,b⟩ := a
  cases d
  · exact (Sends.of_le (g.crop_le ..)).trans h
  · exact (g.crop_sends ..).trans h

lemma train_inside (hp : Span W.thermalScale p (pitch k M)) (hc : MeromorphicJets.Current s P) (h : Fine k M ε)
    (hz : ∀ i, ‖z i‖ ≤ 1) (A : J → Cell W X) (j : J) (a : ModeBand k) :
    Sends (page s P (long k p) A) (shift (copies p (A j)) ε) (train s P X p j a z) := by
  refine Finset.sum_induction _ _ (fun _ _ e f => e.add f)
    (Sends.zero _ _ ((hp.long.shelf J).peer_left hp.modes X)) (s := a.ahead) fun b hb => ?_
  have f := h.link hp (t := 0) le_rfl a b (z := z) (fun i => by simpa using hz i)
    (fun he => False.elim (he.not_ge (Finset.mem_filter.mp hb).2))
  rw [zero_mul, zero_add] at f
  exact (sends_coach hp hc A j b).trans (sends_copies hp hp f _)

lemma train_outside (hp : Span W.thermalScale p (pitch k M)) (h : Fine k M ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : ∀ i, ‖z i‖ = Real.exp t)
    {R : Cell W (letter X J (long k p))} {j : J} (a : ModeBand k)
    {c : J → Cell W X} {u : J → ℝ} {L : ℝ} (hu : u j ≤ t) {y : Cell W X}
    (full : Sends R (shift (copies p y) (2 * ε)) (horn s P X p j k z))
    (prev : ∀ b : ModeBand k, b.r < a.r →
      Sends R (copies p (sluice M c u L b.d (j,b.i))) (coach s P X p j b)) :
    Sends R (shift (copies p (sluice M c u L a.d (j,a.i) ⊔ shift y (-(t * a.x M)))) (3 * ε))
      (train s P X p j a z) := by
  rw [only_forward _ _ _ _ _ _ (fun i =>
    norm_pos_iff.mp ((hz i).symm ▸ Real.exp_pos _))]
  apply Sends.sub
  · have f := (sends_copies hp hp (h.hat hp ht a hz) y).shift (2 * ε)
    refine (full.trans f).post ?_
    rw [shift_shift, show t * (-a.x M) + ε + 2 * ε =
      -(t * a.x M) + 3 * ε by ring, ← shift_shift, shift_copies]
    exact shift_mono_left _ (copies_mono _ le_sup_right)
  · refine Finset.sum_induction _ _ (fun _ _ e f => e.add f)
      (Sends.zero _ _ ((hp.long.shelf J).peer_left hp.modes X)) fun b hb => ?_
    have he : b.r < a.r := lt_of_not_ge (Finset.mem_filter.mp hb).2
    have f := h.link hp ht a b (fun i => (hz i).le) (fun _ i => (hz i).ge)
    refine ((prev b he).trans (sends_copies hp hp f _)).post ?_
    refine le_trans ?_ (shift_mono_left _ (copies_mono _ le_sup_left))
    dsimp only
    rw [shift_copies, shift_copies]
    apply copies_mono
    rw [sluice, sluice, shift_shift, shift_shift]
    apply shift_mono_right
    change -L - u j * b.x M + _ ≤ -L - u j * a.x M + _
    have bx : b.x M ≤ a.x M :=
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr he.le) hp.pos.le
    nlinarith [hp.pos, h.small]

lemma Station.horn_sends {C b R : ℝ} {t : MeromorphicJets.Scope S}
    (σ : Station s P t W.thermalScale (long k p) p M (pitch k M) C b R ε)
    {A : J → Cell W X} (hA : ∀ i, Strip (A i) (cellO W X) R)
    (j : J) (hz : ∀ i, 1 ≤ ‖z i‖ ∧ ‖z i‖ ≤ Real.exp b)
    (hw : ∀ i, MeromorphicJets.place (P j) (z i) ∈ MeromorphicJets.wet P)
    {y : Cell W X} (hy : Strip y (cellO W X) R)
    (h : jet s P t (long k p) p A (fun i => MeromorphicJets.place (P j) (z i)) ≤ shift (copies p y) ε) :
    Sends (page s P (long k p) A) (shift (copies p y) (2 * ε)) (horn s P X p j k z) := by
  obtain ⟨B,f⟩ := skolem.mp <| σ.kit.mono fun i hi => hi.collar j _ (hz i).1 (hz i).2
  have g := sends_copies σ.slice σ.slice
    (σ.slice.modes.cheap_exp σ.slice.modes σ.slice (P := B) (f.mono fun i hi => hi.2)) y
  have l := via (((σ.pushes hw A).sends).post h) (g.shift ε)
  rw [shift_shift] at l
  refine σ.salvage (σ.depth.shelf J) σ.slice.modes (σ.strip_page hA) (copies_strip p hy)
    (by have := σ.pos; positivity) (l.post (shift_mono_right _ (by linarith [σ.pos, σ.small]))) ?_
  exact f.mono fun i hi => hi.1

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
