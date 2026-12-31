module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Pile
public import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Representing pressure by actual envelopes

To see the length semantics in pressure statements.
Definitions: what does it mean to be measuring array sums,
and their envelope (by lattice representatives, in length
completion)?

Main result: `receipt`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter Duration
open scoped Topology

variable {I : Type} {X : I → Type} {Ω : Type*} [MeasurableSpace Ω]
variable (L : I → Type*)

/-- Actual offer inputs in ambient lattices. -/
structure Drawer (X : I → Type) (L : I → Type*) where
  o : ∀ i, L i
  E : ∀ i, X i → L i

namespace Drawer

variable {L} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, BT (L i)]
variable (D : Drawer X L)
variable (A : Assay X Ω)

/-- Normalized (relative) length. -/
def toll (x y : ∀ i, L i) (i : I) : ℝ :=
  gap (x i) (y i) / A.unit i

variable (F : Filter I)

/-- Inclusion in length semantics. -/
def Below (x y : ∀ i, L i) : Prop := Tendsto (toll A x y) F (𝓝 0)

/-- Offers at prices b summed over the sample array a. -/
def deposit (b : Price X) (a : Sample X) : ∀ i, L i :=
  fun i => choosePile (D.o i) (a i) (D.E i) (fun x => b ⟨i,x⟩)

/-- Envelope of offers per length semantics. -/
def Envelope (b : Price X) (x : ∀ i, L i) : Prop :=
  (∀ a : A.arrays F, Below A F (D.deposit b a) x) ∧
    ∀ w : ∀ i, L i, (∀ a : A.arrays F, Below A F (D.deposit b a) w) → Below A F x w

/-- Approach in length. -/
def Heard (b : Price X) (x : ∀ i, L i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a : A.arrays F in atTop, ∀ᶠ i in F,
    toll A (D.deposit b a) x i < ε ∧ toll A x (D.deposit b a) i < ε

variable (r : I → Reading Ω)

def Records : Prop :=
  ∀ b a i, A.read (r i) (A.total b a i) = toll A (D.deposit b a) D.o i

/-- Interpretation lemma contents. -/
structure Receipt : Prop where
  order :
    (∀ x : ∀ i, L i, Below A F x x) ∧
    (∀ x y z : ∀ i, L i, Below A F x y → Below A F y z → Below A F x z)
  exists_envelope (b : Price X) :
    A.Regular F r b → ∃ z : Sample X, D.Envelope A F b (D.deposit b z)
  convergence {b : Price X} {x} :
    A.Regular F r b → D.Envelope A F b x → D.Heard A F b x
  length {b : Price X} {x} :
    A.Regular F r b → D.Envelope A F b x →
      Tendsto (toll A x D.o) F (𝓝 (A.pressure F r b))
  excess {b c} {x y} (u : ℝ) :
    A.Relative F r b c → D.Envelope A F b x → D.Envelope A F c y → 0 ≤ u →
    Tendsto (toll A (fun i => shift (x i) (-u)) y) F (𝓝 (A.difference F r b c u))
  constant :
    (∀ c : ℝ, A.Regular F r (fun _ => c)) →
    ∃ z : Sample X, ∃ e : ∀ i, L i, ∀ c : ℝ,
      D.Envelope A F (fun _ => c) (D.deposit (fun _ => c) z) ∧
      ∀ᶠ i in F, D.deposit (fun _ => c) z i = shift (e i) c ⊔ D.o i

/-! ### Order and envelope claims via triangle inequalities -/

variable {D A F r}
  (s : A.Sound F)
  {b c : Price X} {x y z : ∀ i, L i}

section
omit [∀ i, BT (L i)]

lemma Below.refl (A : Assay X Ω) (F : Filter I) (x : ∀ i, L i) : Below A F x x := by
  unfold Below
  exact tendsto_const_nhds.congr fun i => by simp [toll]

include s

lemma toll_nonneg (x y : ∀ i, L i) (i) : 0 ≤ toll A x y i :=
  div_nonneg (gap_nonneg ..) (s.unit_pos i).le

lemma toll_triangle (x y z : ∀ i, L i) (i) : toll A x z i ≤ toll A x y i + toll A y z i := by
  unfold toll
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) (s.unit_pos i).le

lemma Below.trans (h : Below A F x y) (h' : Below A F y z) : Below A F x z := by
  unfold Below at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h.add h') (toll_nonneg s x z) (toll_triangle s x y z)

lemma below (h : ∀ ε, 0 < ε → ∀ᶠ i in F, toll A x y i < ε) : Below A F x y :=
  tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (toll_nonneg s ..), h⟩

end

lemma le_deposit (D : Drawer X L) (b a i) : D.o i ≤ D.deposit b a i := le_pile ..

lemma deposit_mono {a a' : Sample X} (h : a ≤ a') (i) : D.deposit b a i ≤ D.deposit b a' i := by
  apply pile_le.mpr
  exact ⟨le_deposit .., fun _ hx =>
    member_le_pile _ _ (fun x => packet (D.o i) (D.E i x) (b ⟨i,x⟩)) (h i hx)⟩

include s

lemma Heard.envelope (h : D.Heard A F b x) : D.Envelope A F b x := by
  have := s.directed
  constructor
  · intro a
    refine below s fun ε hε => ?_
    obtain ⟨a', ha', close⟩ := ((eventually_ge_atTop a).and (h ε hε)).exists
    filter_upwards [close] with i hi
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (gap_mono_left (deposit_mono ha' i) _) (s.unit_pos i).le) hi.1
  · intro w hw
    refine below s fun ε hε => ?_
    obtain ⟨a,ha⟩ := (h _ (half_pos hε)).exists
    filter_upwards [ha, (hw a).eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
    exact (toll_triangle s _ _ _ i).trans_lt (add_halves ε ▸ add_lt_add hi.2 hi')

lemma Envelope.heard (h : D.Envelope A F b x) (h' : D.Heard A F b y) : D.Heard A F b x := by
  have e := h'.envelope s
  intro ε hε
  filter_upwards [h' _ (half_pos hε)] with a ha
  filter_upwards [ha, (e.2 _ h.1).eventually (gt_mem_nhds (half_pos hε)),
    (h.2 _ e.1).eventually (gt_mem_nhds (half_pos hε))] with i hi hi₁ hi₂
  exact ⟨(toll_triangle s _ _ _ i).trans_lt (add_halves ε ▸ add_lt_add hi.1 hi₁),
    (toll_triangle s _ _ _ i).trans_lt (add_halves ε ▸ add_lt_add hi₂ hi.2)⟩

/-! ### Limits of normalized (relative) costs -/

variable (hr : D.Records A r)
include hr

omit s in
lemma close_price (h : A.Regular F r b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : A.arrays F in atTop, ∀ᶠ i in F,
      |toll A (D.deposit b a) D.o i - A.pressure F r b| < ε := by
  filter_upwards [h.measures.directed.eventually (Metric.ball_mem_nhds _ hε)] with a ha
  filter_upwards [(h.measures.array a).eventually (Metric.isOpen_ball.mem_nhds ha)] with i hi
  rw [←hr]
  exact hi

lemma Heard.length (h : D.Heard A F b x) (hb : A.Regular F r b) :
    Tendsto (toll A x D.o) F (𝓝 (A.pressure F r b)) := by
  have := s.directed
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨a, near, fuel⟩ :=
    ((h _ (half_pos he)).and (close_price hr hb _ (half_pos he))).exists
  filter_upwards [near, fuel] with i close length
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at length
  constructor
  · linarith [toll_triangle s (D.deposit b a) x D.o i]
  · linarith [toll_triangle s x (D.deposit b a) D.o i]

private def slide (x : ∀ i, L i) (t : ℝ) : ∀ i, L i := fun i => shift (x i) t

omit s hr in
private lemma slide_toll (x y : ∀ i, L i) (t i) :
    toll A (slide x t) (slide y t) i = toll A x y i := by simp [slide, toll]

omit s hr in
private lemma deposit_cost (b c : Price X) (a i) {u} (hu : 0 ≤ u) :
    toll A (slide (D.deposit b a) (-u)) (D.deposit c a) i =
      toll A (D.deposit (Assay.mixed b c u) a) D.o i - toll A (D.deposit c a) D.o i := by
  unfold toll
  rw [← sub_div]
  have eq :
      D.deposit (Assay.mixed b c u) a i =
        slide (D.deposit b a) (-u) i ⊔ D.deposit c a i := by
    unfold slide deposit Assay.mixed
    rw [← choosePile_mix _ _ _ _ _ hu]
    congr 1
    exact funext fun _ => max_comm ..
  rw [eq, Duration.gap_sup, sup_eq_left.mpr (D.le_deposit ..), add_sub_cancel_right]

omit hr in
private lemma through (x y x' y' : ∀ i, L i) (t i) :
    toll A (slide x t) y i ≤ toll A x x' i + toll A (slide x' t) y' i + toll A y' y i := by
  rw [←slide_toll x x' t]
  exact (toll_triangle s _ y' _ i).trans
    (add_le_add_left (toll_triangle s _ _ _ i) _)

lemma Heard.cost (h : D.Heard A F b x) (k : D.Heard A F c y)
    (rel : A.Relative F r b c) {u} (hu : 0 ≤ u) :
    Tendsto (toll A (fun i => shift (x i) (-u)) y) F (𝓝 (A.difference F r b c u)) := by
  have := s.directed
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have ht : 0 < ε/4 := by positivity
  obtain ⟨a, nx, ny, s₁, s₂⟩ := ((h _ ht).and ((k _ ht).and
    ((close_price hr rel.regular₂ _ ht).and (close_price hr (rel.regular u) _ ht)))).exists
  filter_upwards [nx,ny,s₁,s₂] with i hx hy pc pm
  rw [Real.dist_eq, abs_lt, Assay.difference]
  rw [abs_lt] at pc pm
  change -ε < toll A (slide x (-u)) y i - _ ∧ toll A (slide x (-u)) y i - _ < ε
  constructor
  · linarith [through s (D.deposit b a) (D.deposit c a) x y (-u) i,
      deposit_cost (A := A) (D := D) b c a i hu]
  · linarith [through s x y (D.deposit b a) (D.deposit c a) (-u) i,
      deposit_cost (A := A) (D := D) b c a i hu]

/-!
### Capture

Arrange good capture of any countable menu of offers on a common sample,
by saturating approximations at one array per price per accuracy.
-/

private def ball (b : Price X) (ε : ℝ) (a : Sample X) (i : I) (z : Finset (X i)) : Prop :=
  let y := choosePile (D.o i) z (D.E i) (fun x => b ⟨i,x⟩)
  gap (D.deposit b a i) y / A.unit i < ε ∧ gap y (D.deposit b a i) / A.unit i < ε

private lemma cauchy (h : A.Regular F r b) {ε} (he : 0 < ε) :
    ∃ a, ∀ᶠ v : A.arrays F in atTop, ∀ᶠ i in F,
      ball (D := D) (A := A) b ε a i (v.val i) := by
  obtain ⟨_,_⟩ := atTop_neBot_iff.mp s.directed
  obtain ⟨a,ha⟩ := eventually_atTop.1 (close_price hr h _ (half_pos he))
  refine ⟨a.val, ?_⟩
  filter_upwards [eventually_ge_atTop a] with v hv
  filter_upwards [ha a le_rfl, ha v hv] with i ha' hv'
  have le : D.deposit b a i ≤ D.deposit b v i := deposit_mono hv _
  change toll A (D.deposit b a) (D.deposit b v) i < ε ∧ toll A (D.deposit b v) (D.deposit b a) i < ε
  constructor
  · rw [toll, gap_eq_zero.mpr le, zero_div]
    exact he
  · have eq : toll A (D.deposit b v) (D.deposit b a) i =
          toll A (D.deposit b v) D.o i - toll A (D.deposit b a) D.o i := by
      unfold toll
      conv_rhs => lhs; lhs; lhs; rw [←sup_eq_left.mpr le]
      rw [←sub_div, Duration.gap_sup, sup_eq_left.mpr (D.le_deposit ..), add_sub_cancel_right]
    rw [abs_lt] at ha' hv'
    linarith

omit s
variable {U : UFrame I} [U.CI] (su : A.Sound U.f)
include su

lemma exists_heard {J : Type*} [Countable J] (g : J → Price X) (h : ∀ j, A.Regular U.f r (g j)) :
    ∃ z : Sample X, ∀ j, D.Heard A U.f (g j) (D.deposit (g j) z) := by
  have := su.directed
  let B := J × {q : ℚ // (0:ℝ) < q}
  choose a ca using fun k : B => cauchy su hr (h k.1) k.2.prop
  let P (i : I) (k : B) (x : Finset (X i)) :=
    ball (A := A) (D := D) (g k.1) (k.2.val:ℝ) (a k) i x
  have finite (t : Finset B) : ∀ᶠ i in U.f, ∃ x, ∀ k ∈ t, P i k x := by
    obtain ⟨v,hv⟩ := ((eventually_all_finset t).mpr (fun k _ => ca k)).exists
    filter_upwards [(eventually_all_finset t).mpr hv] with i hi
    exact ⟨v.val i,hi⟩
  obtain ⟨z,hz⟩ := U.saturation (P := P) finite
  refine ⟨z, fun j ε he => ?_⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (half_pos he)
  let k : B := ⟨j,q,hq⟩
  filter_upwards [ca k] with v hv
  filter_upwards [hz k, hv] with i nz nv
  have dist {x y} (h₁ : toll A x (D.deposit (g j) (a k)) i < q)
      (h₂ : toll A (D.deposit (g j) (a k)) y i < q) :
      toll A x y i < ε := by
    linarith [toll_triangle su x (D.deposit (g j) (a k)) y i]
  exact ⟨dist nv.2 nz.1, dist nz.2 nv.1⟩

/-! ### Constants: contraction under lowering -/

omit hr su in
private lemma lower {c d : ℝ} (le : c ≤ d) (a i) :
    D.deposit (fun _ => c) a i = shift (D.deposit (fun _ => d) a i) (-d+c) ⊔ D.o i := by
  let T := D.deposit (fun _ => c) a i
  let S := D.deposit (fun _ => d) a i
  have sh (x) : shift (D.E i x) c = shift (shift (D.E i x) d) (-d+c) := by
    rw [shift_shift]; ring_nf
  apply le_antisymm
  · refine choosePile_le.mpr ⟨le_sup_right, fun x hx => le_sup_of_le_left ?_⟩
    rw [sh x]
    exact shift_mono_left _ ((choosePile_le.mp (le_refl S)).2 x hx)
  · refine sup_le (shift_le_iff.mpr (choosePile_le.mpr ⟨?_,?_⟩)) (D.le_deposit ..)
    · exact (D.le_deposit ..).trans (le_shift _ (by linarith))
    · intro x hx
      apply shift_le_iff.mp
      rw [← sh]
      exact (choosePile_le.mp (le_refl T)).2 x hx

omit hr [U.CI] in
private lemma lower_toll {c d : ℝ} (le : c ≤ d) (a a' i) :
    toll A (D.deposit (fun _ => c) a) (D.deposit (fun _ => c) a') i ≤
    toll A (D.deposit (fun _ => d) a) (D.deposit (fun _ => d) a') i := by
  unfold toll
  apply div_le_div_of_nonneg_right _ (su.unit_pos _).le
  rw [lower le, lower le, Duration.gap_sup, gap_eq_zero.mpr le_sup_right, add_zero]
  exact le_trans (gap_anti_right (le_sup_left.trans le_sup_right) _)
    (le_of_eq (gap_shift_shift ..))

/-- Envelopes in length semantics, including recovery of a common
lattice to price at all constants. -/
theorem receipt : D.Receipt A U.f r := by
  have ex {b} (hb : A.Regular U.f r b) : ∃ z, D.Heard A U.f b (D.deposit b z) := by
    obtain ⟨z,hz⟩ := exists_heard hr su (fun _ : Unit => b) (fun _ => hb)
    exact ⟨z, hz ()⟩
  have hit {b x} (hb : A.Regular U.f r b) (h : D.Envelope A U.f b x) :
      D.Heard A U.f b x := by
    obtain ⟨z,hz⟩ := ex hb
    exact h.heard su hz
  refine
    { order := ⟨Below.refl A U.f, fun _ _ _ => Below.trans su⟩
      exists_envelope := fun b hb => (ex hb).imp fun z hz => hz.envelope su
      convergence := hit
      length := fun hb h => (hit hb h).length su hr hb
      excess := fun _ rel h k =>
        (hit rel.regular₁ h).cost su hr (hit rel.regular₂ k) rel
      constant := ?_ }
  intro h
  obtain ⟨z,hz⟩ := exists_heard hr su (fun n : ℕ => fun _ => n) (fun _ => h _)
  obtain ⟨f,hf⟩ := UFrame.CI.exists_tendsto U
  refine ⟨z, fun i => shift (D.deposit (fun _ => f i) z i) (-(f i:ℝ)), fun c => ⟨?_,?_⟩⟩
  · obtain ⟨n, le⟩ := exists_nat_ge c
    refine Heard.envelope su (fun ε he => ?_)
    filter_upwards [hz n ε he] with a ha
    filter_upwards [ha] with i hi
    exact ⟨(lower_toll su le a z i).trans_lt hi.1, (lower_toll su le z a i).trans_lt hi.2⟩
  · obtain ⟨n, le⟩ := exists_nat_ge c
    filter_upwards [hf.eventually (eventually_ge_atTop n)] with i hi
    rw [shift_shift]
    exact lower (le.trans (Nat.cast_le.mpr hi)) _ _

end Drawer
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
