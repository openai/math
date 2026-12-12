module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Polynomial
import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Algebraic
import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Tower
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Height


noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Arith Matrix Module PolyAction MvPolynomial _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Dist

variable {K d σ : Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]

/-! ## Local construction -/

namespace Encoding

variable {L : Type} [Field L] [Algebra K L]
  {x : σ → K} {T : Matrix σ σ L} {B : Matrix d d L} {w : d → ℝ}
  (e : Encoding x T B w) {n : ℕ}

/-- Desired test flag. For convenience also asserts that all the
supplied rows (except at the floor weight) are literally among the
generators of the flag. -/
structure Shows (F : Tests K L (Dist d σ n K)) : Prop where
  spans : F.Spans
  selected (k) : F.wt k = e.m ∨
    ∃ j q, e.δ + q.totalDegree ≤ n ∧ F.wt k = w j ∧
      F.row k = series T (e.P j) n q
  full (j q) : e.δ + q.totalDegree ≤ n →
    series T (e.P j) n q ∈ F.flag (w j)

lemma full_extend (F : Tests K L (Dist d σ n K)) (j : d) {a : ℕ}
    (h : ∀ m : Mon σ a,
      series T (e.P j) n (move T (mono (K := K) m)) ∈ F.flag (w j))
    {q} (dq : q.totalDegree ≤ a) :
    series T (e.P j) n q ∈ F.flag (w j) :=
  mem_of_move K T e.unit ((F.flag (w j)).comap (series T (e.P j) n)) h dq

lemma show_by_greedy (big : e.δ ≤ n) :
    ∃ G : Framing K (d × Mon σ n), e.Shows (G.tests (block d T n)) := by
  let H := block d T n
  let M := d × Mon σ n
  let J := (d × Mon σ (n - e.δ)) ⊕ M
  let r : Matrix J M K :=
    of (Sum.elim
      (fun jm im => coeffVec n (e.P jm.1 im.1 * mono jm.2) im.2)
      (1 : Matrix M M K))
  let wt : J → ℝ := Sum.elim (fun jm => w jm.1) (fun _ => e.m)
  let U := r.map (algebraMap K L) * H
  let A := Tests.ofMatrix K U wt
  have hu : IsUnit H := unit_block T e.unit
  have base : U.submatrix Sum.inr id = H := by
    change (1 : Matrix M M K).map (algebraMap K L) * H = _
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have spans : A.Spans := by
    have h₀ : (A.sub Sum.inr).Spans :=
      Tests.ofMatrix_spans K (M := U.submatrix Sum.inr id)
        (base.symm ▸ linearIndependent_rows_of_isUnit hu) (wt ∘ Sum.inr)
    apply top_unique
    rw [← h₀]
    exact Submodule.span_mono (Set.range_comp_subset_range Sum.inr A.row)
  have le {a b} (ha : a ≤ e.δ) (hb : b ≤ n - e.δ) : a + b ≤ n := by omega
  have row (j m) : A.row (Sum.inl (j,m)) = series T (e.P j) n (move T (mono (K := K) m)) :=
    row_series _ _ wt r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m)))
      (fun _ _ => rfl)
  obtain ⟨G, sel, full⟩ := Framing.greedy H r wt spans
  refine ⟨G, G.spans H hu, ?_, ?_⟩
  · intro k
    obtain ⟨(⟨j,m⟩ | _), wt_eq, row_eq⟩ := sel k
    · exact .inr ⟨j, _, le le_rfl (deg_move T (degree_mono m)), wt_eq,
        row_eq.trans (row j m)⟩
    · exact .inl wt_eq
  · intro j q deg
    refine full_extend e _ j (a := n - e.δ) ?_ (by omega)
    intro m
    rw [← row]
    exact full (Sum.inl (j,m))

lemma show_system (big : e.δ ≤ n) :
    ∃ G : Framing K (d × Mon σ n), e.Shows (G.tests (block d T n)) ∧
      (e.Plain → G.IsRepeated) := by
  by_cases plain : e.Plain
  swap
  · obtain ⟨G,h⟩ := show_by_greedy e big
    exact ⟨G,h,fun absurd => (plain absurd).elim⟩
  obtain ⟨-, δz, R, eqB, const⟩ := plain
  let C₀ : Framing K d := ⟨R, Framing.unit_from_ext (eqB.symm ▸ e.unitB), w⟩
  let G := C₀.copies (Mon σ n)
  let F := G.tests (block d T n)
  have le {a b} (ha : a ≤ e.δ) (hb : b ≤ n) : a + b ≤ n := by omega
  have row (j m) : F.row (j,m) = series T (e.P j) n (move T (mono (K := K) m)) := by
    refine row_series _ _ G.wt G.r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m))) ?_
    intro i m'
    change R j i * (1 : Matrix (Mon σ n) (Mon σ n) K) m m' = _
    simp [one_apply, coeffVec_apply, const, coeff_C_mul, mono, coeff_monomial,
      Mon.val_injective.eq_iff]
  refine ⟨G, ⟨G.spans _ (unit_block T e.unit), ?_, ?_⟩, fun _ => ⟨C₀,rfl⟩⟩
  · rintro ⟨j,m⟩
    exact .inr ⟨j, _, le le_rfl (deg_move T (degree_mono m)), rfl, row j m⟩
  · intro j q deg
    refine full_extend e F j (a := n) ?_ (by omega)
    intro m
    rw [← row]
    exact F.row_mem_flag (j,m)

/-! ## Profile properties -/

lemma atom_center (j) (q : MvPolynomial σ L) (deg : e.δ + q.totalDegree ≤ n) :
    (series T (e.P j) n q).comp (atom n x) =
      (MvPolynomial.eval (algebraMap K L ∘ x) q * e.s) • (Tests.ofMatrix K B w).row j := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply, series_atom _ _ _
    (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
    LinearMap.smul_apply, Tests.ofMatrix_apply, mulVec, dotProduct, smul_eq_mul, mul_assoc]
  simp_rw [e.eval, mul_assoc, ← Finset.mul_sum]

namespace Shows

variable {e} {F : Tests K L (Dist d σ n K)}

lemma low (h : e.Shows F) (k) : e.m ≤ F.wt k := by
  rcases h.selected k with eq | ⟨j, _, _, eq, _⟩
  · exact eq.ge
  · rw [eq]; exact e.low j

lemma pulls_atom (h : e.Shows F) :
    (Tests.ofMatrix K B w).Pulls F (atom n x) := by
  intro k
  rcases h.selected k with eq | ⟨j, q, deg, eq, row⟩
  · have span := Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit e.unitB) w
    rw [eq, span.flag_eq_top e.low]
    exact Submodule.mem_top
  · rw [row, atom_center e j q deg, eq]
    exact Submodule.smul_mem _ _ ((Tests.ofMatrix K B w).row_mem_flag j)

lemma pulls_shift (h : e.Shows F) {n' : ℕ} {F' : Tests K L (Dist d σ n' K)}
    (h' : e.Shows F') (r : MvPolynomial σ K) (dr : n + r.totalDegree ≤ n') :
    F'.Pulls F (shift n n' r) := by
  intro k
  rcases h.selected k with eq | ⟨j, q, deg, eq, row⟩
  · rw [eq, h'.spans.flag_eq_top h'.low]
    exact Submodule.mem_top
  · rw [row, series_shift _ _ _ (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
      eq]
    refine h'.full _ _ ((Nat.add_le_add_left (totalDegree_mul _ _) _).trans ?_)
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add deg (deg_ex le_rfl)).trans dr

lemma pulls_moment (h : e.Shows F) {p : MvPolynomial σ K} (dp : e.δ + p.totalDegree ≤ n)
    {V : Submodule K (Dist d σ n K)}
    (blind : ∀ q : MvPolynomial σ K, q.totalDegree ≤ e.δ → MvPolynomial.eval x q = 0 →
      ∀ y ∈ V, moment n (p * q) y = 0) :
    (F.restrict V).Pulls (Tests.ofMatrix K B w) ((moment n p).comp V.subtype) := by
  have eq : (shift e.δ n p).comp V.subtype =
      (atom e.δ x).comp ((moment n p).comp V.subtype) := by
    apply LinearMap.ext
    intro y
    exact freeze (fun q dq van => blind q dq van y y.property)
  intro j
  have ex := atom_center (n := e.δ) e j 1 (by simp)
  rw [map_one (MvPolynomial.eval _), one_mul] at ex
  apply (Submodule.smul_mem_iff _ e.ne).mp
  rw [← LinearMap.smul_comp, ← ex, LinearMap.comp_assoc, ← eq, ← LinearMap.comp_assoc,
    series_shift T (e.P j) 1 (fun i => by simpa using e.deg j i), one_mul]
  exact (F.pulls_restrict V).mem (h.full _ _ ((Nat.add_le_add_left (deg_ex le_rfl) _).trans dp))

end Shows
end Encoding

/-! ## Construction of the tower -/

variable [NumberField K] {i : RootI K} {A : CmpFamily K} {S : Marks K}

lemma exists_tower [GeometryResults] (ha : A.Converges i S)
    (B : BasisSystem S d) (h : B.toTest.DefinedOver (A.coeff i S)) :
    ∃ (τ : Type) (_ : Finite τ), Nonempty (Tower τ B.toTest) := by
  obtain ⟨p, e, plain⟩ := exists_encodings B h
  obtain ⟨b,hb⟩ := Finite.exists_le (fun v => (e v).δ)
  let shape := fun D => d × Mon p.shape (b + D)
  have one (D) : ∃ F : TestSystem S (shape D),
      F.Converges ∧ ∀ v, (e v).Shows (F.test v) := by
    choose G shows repeated using
      fun v => (e v).show_system ((hb v).trans (Nat.le_add_right b D))
    refine ⟨_, Framing.stages_converge i ha (poly p.c (b + D)) (poly_mem p.mem _) G
      (fun t => repeated _ (plain t)), ?_⟩
    intro v
    rw [Framing.stages_test, poly_here]
    exact shows v
  choose stage cvg shows using one
  refine ⟨p.shape, inferInstance, ⟨{
    center := p.x
    b := b
    shape := shape
    m v := (e v).m
    stage := stage
    low D v := (shows D v).low
    cvg := cvg
    moment D := moment (b + D)
    lift D := atom (b + D) p.x
    pulls D v := (shows D v).pulls_atom
    at_lift D q y deg := moment_atom (deg.trans (Nat.le_add_left ..)) p.x y
    transition := ?_
    filtered D V q deg van v := (shows D v).pulls_moment (Nat.add_le_add (hb v) deg)
      (fun r dr => van r (dr.trans (hb v)))
  }⟩⟩
  intro D D' r dr
  exact ⟨shift (b + D) (b + D') r,
    fun v => (shows D v).pulls_shift (shows D' v) r (by omega),
    fun q deg y => (moment_shift (deg.trans (Nat.le_add_left ..)) r y).symm⟩

/-! ## Conclusion -/

open Filter

omit [Fintype σ] [DecidableEq σ] [DecidableEq d] in
lemma Tower.exists_hulls [GeometryResults] {B : TestSystem S d} (T : Tower σ B)
    (s : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (x : ℕ → d → K)
    (hx : ∀ n, x n ≠ 0) (low : ∀ n, B.ht (t n) (x n) ≤ s * t n) :
    Nonempty (T.Hulls s) := by
  choose U largest stable using
    fun D => GeometryResults.stableHull (T.stage D) (T.cvg D) s
  refine ⟨{
    U := U
    largest := largest
    natural hf y hy := (stable _).natural (stable _) hf ⟨y, hy, rfl⟩
    central := ?_
  }⟩
  intro D
  obtain ⟨δ, hd, hup⟩ := (stable D).upper
  have map := (T.pulls D).eventually_map_low (lt_add_of_pos_right s hd)
  obtain ⟨n, mapn, up⟩ := (ht.eventually (map.and hup)).exists
  exact ⟨x n, hx n, up (mapn ⟨x n, TestSystem.mem_low (low n), rfl⟩)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

namespace OAI.NumberTheory.Transcendence.CurvePeriods

public theorem FrameTransfer.assemblyStep [GeometryResults] : FrameTransfer := by
  intro K _ _ i A S ha
  classical
  by_contra no
  obtain ⟨d, _, B, t, x, s, a, defB, lt, semi, ht, -, hx, low⟩ :=
    GeometryResults.semistable _ no
  obtain ⟨_, _, ⟨T⟩⟩ := Frames.exists_tower ha B defB
  obtain ⟨H⟩ := T.exists_hulls s ht x hx low
  exact H.contradiction lt semi

end OAI.NumberTheory.Transcendence.CurvePeriods
