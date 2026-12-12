module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec
public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Box
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Propagation of multiplicity through gauge changes, rank corrections and boxes

"Loss" for a pair of gate-pairs is a multiplicity property against all
rank corrections and stop choices. We follow the analogous single-gate
`Sensor.Transfer`; the underlying multiplicity toolkit (`Dual.SplitPower`
etc.) is shared.

Here we develop the algebra, leaving the product formula and tree
accounting to later modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual Site
namespace Shape

variable {p : Levels} {s : Shape p} {R S T K L : Type}

/-! ## Coordinates -/

instance (s : Shape p) (x) : Fintype (s.Plug x) := by
  cases x <;> unfold Plug <;> infer_instance

/-- Raw coordinates in a double operation. -/
abbrev Raw (s : Shape p) :=
  Bool × ((Σ i, s.Row i × s.Col i) ⊕ Σ x, s.Local x × s.Plug x)

def pack (g : Bool → s.Gates R) (t : Bool → s.Stops R) : s.Raw → R
  | (c, .inl ⟨i,a,b⟩) => g c i a b
  | (c, .inr ⟨x,a,b⟩) => t c x a b

def rawG (z : s.Raw → R) (c : Bool) : s.Gates R :=
  fun i => Matrix.of fun a b => z (c, .inl ⟨i,a,b⟩)
def rawT (z : s.Raw → R) (c : Bool) : s.Stops R :=
  fun x a b => z (c, .inr ⟨x,a,b⟩)

def produce [CommSemiring R] (z : s.Raw → R) (e : s.Entry) : R :=
  ∑ c, s.output (rawG z c) (rawT z c) e

lemma produce_pack [CommSemiring R] (g : Bool → s.Gates R) (t : Bool → s.Stops R)
    (e : s.Entry) : produce (pack g t) e = ∑ c, s.output (g c) (t c) e := rfl

def gmap (φ : R → S) (g : s.Gates R) : s.Gates S :=
  fun i => (g i).map φ
def tmap (φ : R → S) (t : s.Stops R) : s.Stops S :=
  fun x a b => φ (t x a b)

lemma map_pack (φ : R → S) (g : Bool → s.Gates R) (t : Bool → s.Stops R) :
    φ ∘ pack g t = pack (gmap φ ∘ g) (tmap φ ∘ t) := by
  funext ⟨c,i⟩
  cases i <;> rfl

lemma gmap_add [Semiring R] [Semiring S]
    (φ : R →+* S) (g g' : s.Gates R) :
    gmap φ (g + g') = gmap φ g + gmap φ g' := by
  ext; exact map_add φ _ _

/-! ## Gauge invariance of production -/

section

open Matrix

variable [Field K]

def Gauge.rev (h : s.Gauge K) : s.Gauge K where
  outer i := (h.outer i)⁻¹
  inner := h.inner⁻¹

def pullStops (h : s.Gauge K) (t : s.Stops K) : s.Stops K
  | chord i => fun a => t (chord i) a ᵥ* (h.outer i).val
  | rail i => t (rail i)
  | hub => t hub

private def block (g : s.Gates K) (m : s.Memory) (i) : Matrix (s.State i) s.Mid K :=
  Matrix.of fun a b => g i (a,(m i).1) (b,(m i).2)

private lemma block_gauge (h : s.Gauge K) (g : s.Gates K) (m : s.Memory) (i) :
    block (s.gauge h g) m i = (h.outer i).val * block g m i * s.right h i := by
  ext
  simp [block, gauge, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma prod_site [CommMonoid R] (f : Site → R) :
    ∏ x, f x = (∏ i, f (chord i)) * ((∏ i, f (rail i)) * f hub) := by
  rw [show Finset.univ = ({chord true, chord false, rail true, rail false, hub} : Finset Site) by
    ext x; cases x with
    | hub => simp
    | chord i | rail i => cases i <;> simp]
  simp [mul_assoc]

private def outerStop (t : s.Stops K) (e : s.Entry) (i) : s.State i → K :=
  t (chord i) (s.atSite e _)

private def auxStop (t : s.Stops K) (e : s.Entry) (m : s.Memory)
    (j : Bool → Fin p.J) : K :=
  (∏ i, t (rail i) (s.atSite e _) ((m i).1,j i)) *
    t hub (s.atSite e _) (fun i => ((m i).2,j i))

private lemma output_eq (g : s.Gates K) (t : s.Stops K) (e : s.Entry) :
    s.output g t e = ∑ j, ∑ m,
      (∑ k, ∏ i, (outerStop t e i ᵥ* block g m i) k) * auxStop t e m j := by
  rw [output, close, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [seam, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vecMul, dotProduct]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [prod_site, Finset.prod_mul_distrib, mul_assoc, mul_left_comm]
  rfl

lemma output_gauge (h : s.Gauge K) (g : s.Gates K) (t : s.Stops K) :
    s.output (s.gauge h g) t = s.output g (pullStops h t) := by
  funext e
  rw [output_eq, output_eq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => congrArg₂ (· * ·) ?_ rfl
  let v i := outerStop (pullStops h t) e i ᵥ* block g m i
  have ev (i) : outerStop t e i ᵥ* block (s.gauge h g) m i = v i ᵥ* s.right h i := by
    rw [block_gauge, ← vecMul_vecMul, ← vecMul_vecMul]
    rfl
  have eqd (w : Bool → s.Mid → K) : ∑ k, ∏ i, w i k = w false ⬝ᵥ w true := by
    rw [dotProduct_comm]
    simp [dotProduct]
  simp_rw [ev]
  change _ = ∑ k, ∏ i, v i k
  rw [eqd, eqd, right, right, vecMul_transpose, dotProduct_mulVec, vecMul_vecMul,
    h.inner.val_inv, vecMul_one]

private lemma gauge_cancel (h : s.Gauge K) (g : s.Gates K) :
    s.gauge h.rev (s.gauge h g) = g := by
  funext i
  have er : s.right h i * s.right h.rev i = 1 := by
    cases i
    · exact h.inner.val_inv
    · rw [right, right, ← transpose_mul]
      exact (congrArg Matrix.transpose h.inner.val_inv).trans transpose_one
  rw [gauge, gauge, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    show (h.rev.outer i).val * (h.outer i).val = 1 from (h.outer i).inv_val,
    Matrix.one_mul, one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc,
    ← mul_kronecker_mul, er, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]

private lemma gauge_add (h : s.Gauge K) (g g' : s.Gates K) :
    s.gauge h (g + g') = s.gauge h g + s.gauge h g' := by
  funext i
  simp [gauge, Matrix.mul_add, Matrix.add_mul]

private lemma gauge_smul (h : s.Gauge K) (u : K) (g : s.Gates K) :
    s.gauge h (u • g) = u • s.gauge h g := by
  funext i
  simp [gauge]

private def pull (h : Bool → s.Gauge K) (z : s.Raw → K) : s.Raw → K :=
  pack (fun c => s.gauge (h c).rev (rawG z c)) (fun c => pullStops (h c) (rawT z c))

private lemma produce_pull (h : Bool → s.Gauge K) (z : s.Raw → K) :
    produce (pull h z) = produce z := by
  funext e
  rw [pull, produce_pack, produce]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← output_gauge, show s.gauge (h c) (s.gauge (h c).rev (rawG z c)) = rawG z c
    from gauge_cancel (h c).rev _]

set_option backward.isDefEq.respectTransparency false in
private lemma pullStops_line (h : s.Gauge K) (t t' : s.Stops K) (u : K) :
    pullStops h (t + u • t') = pullStops h t + u • pullStops h t' := by
  funext x a
  cases x with
  | rail i | hub => rfl
  | chord i => simp [pullStops, add_vecMul, smul_vecMul]

private lemma pull_line (h : Bool → s.Gauge K) (z b : s.Raw → K) (u : K) :
    pull h (z + u • b) = pull h z + u • pull h b := by
  unfold pull
  have eg (c) : rawG (z + u • b) c = rawG z c + u • rawG b c := rfl
  have et (c) : rawT (z + u • b) c = rawT z c + u • rawT b c := rfl
  simp only [eg, et, gauge_add, gauge_smul, pullStops_line]
  funext ⟨_,i⟩
  cases i <;> rfl

end

/-! ## Rank errors -/

open MatrixApprox
variable {n : ℕ} {θ θ' r r' : ℝ} [Field K] [Field L]

section
variable {g g' : s.Gates K}

lemma Cost.mono (h : s.Cost r g) (hnm : 0 ≤ s.N * s.M) (hle : r ≤ r') :
    s.Cost r' g := fun i => (h i).trans (mul_le_mul_of_nonneg_right hle hnm)

lemma Cost.add (h : s.Cost r g) (h' : s.Cost r' g') : s.Cost (r+r') (g+g') := by
  intro i
  rw [add_mul]
  exact LowRank.add (h i) (h' i)

lemma Cost.gauge (h : s.Cost r g) (k : s.Gauge K) : s.Cost r (s.gauge k g) :=
  fun i => (LowRank.mul_left (h i) _).mul_right _

lemma Cost.map (h : s.Cost r g) (φ : K →+* L) : s.Cost r (gmap φ g) :=
  fun i => LowRank.map (h i) φ

end

structure Factor (s : Shape p) (i : Bool) (R : Type) where
  k : ℕ
  a : Matrix (s.Row i) (Fin k) R
  b : Matrix (Fin k) (s.Col i) R

namespace Factor
variable {i : Bool}

def map (φ : R → S) (F : s.Factor i R) : s.Factor i S :=
  ⟨F.k,F.a.map φ,F.b.map φ⟩

def val [Semiring R] (F : s.Factor i R) : Matrix (s.Row i) (s.Col i) R :=
  F.a * F.b

lemma map_val [Semiring R] [Semiring S] (φ : R →+* S) (F : s.Factor i R) :
    F.val.map φ = (F.map φ).val := Matrix.map_mul

lemma rank (F : s.Factor i K) : F.val.rank ≤ F.k := by
  exact (Matrix.rank_mul_le_left ..).trans (by simpa using F.a.rank_le_card_width)

lemma of_rank (A : Matrix (s.Row i) (s.Col i) K) :
    ∃ F : s.Factor i K, F.val = A ∧ F.k = A.rank := by
  obtain ⟨X,Y,h⟩ := factor_rank A
  exact ⟨⟨_,X,Y⟩,h,rfl⟩

end Factor

def error [Semiring R] (F : ∀ i, s.Factor i R) : s.Gates R := fun i => (F i).val

lemma gmap_error [Semiring R] [Semiring S] (φ : R →+* S) (F : ∀ i, s.Factor i R) :
    gmap φ (error F) = error (fun i => (F i).map φ) :=
  funext fun i => (F i).map_val φ

lemma cost_error (F : ∀ i, s.Factor i K)
    (h : ∀ i, (F i).k ≤ r * (s.N * s.M)) : s.Cost r (error F) :=
  fun i => le_trans (Nat.cast_le.mpr (F i).rank) (h i)

/-! ## Loss -/

abbrev Probe (s : Shape p) (n : ℕ) := (Fin n → s.Raw) → ℤ

def Loss (f : s.Probe n) (θ r : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∀ c : Bool → s.Gates K, (∀ j, s.Cost r (c j)) →
    ∀ t, Vanish f θ (pack (fun j => g j + c j) t)

def Invariant (f : s.Probe n) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (x y : s.Raw → K),
    produce x = produce y → splitDot f 0 x 0 = splitDot f 0 y 0

variable {f : s.Probe n} {g : Bool → s.Gates K}

lemma Loss.mono (h : Loss f θ r g) (hnm : 0 ≤ s.N * s.M) (hr : r' ≤ r) :
    Loss f θ r' g := fun _ hc => h _ (fun j => (hc j).mono hnm hr)

lemma Loss.add (h : Loss f θ (r+r') g) {g' : Bool → s.Gates K}
    (hc : ∀ j, s.Cost r' (g' j)) :
    Loss f θ r (fun j => g j + g' j) := by
  intro c hr
  rw [add_comm r] at h
  simpa only [add_assoc] using h (fun j => g' j + c j) (fun j => (hc j).add (hr j))

open Polynomial in
lemma Loss.gauge [CharZero K] (h : Loss f θ r g) (hf : Invariant f) (k : Bool → s.Gauge K) :
    Loss f θ r (fun j => s.gauge (k j) (g j)) := by
  intro c hr t
  apply Vanish.pull _ (pull k) (fun z => hf _ _ (produce_pull k z).symm) (θ := θ) _ _ le_rfl
  · intro z
    simp only [pull, show ∀ g t, rawG (s := s) (R := K) (pack g t) = g from fun _ _ => rfl,
      gauge_add, gauge_cancel]
    exact h _ (fun j => (hr j).gauge _) _ _

  · intro b
    generalize pack _ _ = z
    refine ⟨fun i => C (pull k z i) + X * C (pull k b i), ?_⟩
    intro u
    rw [pull_line]
    funext
    simp
    exact mul_comm _ _

/-! ## Field extension and grid testing -/

lemma map_pack_error [Semiring R] [Semiring S] (φ : R →+* S) (g : Bool → s.Gates R)
    (F : Bool → ∀ i, s.Factor i T) (t : Bool → s.Stops T) (x : T → R) :
    φ ∘ pack (fun j => g j + error (fun i => (F j i).map x)) (tmap x ∘ t) =
      pack (fun j => gmap φ (g j) + error (fun i => (F j i).map (φ ∘ x))) (tmap (φ ∘ x) ∘ t) := by
  rw [map_pack]
  simp only [Function.comp_def, gmap_add, gmap_error]
  rfl

open MvPolynomial

lemma Loss.of_grid (φ : K →+* L) {U : Set K} (hU : U.Infinite)
    (h : ∀ (F : Bool → ∀ i, s.Factor i L),
      (∀ j i, (F j i).k ≤ Fintype.card (s.Col i)) →
      (∀ j i, (F j i).k ≤ r * (s.N * s.M)) →
      ∀ (t : Bool → s.Stops L) (b : s.Raw → L) (x : L → K), (∀ a, x a ∈ U) →
        PairVanishes f θ
          (pack (fun j => g j + error (fun i => (F j i).map x)) (tmap x ∘ t)) (x ∘ b)) :
    Loss f θ r (fun j => gmap φ (g j)) := by
  intro c hc t b
  choose F hval hk using fun j i => Factor.of_rank (c j i)
  specialize h F (fun j i => by rw [hk]; exact Matrix.rank_le_card_width _)
    (fun j i => by rw [hk]; exact hc j i) t b
  have hv : PairVanishes f θ
      (pack (fun j => gmap C (g j) + error (fun i => (F j i).map X)) (tmap X ∘ t)) (X ∘ b) := by
    apply PairVanishes.of_grid _ (fun _ => hU)
    intro x hx
    have eg (j) : gmap (eval x) (gmap C (g j)) = g j := by ext; simp [gmap]
    rw [map_pack_error, ← Function.comp_assoc, show eval x ∘ X = x by ext; simp]
    simp_rw [eg]
    exact h x hx
  have hv' := hv.map (eval₂Hom φ id)
  have eg (j) : gmap (eval₂Hom φ (id : L → L)) (gmap C (g j)) = gmap φ (g j) := by
    ext; simp [gmap]
  have ee (j) : error (fun i => (F j i).map id) = c j := funext (hval j)
  rw [map_pack_error, ← Function.comp_assoc,
    show eval₂Hom φ (id : L → L) ∘ X = id by ext; simp] at hv'
  simp_rw [eg,ee] at hv'
  exact hv'

lemma Loss.map [Infinite K] (h : Loss f θ r g) (φ : K →+* L) :
    Loss f θ r (fun j => gmap φ (g j)) := by
  apply Loss.of_grid _ Set.infinite_univ
  intro F _ hk t b x _
  exact h _ (fun j => cost_error _ (hk j)) _ _

lemma Loss.of_map (φ : K →+* L) (h : Loss f θ r (fun j => gmap φ (g j))) :
    Loss f θ r g := by
  intro c hc t b
  apply (PairVanishes.map_iff φ φ.injective).mp
  rw [map_pack]
  simp only [Function.comp_def, gmap_add]
  exact h _ (fun j => (hc j).map φ) _ _

/-! ## Interpolation -/

variable (F : s.Family K)

/-- Integral parameters. -/
def Family.test (x : Bool → F.Param → ℤ) (j : Bool) : s.Gates K :=
  F.specialize (RingHom.id K) (fun a => (x j a : K))

lemma Family.gmap_test (φ : K →+* L) (x : Bool → F.Param → ℤ) (j) :
    gmap φ (F.test x j) = F.specialize φ (fun a => (x j a : L)) := by
  ext
  simp only [gmap, test, specialize, Matrix.map_apply, map_eval₂Hom, map_intCast,
    RingHom.comp_id]

lemma Family.interpolate [CharZero K] [CharZero L] {d W : ℕ}
    (hd : F.Degree d) (hW : 0 < W) (hθ : θ + 2*d/W ≤ θ')
    (h : ∀ x : Bool → F.Param → ℤ, (∀ j a, |x j a| ≤ W) → Loss f θ' r (F.test x))
    (φ : K →+* L) (x : Bool → F.Param → L) :
    Loss f θ r (fun j => F.specialize φ (x j)) := by
  intro c hc t
  let g (j : Bool) := gmap (map φ ∘ rename (Prod.mk j)) F.gates
  let z := pack (fun j => g j + gmap C (c j)) (tmap C ∘ t)
  have ev (u) : eval u ∘ z = pack (fun j => F.specialize φ (u ∘ Prod.mk j) + c j) t := by
    dsimp only [z]
    rw [map_pack]
    congr 1
    · ext
      simp [g, gmap, eval_map, eval₂_rename, specialize]
    · ext
      simp [tmap]
  suffices Vanish f θ (eval (Function.uncurry x) ∘ z) by
    rw [ev] at this
    exact this
  apply Vanish.box (d := d) _ hW
  · intro u hu
    let v := Function.curry u
    have hl := (h v (fun j a => hu (j,a))).map φ
    simp_rw [F.gmap_test] at hl
    rw [ev]
    exact (hl c hc t).mono hθ
  · rintro ⟨j, ⟨i,a,b⟩ | ⟨i,a,b⟩⟩
    · simp only [z, pack, g, gmap, Pi.add_apply, Matrix.add_apply, Matrix.map_apply,
        Function.comp_apply]
      refine (totalDegree_add ..).trans (max_le ?_ (by simp))
      apply le_trans _ ((totalDegree_rename_le (Prod.mk j) _).trans (hd i a b))
      unfold totalDegree
      exact Finset.sup_mono (support_map_subset ..)
    · simp [z, pack, tmap]

/-! ## Sufficient probe hypothesis -/

def Productive (z : s.Raw → ℂ) : Prop :=
  4 * ∑ e, ‖s.Y e - produce z e‖ ^ 2 ≤ ∑ e, ‖s.Y e‖ ^ 2

structure ProbeOK (m : ℕ) (f : s.Probe n) : Prop where
  positive : 0 < n
  height : ∀ i, |(f i : ℝ)| ≤ Real.exp ((p.R^5 * m) * n)
  invariant : Invariant f
  terminal : ∀ {K : Type} [Field K] [CharZero K] (g : Bool → s.Gates K),
    (∀ j, s.Terminal (g j)) → Loss f (1 / p.R^2) p.s g

def Core (s : Shape p) (m : ℕ) : Prop :=
  ∀ z : s.Raw → ℂ, Productive z →
    ∃ (n : ℕ) (f : s.Probe n), ProbeOK m f ∧ splitDot f 0 z 0 ≠ 0

end Shape
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
