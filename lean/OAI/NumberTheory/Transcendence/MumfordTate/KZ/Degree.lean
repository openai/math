module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DegreeDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates

/-!
# A degree filtration on periods

From genericity, evaluating a polynomial at the comparison matrix uniquely determines
its values over the entire torsor. Comparing different presentations by passing to a
sum lets us define a degree filtration on actual numbers. Specifically, `cost geo d`
consists of the numbers admitting a presentation of degree ≤ d as in `Bound` (and
then any presentation on any system in geo has the same degree bound).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Degree

open Set Filter Topology


open Groups Matrix

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {X : HSys m} {Y : HSys n} {geo : HPred}


/-- Closure under tensor constructions. -/
class Closed (geo : HPred) : Prop where
  tensor : RSys.Pred.TensorClosed geo

lemma Closed.sum [Closed geo] (hX : geo X) (hY : geo Y) : geo (X.sum Y) :=
  (Closed.tensor (geo := geo)).sum hX hY

/-- Archimedean comparison input. -/
class Comparison (geo : HPred) : Prop where
  at_sys {m : Type} [DecidableEq m] [Fintype m] {X : HSys m} (hX : geo X) :
    X.Generic ∧ X.group = X.mt id ∧ X.IsMHS id

variable (X) in
lemma regular_read (p : Poly m) : Regular (fun g => read X g p) :=
  (regular_glEntries.mv_aeval p).comp (regular_id.mul regular_const)

private def readMat (p : Poly m) (x : GL m ℂ) : ℂ :=
  MvPolynomial.aeval (glEntries x⁻¹) p

private lemma readMat_twist {σ : GalC} (hσ : Fixes σ qbar) (p : Poly m) (x : GL m ℂ) :
    readMat p (twist σ x) = σ (readMat p x) := by
  rw [readMat, ← twist_inv, twist_gl_eq_map]
  exact aeval_glEntries_map hσ.algEquiv.toAlgHom _ _

private lemma readMatP (p : Poly m) : readMat p X.P = read X 1 p := by
  simp [readMat, read]

lemma Comparison.eq [Comparison geo] (hX : geo X) {p q : Poly m}
    (h : read X 1 p = read X 1 q) {g} (hg : g ∈ X.mt id) :
    read X g p = read X g q := by
  have : X.P * g⁻¹ ∈ zClosureOver qbar {X.P} := by
    rw [(Comparison.at_sys hX).1, RSys.P_mul_mem_torsor]
    exact X.group.inv_mem (X.mt_le_group _ hg)
  have reg (p : Poly m) : Regular (readMat p) :=
    (regular_glEntries.mv_aeval p).comp regular_id.inv
  have : readMat p (X.P * g⁻¹) = readMat q (X.P * g⁻¹) := by
    unfold zClosureOver at this
    refine (reg p).eqOn_zClosure (reg q) ?_ this
    intro x hx
    simp only [mem_iUnion, image_singleton, mem_singleton_iff] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    rw [readMat_twist hσ, readMat_twist hσ, readMatP, readMatP, h]
  simpa [readMat, read] using this

lemma Comparison.rational [Comparison geo] (hX : geo X) {p : Poly m}
    (hc : ∀ g ∈ X.mt id, read X g p = read X 1 p) :
    IsRationalPoint qbar (read X 1 p) := by
  intro σ hσ
  rw [← readMatP]
  change σ _ = _
  rw [← readMat_twist hσ, readMatP]
  rw [← hc (X.jump σ)⁻¹]
  · simp [readMat, read, RSys.jump, mul_assoc]
  rw [← (Comparison.at_sys hX).2.1]
  exact inv_mem (X.jump_mem_group hσ)

lemma nu_mem (X : HSys m) (σ : GalC) (t) : nu X σ t ∈ X.mt id :=
  X.definedOver_mt id σ (.rat σ) (X.T_mem_mt id _)

lemma nu_one (hX : X.IsMHS id) (σ : GalC) : nu X σ 1 = 1 := by
  obtain ⟨M, hM⟩ := hX
  rw [nu, twist_one, show X.T (1, 1) = M.action 1 from hM.act _, map_one, twist_one]

lemma nu_sum (X : HSys m) (Y : HSys n) (σ : GalC) (t) :
    nu (X.sum Y) σ t = glSum (nu X σ t, nu Y σ t) := by
  simp [nu, twist_glSum]

namespace HasDegree

variable {f f' : ℂˣ → ℂ} {d d' : ℕ}

lemma mono (hle : d ≤ d') (h : HasDegree f d) : HasDegree f d' := by
  obtain ⟨p, h₁, h₂⟩ := h
  exact ⟨p, h₁.trans hle, h₂⟩

lemma congr (e : ∀ t, f t = f' t) (h : HasDegree f d) : HasDegree f' d :=
  funext e ▸ h

lemma const (z : ℂ) (d) : HasDegree (fun _ => z) d :=
  ⟨Polynomial.C z, by simp, by simp⟩

lemma add (h : HasDegree f d) (h' : HasDegree f' d) :
    HasDegree (fun t => f t + f' t) d := by
  obtain ⟨p, h₁, h₂⟩ := h
  obtain ⟨q, h₃, h₄⟩ := h'
  exact ⟨p+q, (Polynomial.natDegree_add_le ..).trans (max_le h₁ h₃), by simp [h₂, h₄]⟩

lemma mul (h : HasDegree f d) (h' : HasDegree f' d') :
    HasDegree (fun t => f t * f' t) (d+d') := by
  obtain ⟨p, h₁, h₂⟩ := h
  obtain ⟨q, h₃, h₄⟩ := h'
  exact ⟨p*q, Polynomial.natDegree_mul_le.trans (add_le_add h₁ h₃), by simp [h₂, h₄]⟩

lemma twist_comp (σ : GalC) (h : HasDegree f d) :
    HasDegree (fun t => σ (f (twist σ.symm t))) d := by
  obtain ⟨p, h₁, h₂⟩ := h
  refine ⟨p.map σ.toRingHom, Polynomial.natDegree_map_le.trans h₁, fun t => ?_⟩
  simp only [← h₂]
  convert Polynomial.eval_map_apply (p := p) σ.toRingHom (twist σ.symm t : ℂ) using 2
  · exact (σ.apply_symm_apply _).symm
  · rfl

end HasDegree

lemma hodge_degree {d : ℕ} (lo : X.F id 0 = ⊤) (hi : X.F id (d+1) = ⊥)
    (g : Matrix m m ℂ) (v : m → ℂ) (i : m) :
    HasDegree (fun t => (g *ᵥ ((X.T (t, 1)).val *ᵥ v)) i) d := by
  have hv : v ∈ X.F id 0 := lo.symm ▸ Submodule.mem_top
  let P (v) := HasDegree (fun t => (g *ᵥ ((X.T (t, 1)).val *ᵥ v)) i) d
  have zero : P 0 := by simpa [P] using HasDegree.const 0 d
  have add : ∀ v w, P v → P w → P (v+w) := by
    intro v w h h'
    simpa [P, mulVec_add] using HasDegree.add h h'
  refine Submodule.iSup_induction (motive := P) _ hv (fun j _ h =>
    Submodule.iSup_induction (motive := P) _ h (fun hj v hv => ?_) zero add) zero add
  by_cases high : (d:ℤ) + 1 ≤ j.1
  · have le := (X.hodgePiece_le_F id j).trans (X.anti_F id high)
    rw [hi] at le
    have : v=0 := le hv
    exact this.symm ▸ zero

  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hj
  refine ⟨Polynomial.X^k * Polynomial.C ((g *ᵥ v) i), ?_, fun t => ?_⟩
  · apply Polynomial.natDegree_mul_le.trans
    simp
    omega
  · have e := RSys.mem_hodgePiece.mp hv (t, 1)
    simp only [id_eq, hodgeChar_apply, hk] at e
    simp [e, mulVec_smul]
    rw [mul_comm]

lemma hodge_sandwich {d : ℕ} (lo : X.F id 0 = ⊤) (hi : X.F id (d+1) = ⊥)
    (g h : GL m ℂ) (i j : m) :
    HasDegree (fun t => (g * X.T (t, 1) * h).val i j) d := by
  refine (hodge_degree lo hi g.val (h.val.col j) i).congr (fun t => ?_)
  rw [mulVec_mulVec]
  rfl

/-- Each matrix entry has bounded degree. -/
lemma Bound.entry {d : ℕ} (lo : X.F id 0 = ⊤) (hi : X.F id (d+1) = ⊥) (i j : m) :
    Bound X d (MvPolynomial.X (false, i, j)) := by
  intro g _ h _ σ
  refine ((hodge_sandwich lo hi (twist σ.symm g) (twist σ.symm (h*X.P⁻¹)) i j).twist_comp σ).congr ?_
  intro t
  change (twist σ (twist σ.symm g * X.T (twist σ.symm t, 1) * twist σ.symm (h * X.P⁻¹))).val i j = _
  simp [twist_mul, read, nu, mul_assoc]

variable {d d' : ℕ} {p p' : Poly m}

lemma Bound.mono (hle : d ≤ d') (h : Bound X d p) : Bound X d' p :=
  fun _ hg _ hh σ => (h _ hg _ hh σ).mono hle

lemma Bound.C (X : HSys m) (d) (a : qbar) : Bound X d (.C a) := by
  intro g _ h _ σ
  simp [read, HasDegree.const]

lemma Bound.add (h : Bound X d p) (h' : Bound X d p') :
    Bound X d (p+p') := by
  intro g hg h₁ hh σ
  simp_rw [map_add]
  exact (h _ hg _ hh σ).add (h' _ hg _ hh σ)

lemma Bound.mul (h : Bound X d p) (h' : Bound X d' p') :
    Bound X (d+d') (p*p') := by
  intro g hg h₁ hh σ
  simp_rw [map_mul]
  exact (h _ hg _ hh σ).mul (h' _ hg _ hh σ)

lemma Bound.congr [Comparison geo] (hX : geo X) (e : read X 1 p = read X 1 p')
    (h : Bound X d p) : Bound X d p' :=
  fun _ hg _ hh σ => (h _ hg _ hh σ).congr fun t =>
    Comparison.eq hX e (mul_mem (mul_mem hg (nu_mem X σ t)) hh)

/-! ## Functoriality in the system -/

/-- Pull back a polynomial on the left summand to the sum. -/
def left (p : Poly m) : Poly (m ⊕ n) :=
  MvPolynomial.rename (fun (b, i, j) => (b, .inl i, .inl j)) p

def right (p : Poly n) : Poly (m ⊕ n) :=
  MvPolynomial.rename (fun (b, i, j) => (b, .inr i, .inr j)) p

variable (X Y)
lemma read_left (g : GL m ℂ) (h : GL n ℂ) (p : Poly m) :
    read (X.sum Y) (glSum (g, h)) (left p) = read X g p := by
  rw [read, left, RSys.sum_P, ← map_inv, ← map_mul, MvPolynomial.aeval_rename, read]
  congr 2
  funext ⟨b, i, j⟩; cases b <;> rfl

lemma read_right (g : GL m ℂ) (h : GL n ℂ) (p : Poly n) :
    read (X.sum Y) (glSum (g, h)) (right p) = read Y h p := by
  rw [read, right, RSys.sum_P, ← map_inv, ← map_mul, MvPolynomial.aeval_rename, read]
  congr 2
  funext ⟨b, i, j⟩; cases b <;> rfl

@[simp] lemma read_left_one (p : Poly m) : read (X.sum Y) 1 (left p) = read X 1 p := by
  rw [← map_one glSum]
  exact read_left X Y 1 1 p

@[simp] lemma read_right_one (p : Poly n) : read (X.sum Y) 1 (right p) = read Y 1 p := by
  rw [← map_one glSum]
  exact read_right X Y 1 1 p

lemma sum_mt {g} (hg : g ∈ (X.sum Y).mt id) :
    ∃ a ∈ X.mt id, ∃ b ∈ Y.mt id, glSum (a, b) = g := by
  rw [RSys.mt, RSys.restrict_sum, RSys.mem_group_sum] at hg
  obtain ⟨⟨a, b⟩, hab, e⟩ := hg
  obtain ⟨ha, hb⟩ := RSys.joint_le _ _ hab
  exact ⟨a, ha, b, hb, e⟩

variable {X Y}
lemma Bound.left (h : Bound X d p) (Y : HSys n) : Bound (X.sum Y) d (left p) := by
  intro g hg g' hg' σ
  obtain ⟨a, ha, b, _, rfl⟩ := sum_mt X Y hg
  obtain ⟨a', ha', b', _, rfl⟩ := sum_mt X Y hg'
  refine (h _ ha _ ha' σ).congr (fun t => ?_)
  rw [nu_sum, ← map_mul, ← map_mul]
  exact (read_left _ _ _ _ _).symm

lemma Bound.right {q : Poly n} (h : Bound Y d q) (X : HSys m) :
    Bound (X.sum Y) d (right q) := by
  intro g hg g' hg' σ
  obtain ⟨a, _, b, hb, rfl⟩ := sum_mt X Y hg
  obtain ⟨a', _, b', hb', rfl⟩ := sum_mt X Y hg'
  refine (h _ hb _ hb' σ).congr (fun t => ?_)
  rw [nu_sum, ← map_mul, ← map_mul]
  exact (read_right _ _ _ _ _).symm

lemma Bound.of_left (h : Bound (X.sum Y) d (Degree.left p)) : Bound X d p := by
  have lift g (hg : g ∈ X.mt id) :
      ∃ b : GL n ℂ, glSum (g, b) ∈ (X.sum Y).mt id := by
    simp_rw [RSys.mt, RSys.restrict_sum, ← RSys.mem_joint]
    exact (RSys.mem_group_iff_joint_left _ _).mp hg
  intro g hg g' hg' σ
  obtain ⟨b, hb⟩ := lift _ hg
  obtain ⟨b', hb'⟩ := lift _ hg'
  refine (h _ hb _ hb' σ).congr (fun t => ?_)
  rw [nu_sum, ← map_mul, ← map_mul]
  exact read_left _ _ _ _ _

/-! ## Cost on numbers -/

def cost (geo : HPred) [Closed geo] (d : ℕ) : Submodule qbar ℂ where
  carrier := {z | ∃ (m : FI) (X : HSys m) (_ : geo X) (p : Poly m),
    Bound X d p ∧ read X 1 p = z}
  zero_mem' := ⟨.of Unit, _, (Closed.tensor (geo := geo)).unit, _,
    Bound.C _ _ 0, by simp [read]⟩

  add_mem' := by
    rintro _ _ ⟨m, X, hX, p, hp, rfl⟩ ⟨n, Y, hY, q, hq, rfl⟩
    exact ⟨.of (m⊕n), _, Closed.sum hX hY, _, (hp.left _).add (hq.right _),
      by simp⟩
  smul_mem' := by
    rintro c _ ⟨m, X, hX, p, hp, rfl⟩
    refine ⟨m, X, hX, p * .C c, hp.mul (Bound.C _ 0 _), ?_⟩
    simp [read, Algebra.smul_def, mul_comm]

variable [Closed geo]

lemma cost_mono : Monotone (cost geo) := by
  rintro d d' h _ ⟨m, X, hX, p, hp, rfl⟩
  exact ⟨m, X, hX, p, hp.mono h, rfl⟩

lemma mem_cost (hX : geo X) (hp : Bound X d p) : read X 1 p ∈ cost geo d :=
  ⟨.of m, X, hX, p, hp, rfl⟩

lemma mul_cost {z w : ℂ} (hz : z ∈ cost geo d) (hw : w ∈ cost geo d') :
    z*w ∈ cost geo (d+d') := by
  obtain ⟨m, X, hX, p, hp, rfl⟩ := hz
  obtain ⟨n, Y, hY, q, hq, rfl⟩ := hw
  simpa using mem_cost (Closed.sum hX hY) ((hp.left _).mul (hq.right _))

lemma alg_mem_cost (c : qbar) : (c : ℂ) ∈ cost geo d := by
  simpa [read] using mem_cost (Closed.tensor (geo := geo)).unit (Bound.C _ d c)

lemma bound_of_cost [Comparison geo] (hX : geo X) (h : read X 1 p ∈ cost geo d) :
    Bound X d p := by
  obtain ⟨n, Y, hY, q, hq, e⟩ := h
  exact ((hq.right X).congr (Closed.sum hX hY) (p':=left p) (by simp [e])).of_left

lemma entry_mem_cost (hX : geo X) (lo : X.F id 0 = ⊤) (hi : X.F id (d+1) = ⊥)
    (i j : m) : (X.P⁻¹).val i j ∈ cost geo d := by
  simpa [read] using mem_cost hX (Bound.entry lo hi i j)

/-- Geometric coverage input for KZ. -/
class Capture (geo : HPred) [Closed geo] : Prop where
  integral {d : ℕ} {x : ℝ} : IsRealPeriodIn d x → (x:ℂ) ∈ cost geo d

variable [Capture geo]

lemma integralSpan_le : integralSpan d ≤ cost geo d := by
  rw [integralSpan, Submodule.span_le]
  rintro _ ⟨x, ⟨n, hn, hx⟩, rfl⟩
  exact cost_mono hn (Capture.integral hx)

lemma exists_cost {z : ℂ} (hz : z ∈ periodRing) :
    ∃ d, z ∈ cost geo d := by
  unfold periodRing at hz
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨x, ⟨n, hx⟩, rfl⟩ := h
    exact ⟨n, Capture.integral hx⟩
  | algebraMap a => exact ⟨0, alg_mem_cost a⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hx⟩ := hx
    obtain ⟨e, hy⟩ := hy
    exact ⟨max d e, add_mem (cost_mono (le_max_left ..) hx) (cost_mono (le_max_right ..) hy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact ⟨_, mul_cost hx hy⟩

theorem result [Comparison geo] : Result geo where
  generic hX _ _ e _ hg := Comparison.eq hX e hg
  represented z hz := by
    obtain ⟨d, m, X, hX, p, _, e⟩ := exists_cost (geo := geo) hz
    exact ⟨m, X, hX, p, e⟩
  bound hX _ _ h := bound_of_cost hX (integralSpan_le h)

end OAI.NumberTheory.Transcendence.KZ.Degree
