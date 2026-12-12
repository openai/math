module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectCore
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open Matrix Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {ι : Type} {m : ValuedScale ι}

abbrev ax (M E S : Safe m) := (M ◇ E) ◇ S

abbrev page (M E S : Safe m) := ax M E S ◇ (E ◇ S)

variable {M E S : Safe m}

/-- The rectangle gate. -/
def gate (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i)) (side : Bool) :
    page M E S ⇝ page M E S :=
  AdmissibleGate.perm (X := page M E S) (Y := page M E S) (fun _ => pre side) ⨟
    ((u ⨷ idG) ⨟ AdmissibleGate.perm (fun i => post (g i) side))

section

variable (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))

lemma gate_mat (side : Bool) (i : ι) {v : GL (Ax (M i) (E i) (S i)) ℂ}
    (h : u.mat i = v.val) :
    (gate u g side).mat i = (op v (g i) side).val := by
  simp only [gate, AdmissibleGate.mat_seq, h]
  rfl

lemma gate_perm (p : ∀ i, Perm (ax M E S i)) (side : Bool) :
    gate (.perm p) g side = .perm (fun i => opPerm (p i) (g i) side) := by
  apply AdmissibleGate.ext
  funext i
  rw [gate_mat _ _ _ _ (v := pm ℂ (p i)) rfl, op_perm]
  rfl

lemma gate_false : gate u g false = u ⨷ idG := by
  apply AdmissibleGate.ext
  funext i
  simp [gate, post, pre]

lemma gate_true : gate u g true =
    AdmissibleGate.perm (X := page M E S) (Y := page M E S) (fun _ => swap) ⨟
    (u ⨷ idG) ⨟ AdmissibleGate.perm (X := page M E S) (Y := page M E S) (fun _ => swap) ⨟
    AdmissibleGate.perm (fun i => translate (g i)) := by
  apply AdmissibleGate.ext
  funext i
  simp [gate, pre, post, pmat_mul_perm]

end

section States

variable {X : Safe m → Type*} [Wires X]

/-- State on one copy. -/
def operand (bm : X M) (x : X E) (s : X S) : X (ax M E S) :=
  (bm ⊠ x) ⊠ s

/-- One-copy distance. -/
def shift [Dist (X (ax M E S))] (u : ax M E S ⇝ ax M E S)
    (bm : X M) (x : X E) (s : X S) : ℝ :=
  dist (operand bm x s) (run u (operand bm x s))

/-- State for the given side of the rectangle distance.
`xh`, `xj`: external readings at heights `H`, `J` respectively. -/
def input (bm : X M) (x xh xj : X E) (s : X S) (side : Bool) : X (page M E S) :=
  operand bm (cond side xh x) s ⊠ cond side x xj ⊠ s

def output (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (bm : X M) (x xh xj : X E) (s : X S) (side : Bool) : X (page M E S) :=
  run (gate u g side) (input bm x xh xj s side)

/-- Rectangle distance (two copies). -/
def distance [Dist (X (page M E S))]
    (u : ax M E S ⇝ ax M E S) (g : ∀ i, Perm (M i))
    (bm : X M) (x xh xj : X E) (s : X S) : ℝ :=
  dist (output u g bm x xh xj s false) (output u g bm x xh xj s true)

end States

/-! ## Distance estimates syntax -/

open Real Filter Topology

/-- Error function for an approximate rectangle comparison. -/
def blur (a ε : ℝ) : ℝ :=
  3 * √(4 * a * ε + 4 * ε ^ 2 + 2 * a * √(12 * a * ε + 8 * ε ^ 2))

lemma blur_nonneg (a ε : ℝ) : 0 ≤ blur a ε := by unfold blur; positivity

lemma blur_zero (a : ℝ) : blur a 0 = 0 := by simp [blur]

lemma rsqrt_mul {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    √(r ^ 2 * x) = r * √x := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hr]

lemma blur_mul {r : ℝ} (hr : 0 ≤ r) (a ε : ℝ) :
    blur (r * a) (r * ε) = r * blur a ε := by
  unfold blur
  rw [show 12 * (r * a) * (r * ε) + 8 * (r * ε)^2 =
        r ^ 2 * (12 * a * ε + 8 * ε ^ 2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hr,
      mul_left_comm r 3]
  conv_rhs => rw [← rsqrt_mul hr]
  congr 2
  ring

lemma tendsto_blur {α : Type*} {l : Filter α} {a ε : α → ℝ} {a₀ ε₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (he : Tendsto ε l (𝓝 ε₀)) :
    Tendsto (fun i => blur (a i) (ε i)) l (𝓝 (blur a₀ ε₀)) := by
  have : Continuous (fun x : ℝ × ℝ => blur x.1 x.2) := by unfold blur; fun_prop
  exact this.continuousAt.tendsto.comp (ha.prodMk_nhds he)

lemma tendsto_blur_zero {α : Type*} {l : Filter α} {a ε : α → ℝ} {a₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => blur (a i) (ε i)) l (𝓝 0) := by
  simpa only [blur_zero] using tendsto_blur ha he

/-- Rectangle estimate, possibly with error. -/
structure Focus (H J a D δ d : ℝ) : Prop where
  lower : √((H ^ 2 + J ^ 2) * a ^ 2 + D ^ 2) ≤ d + δ
  upper : d ≤ δ + √(H ^ 2 * a ^ 2 + H / (H - 1) * (J ^ 2 * a ^ 2 + J / (J - 1) * D ^ 2))

namespace Focus

variable {H J a D δ d : ℝ}

lemma mul {r : ℝ} (h : Focus H J a D δ d) (hr : 0 ≤ r) :
    Focus H J (r * a) (r * D) (r * δ) (r * d) := by
  constructor
  · rw [← mul_add]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h.lower hr)
    rw [← rsqrt_mul hr]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_left h.upper hr).trans_eq ?_
    rw [mul_add, ← rsqrt_mul hr]
    congr 2
    ring

lemma div {r : ℝ} (h : Focus H J a D δ d) (hr : 0 ≤ r) :
    Focus H J (a / r) (D / r) (δ / r) (d / r) := by
  simpa [div_eq_inv_mul] using h.mul (inv_nonneg.mpr hr)

lemma tendsto {α : Type*} {l : Filter α} [l.NeBot] {b L ε f : α → ℝ}
    (h : ∀ᶠ i in l, Focus H J (b i) (L i) (ε i) (f i))
    (ha : Tendsto b l (𝓝 a)) (hD : Tendsto L l (𝓝 D)) (he : Tendsto ε l (𝓝 δ))
    (hd : Tendsto f l (𝓝 d)) : Focus H J a D δ d :=
  ⟨le_of_tendsto_of_tendsto
    (((ha.pow 2).const_mul _).add (hD.pow 2)).sqrt (hd.add he) (h.mono fun _ => lower),
   le_of_tendsto_of_tendsto hd (he.add (((ha.pow 2).const_mul _).add
    ((((ha.pow 2).const_mul _).add ((hD.pow 2).const_mul _)).const_mul _)).sqrt)
    (h.mono fun _ => upper)⟩

end Focus

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect
