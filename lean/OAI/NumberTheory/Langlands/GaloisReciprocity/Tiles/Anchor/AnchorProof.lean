module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor.AnchorDigits
import OAI.NumberTheory.Langlands.ClimateComparison

/-!
# Reducing to standard deep readings

For the positive sign, use an extra fresh Z factor to couple different
radices. The offset discrepancy costs at most the outer-letter entropy.
For the negative sign, round the coefficient to the Y radix (if not
already on-grid) and use only the low-order digits. The discrepancy
costs at most the high-order entropy plus a carry budget.

Both comparisons are made using the conditional entropy bounds for tags.
The slope relation gives the required conditional entropy bounds by a
small list (extra data or carry).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor

open Real

lemma Slopes.toll {X O : Type} [Finite X] [Finite O] [Nonempty O]
    {N D d : ℕ} [NeZero N] {a b : X → Fin d → ℤ} {o : X → O} {B : ℝ}
    (w : Slopes N D a b o B) (p : FinLaw X) :
    p.condEntropy (wrap D b) (wrap N a) ≤ log (Nat.card O) + d * price B := by
  obtain ⟨c,hc⟩ := w.code
  have bound : p.condEntropy (wrap D b) (wrap N a) ≤
      log (Nat.card (O × (Fin d → Slopes.Carry B))) := by
    exact p.condEntropy_le_of_code _ _ _ hc
  refine bound.trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Slopes.carry_card]
  push_cast
  have : 0 < (Nat.card O:ℝ) := by exact_mod_cast Nat.card_pos
  rw [log_mul (by positivity) (by positivity), log_pow]
  exact le_refl _

lemma Enough.hot [EN.ReadingComparisonResults] {S₀ : Static} {F : Climate S₀} {X : Alphabet}
    {O : Type} [Finite O] [Nonempty O] {N D d K r : ℕ} [NeZero N] [NeZero D]
    {a b : X → Fin d → ℤ} {o : X → O} {S T : ℝ}
    (h : Enough K r S T) (hf : F.Valid)
    (p : Port (torus d N) X) (q : Port (torus d D) X)
    (hp : p.get = wrap N a) (hq : q.get = wrap D b)
    (w : Slopes N D a b o (exp (S*T))) (mix : (N:ℝ) / D ≤ exp (S*T))
    {J : ℝ} (j : 1 ≤ J) (dim : d ≤ J*S) (out : log (Nat.card O) ≤ 3*S*T)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (F.tag p t) (F.tag q t) ≤ t * (√(J*(S^3*T)) + √(J*(S^3*T))) := by
  have fwd : exp (S*T) ≤ exp (2*S*T) := by
    rw [exp_le_exp]
    linarith [h.st]
  have bak : (N:ℝ)/D * exp (S*T) ≤ exp (2*S*T) := by
    rw [show 2*S*T = S*T+S*T by ring, exp_add]
    gcongr
  have pay := h.pay j (Nat.cast_nonneg _) dim out
  refine (hf.dist_tag_le p q ht).trans ?_
  rw [hp, hq]
  gcongr
  · exact ((w.symm.mono bak).toll _).trans pay
  · exact ((w.mono fwd).toll _).trans pay

namespace Coupled

open Stage

variable (r n N D J : ℕ) (O B : Alphabet) [NeZero n] [NeZero N] [NeZero D]

/-- Extra letters needed for the coupling. -/
abbrev aux := (torus J D).prod (O.prod B)

/-- Full space in target coordinates. -/
abbrev space := ((torus J N).prod (torus r n)).prod (aux D J O B)

/-- Alphabet of source. -/
abbrev old := ((torus J D).prod (O.prod (torus r n))).prod B

def swaps : torus J N × torus J D ≃ torus J D × torus J N :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.piCongrRight fun _ => trade N D).trans (Equiv.arrowProdEquivProdArrow _ _ _))

def extend : space r n N D J O B ≃ old r n D J O B × torus J N where
  toFun x :=
    let z := swaps N D J (x.1.1,x.2.1)
    (((z.1,x.2.2.1,x.1.2),x.2.2.2),z.2)
  invFun x :=
    let z := (swaps N D J).symm (x.1.1.1,x.2)
    ((z.1,x.1.1.2.2),z.2,x.1.1.2.1,x.1.2)
  left_inv x := by simp
  right_inv x := by simp

def q : Port (old r n D J O B) (space r n N D J O B) :=
  (Port.left _ (torus J N)).trans (Lab.Gate.port ⟨(extend r n N D J O B).symm, trivial⟩)

variable {r n N D J O B}

private abbrev shift (v : Fin r → ℝ) (y : torus r n) (z : ℝ) :=
  z * (v ⬝ᵥ atPoint y)

private lemma diff (v v' : Fin r → ℝ) (hv : ∀ i, |v i - v' i| ≤ 1/(n:ℝ))
    (y : torus r n) (z : ℝ) (hz : D * |z| ≤ (n:ℝ)) :
    |D * (shift v' y z - shift v y z)| ≤ r := by
  have p := pos_cast n
  have d := pos_cast D
  rw [shift,shift, ← mul_sub, ← sub_dotProduct, ← mul_assoc,
    abs_mul, abs_mul, abs_of_pos d]
  calc
    _ ≤ n * (r * (1/(n:ℝ))) := by
      apply mul_le_mul hz _ (abs_nonneg _) p.le
      calc
        _ ≤ ∑ i, |(v'-v) i * atPoint y i| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _ : Fin r, 1/(n:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have l : |atPoint y i| ≤ 1 := by
            rw [atPoint, abs_of_nonneg (by positivity), div_le_one p]
            exact_mod_cast (ZMod.val_lt (y i)).le
          rw [abs_mul, Pi.sub_apply, abs_sub_comm (v' i)]
          exact (mul_le_of_le_one_right (abs_nonneg _) l).trans (hv i)
        _ = _ := by simp
    _ = _ := by field_simp

variable (v v' : Fin r → ℝ) (θ : Fin J → ℝ) (offset : O → Fin J → ℝ)

private def a (x : space r n N D J O B) (j : Fin J) : ℤ :=
  (x.1.1 j).val + ⌊N * shift v x.1.2 (θ j)⌋

private def b (x : space r n N D J O B) (j : Fin J) : ℤ :=
  ((swaps N D J (x.1.1,x.2.1)).1 j).val +
    ⌊D * shift v' x.1.2 (θ j) + offset x.2.2.1 j⌋

private lemma fine : ((bare n N v θ).trans (.left _ (aux D J O B))).get =
    wrap N (a v θ) := by
  funext x j
  simp [bare, wrap, a, row, shift, mul_assoc]

private lemma coarse :
    ((read n D v' θ O offset).trans ((Port.left _ B).trans (q r n N D J O B))).get =
    wrap D (b v' θ offset) := by
  funext x j
  change (swaps N D J (x.1.1,x.2.1)).1 j +
      row D v' (atPoint x.1.2) (θ j) (offset x.2.2.1 j) = _
  simp [wrap, b, row, shift, mul_assoc]

variable {K : ℕ} {S T : ℝ}

private lemma slopes (h : Enough K r S T) (c : Coarse K T N D)
    (hv : ∀ i, |v i - v' i| ≤ 1/(n:ℝ))
    (ht : ∀ j, N * |θ j| ≤ n * exp T) :
    Slopes N D (a v θ) (b v' θ offset)
      (fun x : space r n N D J O B => x.2.2.1) S := by
  refine ⟨offset, fun x j => ?_⟩
  have hz : D * |θ j| ≤ (n:ℝ) := by
    refine (c.theta (ht j)).trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [exp_le_one_iff, neg_mul, Left.neg_nonpos_iff]
    exact mul_nonneg (by positivity) h.tp.le
  refine (trade_affine (c.ratio' h.tp.le) (x.1.1 j,x.2.1 j)
    (diff v v' hv x.1.2 (θ j) hz) (offset x.2.2.1 j)).trans ?_
  linarith [h.dim]
private lemma card : log (Nat.card (torus J N)) = J * log N := by
  change log (Nat.card (Fin J → ZMod N)) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, Nat.cast_pow, log_pow]

lemma compare [EN.ReadingComparisonResults] {S₀ : Static} {F : Climate S₀}
    (h : Enough K r S T) (hf : F.Valid) (c : Coarse K T N D)
    (hv : ∀ i, |v i - v' i| ≤ 1/(n:ℝ))
    (ht : ∀ j, N * |θ j| ≤ n * exp T) (out : log (Nat.card O) ≤ K*T)
    (j : 0 < J) :
    dist (F.tag ((bare n N v θ).trans (.left _ (aux D J O B))) (1/√(J * log N)))
         (F.tag ((read n D v' θ O offset).trans
           ((Port.left _ B).trans (q r n N D J O B))) (1/√(J * log D)))
      ≤ 10*S^3 * √(T / log N) := by
  have jp : 1 ≤ (J:ℝ) := by exact_mod_cast j
  refine h.temperature c _ _ jp (fun x y => ?_) (fun x hx => ?_)
  · rw [hf.dist_tag, card]
  · refine h.hot hf _ _ (fine ..) (coarse ..)
      ((slopes _ _ _ _ h c hv ht).mono h.exp_ge) ?_ jp ?_ ?_ hx
    · exact c.ratio.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.k h.tp.le))
    · exact le_mul_of_one_le_right (by positivity) (by linarith [h.s100])
    · exact out.trans (mul_le_mul_of_nonneg_right (by linarith [h.k,h.sp]) h.tp.le)

end Coupled

namespace Partial

open Stage

variable (r n : ℕ) [NeZero n] (P : ℕ)

variable {V : Alphabet}

def low (u : V → ℝ) (z : V) : ℝ := ((digit n (u z) % P : ℕ):ℝ) / n

def high (u : V → ℝ) (bound : ∀ z, |u z| ≤ 1) (z : V) : Fin (2*n / P + 1) :=
  ⟨digit n (u z) / P, Nat.lt_succ_of_le
    (Nat.div_le_div_right (digit_le n (bound z)))⟩

abbrev space (V : Alphabet) := V.prod (torus r n)

variable {r} (v : Fin r → ℝ) (u : V → ℝ)

def gate : (space r n V).Gate (space r n V) :=
  ⟨{
    toFun := fun x => (x.1, x.2 + col n v (u x.1))
    invFun := fun x => (x.1, x.2 - col n v (u x.1))
    left_inv := by intro x; simp
    right_inv := by intro x; simp }, trivial⟩

lemma hide_eq : hide V n v u =
    (Port.left _ _).trans (gate n v u).port := rfl

def kept : Port (torus r n) (space r n V) :=
  (Port.right _ _).trans (gate n v u).port

private def a (x : space r n V) (j : Fin r) : ℤ :=
  (x.2 j).val - ⌊n * (v j * u x.1)⌋

private lemma eq : (kept n v u).get = wrap n (a n v u) := by
  funext x j
  change x.2 j - col n v (u x.1) j = _
  simp [col, wrap, a]

variable {K D : ℕ} {S T : ℝ}

private lemma slopes (v' : Fin r → ℝ)
    (hv : ∀ i, |v i - v' i| ≤ 1/(n:ℝ))
    (bound : ∀ z, |u z| ≤ 1) {E : ℝ} (pos : 0 ≤ E) (gap : 3 + E ≤ exp (S*T))
    (alt : (∀ z, ∃ k : ℤ, n * u z = k) ∨ (∀ i, |v' i| ≤ E)) :
    Slopes n n (a n v u) (a n v' (low n P u))
      (fun x => high n P u bound x.1) (exp (S*T)) := by
  refine ⟨fun z j => v' j * (P * (z.val:ℝ) - n), fun x j => ?_⟩
  exact (low_affine (x.2 j) P (hv j) (bound x.1) pos
    (alt.imp (fun h => h _) (fun h => h _))).trans gap

omit [NeZero n] in
lemma small (size : log (Nat.card V) ≤ log n)
    (c : Coarse K T n D) (l : Trim K S T n D P) :
    Negative K T D 1 V (low n P u) where
  size := by simpa using size.trans c.half
  linear := by
    refine ⟨fun z _ => ((digit n (u z) % P : ℕ):ℤ), fun _ => 1/n, ?_, ?_, ?_⟩
    · intro z j
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact l.digit _
    · intro j
      simpa only [abs_of_nonneg (show 0 ≤ 1/(n:ℝ) by positivity)] using l.gamma
    · intro z
      simp only [low, Fin.sum_univ_one, Int.cast_natCast]; ring

lemma compare [EN.ReadingComparisonResults] {S₀ : Static} {F : Climate S₀}
    (v' : Fin r → ℝ) (size : log (Nat.card V) ≤ log n)
    (h : Enough K r S T) (hf : F.Valid) (c : Coarse K T n D) (l : Trim K S T n D P)
    (hv : ∀ i, |v i - v' i| ≤ 1/(n:ℝ))
    (bound : ∀ z, |u z| ≤ 1) {E : ℝ} (pos : 0 ≤ E) (gap : 3 + E ≤ exp (S*T))
    (alt : (∀ z, ∃ k : ℤ, n * u z = k) ∨ (∀ i, |v' i| ≤ E)) :
    dist (F.tag (hide V n v u) (-1/√(log n)))
         (F.tag (hide V n v' (low n P u)) (-1/√(log D)))
      ≤ 10*S^3 * √(T / log n) := by
  have mix : (n:ℝ) / n ≤ exp (S*T) := by
    rw [div_self (pos_cast n).ne']
    exact one_le_exp (mul_nonneg h.sp.le h.tp.le)
  rw [neg_div, neg_div]
  have temp := h.temperature c
    (fun t => F.tag (hide V n v u) (-t))
    (fun t => F.tag (hide V n v' (low n P u)) (-t))
    (le_refl 1)
  simp only [one_mul] at temp
  refine temp (fun x y => ?_) (fun x hx => ?_)
  · rw [hf.dist_tag, show -x - -y = -(x-y) by ring, abs_neg]
    gcongr
  · rw [hide_eq, hide_eq]
    rw [hf.dist_tag_left, neg_neg]
    have b := h.hot hf _ _ (eq n v u) (eq n v' (low n P u))
      (slopes n P v u v' hv bound pos gap alt) mix (le_refl 1)
      (by linarith [h.dim]) (by rw [Nat.card_fin]; exact l.cost) hx
    simpa only [one_mul,kept] using b

end Partial

open Stage

private lemma get {K r H n N J : ℕ} {T : ℝ} (t : 1 ≤ T)
    (range : FullRange (big K (r+H)) T n N J) :
    ∃ D, Coarse K T N D ∧ DeepRange K T n D J := by
  obtain ⟨D,c⟩ := (enough (K:=K) (r:=r) H t).coarse (by rw [← big_val]; exact range.large)
  have k : (K:ℝ) ≤ big K (r+H) := by exact_mod_cast (big_gt K (r+H)).le
  have t0 : 0 ≤ T := by linarith
  exact ⟨D,c, (mul_le_mul_of_nonneg_right k t0).trans range.ylarge, range.ymax,
    c.power,c.large,range.nonempty,
    (mul_le_mul_of_nonneg_left (c.le_log t0) (by positivity)).trans range.max⟩

private theorem reduction [EN.ReadingComparisonResults] (K r H : ℕ) :
    Reduction K r (big K (r+H)) H where
  larger := big_gt K (r+H)
  positive {T} t n N J _ _ range := by
    have h := enough (K:=K) (r:=r) H t
    obtain ⟨D,c,d⟩ := get t range
    have := c.nz
    refine ⟨D,c.nz,d,c.half,fun _ => c.theta,fun O B out => ?_⟩
    refine ⟨_,Coupled.q r n N D J O B,?_⟩
    intro S F hf v v' hv θ ht offset
    rw [big_val]
    exact Coupled.compare v v' θ offset h hf c hv ht out range.nonempty
  negative_any {T} t n _ lo hi V size u bound := by
    have h := enough (K:=K) (r:=r) H t
    obtain ⟨D,c,d⟩ := get t (show FullRange (big K (r+H)) T n n 1 from
      ⟨lo,hi,lo,by decide,by simpa using hi⟩)
    obtain ⟨P,l⟩ := h.trim c
    refine ⟨D,_,d,c.half,Partial.small n P u size c l,?_⟩
    intro S F hf v v' hv
    rw [big_val]
    refine Partial.compare n P v u v' size h hf c l hv bound (exp_pos _).le ?_
    have g : H*T + 4 ≤ (s K (r+H))*T := by
      unfold s
      push_cast
      linarith [show 0 ≤ r*T by positivity, show 0 ≤ K*T by positivity]
    apply le_trans _ (exp_le_exp.mpr g)
    rw [exp_add]
    nlinarith [one_le_exp (show 0 ≤ H*T by positivity), add_one_le_exp 4]

public theorem from_comparison [EN.ReadingComparisonResults] : Anchor where
  reduce_any K r H := ⟨_,reduction K r H⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
