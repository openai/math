module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Score
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
import OAI.NumberTheory.Transcendence.Arith.Adelic.Often
import OAI.NumberTheory.Transcendence.MatrixApprox.Height
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.MatrixApprox.DFT

/-!
# Transfer of scripts

In the no-play obstruction of `Score` we choose scripts (lists of commands)
producing translations at the reference comparison. In this file we
transfer the resulting controlled gate axiomatically in a defender game.

* A terminal mux implementation gives a seam for the scripted gate.
* At each scale, a paid transfer by a block of embeddings may use just low height
  of the table, closeness command by command, and bounded script length,
  not the number of commands, sheet gauges, or any joint field of definition.
* Two such transfers suffice.
* At the reference realization, restrict translations on the grid to
  copies of translation on the payload group (leaving a gap between
  blocks so carries cause no loss of precision). Fourier transforms on
  state and memory reverse the interaction direction, giving exactly the
  target of the single-gate sensor. Restriction costs have ample slack.
* Tune the parameters to get a price gap from the saved copies; the
  gap beats even a fixed (very small) relative rank budget.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay

open Matrix MatrixApprox Tensor.Sensor
open Real (log)
open Fintype (card)
open scoped Kronecker

section
variable {H H' X cmd : Type} [Fintype X] [DecidableEq X]
  [Fintype H] [Fintype H'] {t : ℕ} {K : Type}

/-- Ports for a memory-controlled matrix. -/
abbrev ports (H X : Type) [Fintype H] [Fintype X] : Ports :=
  ⟨H, X, H, X⟩

abbrev gate [Zero K] (M : X → Matrix H H K) : Gate (ports H X) K :=
  blockDiagonal M

def run [Semiring K] [DecidableEq H] (w : X → List cmd) (A : cmd → Matrix H H K)
    (x : X) : Matrix H H K :=
  ((w x).map A).prod

/-- Rank toll. -/
def fee (H X : Type) [Fintype H] [Fintype X] (ε : ℝ) := ε * card H * card X

variable {L c a d r ε : ℝ} {G : Game L c}

lemma near_gate [NormedField K] {M N : X → Matrix H H K}
    (h : ∀ x, Near r a (M x) (N x)) :
    Near (r * card X) a (gate M) (gate N) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ r] using
    Near.blockDiagonal h

lemma defeated_change [Field K] [CharZero K] {M : X → Matrix H H K}
    (h : G.defeated a r (gate M)) (g : Coord H' H K) :
    G.defeated a r (gate (fun x => g.change g (M x))) := by
  let ρ : Restr (ports H X) (ports H' X) K := ⟨g.inv, 1, g.mat, 1⟩
  have e : gate (fun x => g.change g (M x)) = ρ.act (gate M) := by
    change _ = (g.mat ⊗ₖ (1 : Matrix X X K)) * blockDiagonal M * (g.inv ⊗ₖ (1 : Matrix X X K))
    rw [kronecker_one, kronecker_one, ← blockDiagonal_mul, ← blockDiagonal_mul]
    rfl
  exact e.symm ▸ h.restrict ρ

variable [DecidableEq H] {w : X → List cmd}

lemma map_run [Semiring K] {R : Type} [Semiring R]
    (w : X → List cmd) (A : cmd → Matrix H H K) (φ : K →+* R) :
    (gate (run w A)).map φ = gate (run w (fun i => (A i).map φ)) := by
  unfold gate
  rw [blockDiagonal_map _ _ (map_zero φ)]
  congr 1
  funext x
  change φ.mapMatrix ((w x).map A).prod = _
  rw [map_list_prod, List.map_map]
  rfl

lemma defeated_run_map [Field K] [CharZero K] {A : cmd → Matrix H H qbar}
    (h : G.defeated a r (gate (run w A))) (φ : qbar →+* K) :
    G.defeated a r (gate (run w (fun i => (A i).map φ))) := by
  rw [← map_run]
  exact h.map φ

lemma defeated_run_change [Field K] [CharZero K] [DecidableEq H']
    {A : cmd → Matrix H H K}
    (h : G.defeated a r (gate (run w A))) (g : Coord H' H K) :
    G.defeated a r (gate (run w (fun i => g.change g (A i)))) := by
  have e : run w (fun i => g.change g (A i)) = fun x => g.change g (run w A x) :=
    funext fun x => (g.change_list_prod (w x) A).symm
  rw [e]
  exact defeated_change h g

omit [Fintype X] [DecidableEq X] in
lemma near_run [NormedField K] {A B : cmd → Matrix H H K} {s : ℝ}
    (hw : ∀ x, (w x).length ≤ t)
    (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hd : log (card H) + 2 ≤ d) (hs : 0 ≤ s)
    (h : ∀ i, Near (Score.err t ε H) (-(s*d)) (A i) (B i))
    (hA : ∀ i, MatSmall a (A i)) (x : X) :
    Near (ε * card H) (t*a - (s-t)*d) (run w A x) (run w B x) := by
  have hd₀ : 0 ≤ d := by linarith [Real.log_natCast_nonneg (card H)]
  have hn (i : cmd) := (h i).mono le_rfl (show -(s*d) ≤ a - s*d by linarith)
  refine (Near.list_prod (mul_nonneg hs hd₀) (fun i _ => hn i) (fun i _ => hA i)).mono ?_ ?_
  · rw [Score.err, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ ε]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hw x)).trans (by linarith)) hε
  · calc
      _ ≤ ((w x).length : ℝ) * (a + d) - s*d := by rw [add_assoc]; gcongr
      _ ≤ (t : ℝ) * (a + d) - s*d := by gcongr; exact hw x
      _ = _ := by ring

open Arith Emb

omit [Fintype X] [DecidableEq X] in
private lemma height_run {A : cmd → Matrix H H qbar}
    (hw : ∀ x, (w x).length ≤ t) (h : MatHeight d A) :
    MatHeight (t*(d + log (card H))) (run w A) := by
  induction t generalizing w with
  | zero =>
    have (x : X) : w x = [] := by simpa using hw x
    rw [funext this, Nat.cast_zero, zero_mul]
    exact MatHeight.one
  | succ t ih =>
    let head (x : X) := (w x).head?.elim 1 A
    have hh : MatHeight d head := by
      obtain ⟨f, hf, h⟩ := h
      refine ⟨_, hf, fun v x i j => ?_⟩
      unfold head
      cases (w x).head? with
      | some a => exact h v a i j
      | none =>
        change v.abv ((1 : Matrix H H qbar) i j) ≤ _
        by_cases e : i = j <;> simp [Matrix.one_apply, e, hf.nonneg]
        exact (Real.exp_pos _).le
    have ht (x) : (w x).tail.length ≤ t := by
      rw [List.length_tail]; exact Nat.sub_le_of_le_add (hw x)
    have e : run w A = fun x => head x * run (fun y => (w y).tail) A x := by
      funext x
      simp only [run, head]
      cases w x <;> simp
    rw [e, Nat.cast_succ]
    exact (hh.mul (ih ht)).mono (le_of_eq (by ring))

def density (F : IntermediateField ℚ ℂ) : ℝ := (Module.finrank ℚ F : ℝ)⁻¹

variable {s : ℝ} {F : IntermediateField ℚ ℂ}

/-- Paid move between tables. Cost-normalized parameters: `d` bounds
format bits and table height, precision is `s*d`, so it suffices that
`s` is large compared to `t`, `c` and `1/density F`. -/
theorem defeated_step [Finite cmd] [NumberField F]
    {a' : ℝ} {A : cmd → Matrix H H qbar}
    (hw : ∀ x, (w x).length ≤ t) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hs : (t : ℝ) ≤ s)
    (hcost : 2*c*(1+2*t) + t ≤ (s-t) * density F)
    (ha : 0 ≤ a) (ha' : a' ≤ 1) (he : a' - a = 1/2)
    (p : Option Nat.Primes) (ρ : qbar →+* completedAt p)
    (hd : log (card H) + 2 ≤ d) (hL : L ≤ d) (hh : tableHeight A ≤ d)
    (next : ∀ σ ∈ GK F, ∃ T : cmd → Matrix H H (completedAt p),
      (∀ i, Near (Score.err t ε H) (-(s*d))
        ((A i).map (ρ.comp (σ : GQ).toAlgHom.toRingHom)) (T i)) ∧
      G.defeated a' (r + fee H X ε) (gate (run w T))) :
    G.defeated a r (gate (run w A)) := by
  have hh : MatHeight d A := matHeight_iff.mpr hh
  obtain ⟨b, hb, hbr⟩ := height_run hw hh
  obtain ⟨f, hf, hfa⟩ := hh
  have hd₀ := hf.cost_nonneg
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  obtain ⟨k, hk, hkm, -, hkpos⟩ := Often.alloc p ρ (Often.fixing F)
    (mul_nonneg (sub_nonneg.mpr hs) hd₀)
  have htf := hf.const_mul ht
  -- Start with a uniform charge on a block of embeddings. Pay script
  -- amplification losses, budgeting zero precision outside the block.
  let P (v : Emb qbar) := max (k v - t*f v) 0
  have hP : light P := (hk.sub htf.light).max light_zero
  refine G.step b P ha (by linarith) ha' hb.light hP hb.nonneg (fun _ => le_max_right ..) ?_ ?_ ?_
  · have hm := mean_mono (hk.sub htf.light) hP (fun _ => le_max_left ..)
    rw [mean_sub] at hm
    rw [he]
    calc
      _ ≤ c * (d + t * (d+d)) := by
        have h := hb.mean_le.trans <| mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (show log (card H) ≤ d by linarith)) ht
        exact mul_le_mul_of_nonneg_left (add_le_add hL h) hc
      _ ≤ 1 / 2 * ((s - t) * d * density F - t * d) := by
        linarith only [mul_le_mul_of_nonneg_right hcost hd₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sub_le_sub hkm htf.mean_le).trans hm) (by norm_num)
  · intro v
    unfold gate
    rw [blockDiagonal_map _ _ (map_zero _)]
    exact MatSmall.blockDiagonal fun x i j => by
      rw [map_apply, v.norm_cHom]
      exact hbr v x i j
  intro v hv
  have pos : 0 < k v - t*f v := (lt_max_iff.mp hv).resolve_right (lt_irrefl _)
  obtain ⟨eq, σ, hσ, rfl⟩ := hkpos v (by linarith only [pos, htf.nonneg v])
  let v := galois p ρ σ
  have ha (i : cmd) : MatSmall (f v) ((A i).map v.cHom) := fun x y => by
    rw [map_apply, norm_cHom]
    exact hfa v i x y
  obtain ⟨T, hT, hdef⟩ := next σ hσ
  have e : (σ : GQ).toAlgHom.toRingHom = (σ : qbar →+* qbar) := rfl
  rw [e, ← cHom_galois p ρ σ] at hT
  rw [map_run]
  have pe : -(P v) = t * f v - (s - t) * d := by
    dsimp only [P, v]
    rw [max_eq_left pos.le, eq, neg_sub]
  rw [pe]
  exact hdef.near (near_gate (near_run hw hε (hf.nonneg _) hd (ht.trans hs) hT ha)) le_rfl

/-! ## Terminal realization -/

abbrev shape (U P : Type) [Fintype U] [Fintype P] : CellShape := ⟨P, U, Unit⟩

variable {T : Target} {U J P : Type}

lemma mux_blocks [DecidableEq P] [DecidableEq J]
    {M : Matrix (U × J × P) (U × J × P) ℂ} (h : Mux M) :
    ∃ N : J → Matrix U U ℂ, M = blockDiagonal (fun jp => N jp.1) := by
  choose z hz he using h
  refine ⟨fun j => of fun u' u => z u' j u j, ?_⟩
  ext ⟨u', j', p'⟩ ⟨u, j, p⟩
  rw [he, blockDiagonal_apply]
  by_cases e : j' = j
  · simp [e]
  · have := not_ne_iff.mp (mt (hz u' j' u j) e)
    simp [this, e]

variable [Fintype U] [Fintype J] [Fintype P] [DecidableEq P]

lemma mux_product [DecidableEq U] [DecidableEq J]
    {M : cmd → Matrix (U × J × P) (U × J × P) ℂ}
    (h : ∀ i, Mux (M i)) (l : List cmd) :
    ∃ N : J → Matrix U U ℂ, (l.map M).prod = blockDiagonal (fun jp => N jp.1) := by
  induction l with
  | nil =>
    exact ⟨1, blockDiagonal_one.symm⟩
  | cons i l ih =>
    obtain ⟨N, hN⟩ := mux_blocks (h i)
    obtain ⟨L, hL⟩ := ih
    exact ⟨N*L, by rw [List.map_cons, List.prod_cons, hN, hL, ← blockDiagonal_mul]; rfl⟩

lemma seam_mux [DecidableEq U] [DecidableEq J]
    (hb : CellBounds T (fun _ : J => shape U P))
    {M : cmd → Matrix (U × J × P) (U × J × P) ℂ}
    (h : ∀ i, Mux (M i)) (w : X → List cmd) :
    Seam T (gate (run w M)) := by
  have hm (x : X) :
      ∃ N : J → Matrix U U ℂ, run w M x = blockDiagonal (fun jp => N jp.1) :=
    mux_product h (w x)
  choose N hn using hm
  let m (k : J) : Gate (ports (U × J × P) X) ℂ :=
    of fun ((u', j', p'), x') ((u, j, p), x) =>
      if k = j' then
        if j' = j ∧ p = p' ∧ x' = x then N x' k u' u else 0
      else 0
  refine ⟨J, inferInstance, _, m, hb, fun k => ?_, ?_⟩
  · let A : U × J × P → P → U → ℂ := fun (u, j, p) q v =>
      if p = q then (if u = v then (if k = j then 1 else 0) else 0) else 0
    refine ⟨A, A, fun p p' _ => if p = p' then 1 else 0,
      fun x' x u u' _ => if x' = x then N x' k u' u else 0, ?_⟩
    rintro ⟨u', j', p'⟩ x' ⟨u, j, p⟩ x
    simp [m, A, shape, ite_mul, mul_ite]
    grind only
  · ext ⟨⟨u', j', p'⟩, x'⟩ ⟨⟨u, j, p⟩, x⟩
    simp [gate, blockDiagonal_apply, hn, Matrix.sum_apply, m]
    grind only

/-! ## Putting together the transfers -/

variable {ℓ : Nat.Primes} {S : Scale ℓ} {e save : ℕ}

/-- Numerical conditions we will arrange at sufficiently large scales. -/
structure Bounds (T : Target) (S : Scale ℓ) (H X : Type) [Fintype H] [Fintype X]
    (F : IntermediateField ℚ ℂ) (e save t : ℕ) (ε : ℝ) : Prop where
  level : 3 ≤ S.B
  nonneg : 0 ≤ ε
  budget : 4 * fee H X ε ≤ T.rankBudget
  size : log (card H) + log (card X) + 2 ≤ S.s
  format : T.L ≤ S.s
  absorb : T.R^100 + 2*t + 12 ≤ S.s
  cost : 2*T.R^100*(1+2*t) + t ≤ (S.s-t) * density F
  cells (U J P : Type) [Fintype U] [Fintype J] [Fintype P] :
    card H = card U * (card J * card P) → card U ≤ S.s ^ e → S.s ^ save ≤ card P →
      CellBounds T (fun _ : J => shape U P)

lemma base_pow (S : Scale ℓ) {m : ℕ} (h : 1 ≤ m) : (S.s : ℝ) ≤ (S.s : ℝ)^m :=
  (pow_one _).symm.le.trans (pow_le_pow_right₀ (by exact_mod_cast S.s_pos) h)

namespace Bounds

variable (b : Bounds T S H X F e save t ε)
include b

omit [DecidableEq H] [DecidableEq X] in
lemma size' : log (card H) + 2 ≤ S.s := by
  linarith [b.size, Real.log_natCast_nonneg (card X)]

variable [NumberField F] [Finite cmd]

/-- Terminal-to-reference transfer. -/
lemma defeated_bridges (D : Defender T) (hw : ∀ x, (w x).length ≤ t)
    {p : ℕ} [Fact p.Prime] {ρ : qbar →+* ℂ_[p]}
    {A : cmd → Matrix H H qbar}
    (hh : tableHeight A ≤ (S.s : ℝ) ^ (S.B + 2))
    (h : Score.Bridges S e save t ε F ρ A) :
    D.defeated 0 (2 * fee H X ε) (gate (run w A)) := by
  have hc : 0 ≤ T.R ^ 100 := by positivity
  have hs : (t : ℝ) ≤ S.s := by linarith [b.absorb]
  apply defeated_step hw b.nonneg hc hs b.cost (a' := 1/2) (by norm_num)
    (by norm_num) (by norm_num) (some ⟨p, Fact.out⟩) ρ
    (b.size'.trans (base_pow S (by omega))) (b.format.trans (base_pow S (by omega))) hh
  rw [← pow_succ']
  intro σ hσ
  obtain ⟨A', g, hh', hnear, hterm⟩ := h ⟨σ, hσ⟩
  refine ⟨_, hnear, defeated_run_change (defeated_run_map ?_ ρ) g⟩
  apply defeated_step hw b.nonneg hc hs b.cost (a' := 1) (by norm_num)
    le_rfl (by norm_num) none qbar.val.toRingHom
    (b.size'.trans (base_pow S (by omega))) (b.format.trans (base_pow S (by omega))) hh'
  rw [← pow_succ']
  intro σ hσ
  obtain ⟨U, J, P, fU, fJ, fP, dP, k, hU, hP, h⟩ := hterm ⟨σ, hσ⟩
  choose M hm hmux using h
  refine ⟨M, hm, ?_⟩
  classical
  have hcell := b.cells U J P (by simpa using k.card) hU hP
  have hcost : 2 * fee H X ε + fee H X ε + fee H X ε ≤ T.rankBudget := by
    linarith only [b.budget]
  simpa only [Coord.change_symm_change] using
    defeated_run_change (D.terminal le_rfl hcost (seam_mux hcell hmux w)) k

/-- Defeat near any successfully scripted raw gate, with high precision. -/
theorem near_success (D : Defender T)
    {p : ℕ} [Fact p.Prime] {ρ : qbar →+* ℂ_[p]}
    {A : cmd → Matrix H H qbar}
    (hh : tableHeight A ≤ (S.s : ℝ) ^ (S.B + 2))
    (h : Score.Bridges S e save t ε F ρ A)
    {A₀ : cmd → Matrix H H ℂ}
    (hnear : ∀ i, Near (Score.err t ε H) (-((S.s : ℝ) ^ (S.B - 1)))
      ((A i).map qbar.val) (A₀ i))
    (hsmall : ∀ i, MatSmall ((S.s : ℝ) ^ (S.B - 2)) (A₀ i))
    (g : Coord H H' ℂ) (hg : g.Small ((S.s : ℝ) ^ (S.B - 2)))
    (M : X → Matrix H' H' ℂ)
    (hw : ∀ x, ∃ l : List cmd, l.length ≤ t ∧
      LowRank (ε * card H) (g.symm.change g.symm (l.map A₀).prod - M x)) :
    ∃ N : Gate (ports H' X) ℂ, D.defeated 0 0 N ∧
      MatSmall (-((T.R^100 + 8) * S.s)) (gate M - N) := by
  choose w hlen hw using hw
  have hdef := defeated_change
    (defeated_run_map (b.defeated_bridges D hlen hh h) qbar.val.toRingHom) g.symm
  let d := (S.s : ℝ) ^ (S.B - 2)
  have hs : (S.s : ℝ) ≤ d := base_pow S (by have := b.level; omega)
  have hd : 0 ≤ d := by unfold d; positivity
  rw [show S.B - 1 = S.B - 2 + 1 by have := b.level; omega, pow_succ'] at hnear
  change g.Small d at hg
  apply hdef.near (near_gate (r := ε * card H + ε * card H) ?_)
    (by unfold fee; exact le_of_eq (by ring))
  intro x
  have hnx := near_run hlen b.nonneg hd (b.size'.trans hs) (Nat.cast_nonneg S.s)
    (fun i => (hnear i).symm) hsmall x
  apply Near.symm
  refine ((hnx.symm.change hg.symm hg.symm).trans_lowRank (hw x)).mono le_rfl ?_
  calc
    _ ≤ -((T.R^100 + 8) * d) := by
      linarith only [b.size', hs, mul_le_mul_of_nonneg_right b.absorb hd]
    _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left hs (by positivity))

end Bounds
end

/-! ## Extracting a read gate -/

/-- Tunable numerical parameters for the target. -/
structure Dials where
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

abbrev goal (I X : Type) [Fintype I] [AddCommGroup X] [Fintype X] (t : Dials) : Target :=
  { t with I := I, X := AddChar X ℂ, Y := Unit, Z := AddChar X ℂ, add := (· - ·) }

def Extract {p : Ports} (T : Target) (M : Gate p ℂ) : Prop :=
  ∃ g : Restr p T.ports ℂ,
    MatSmall 0 g.a ∧ MatSmall 0 g.w ∧ MatSmall 0 g.c ∧ MatSmall 0 g.b ∧
      g.act M = T.ideal ℂ

section
variable {I U G X : Type} [Fintype I] [Fintype U] [Fintype G] [Fintype X]
  [DecidableEq I] [DecidableEq U] [DecidableEq G] [DecidableEq X]

/-- A controlled translation on the payload group restricts to the read target. -/
lemma extract_full [AddCommGroup X] (t : Dials) :
    Extract (goal I X t) (gate (fun x : X => shiftMatrix I x)) := by
  classical
  let Y := AddChar X ℂ
  let B : Coord (Y × Unit) X ℂ :=
    (dft X).reindex (Equiv.prodPUnit Y).symm (.refl X)
  let A := (Coord.refl ℂ I).kronecker B
  have hB : B.Small 0 := (dft_small X).reindex _ _
  have hA : A.Small 0 := (Coord.refl_small.kronecker hB).mono (by norm_num)
  refine ⟨⟨A.inv, B.inv, A.mat, B.mat⟩, hA.2, hB.2, hA.1, hB.1, ?_⟩
  let f : (I × X) × X → (I × X) × X :=
    fun ((i, x), y) => ((i, x+y), y)
  let g : ((I × Y × Unit) × (Y × Unit)) → _ :=
    fun ((i, j, _), (k, _)) => ((i, j, ()), (k+j, ()))
  have hf : gate (fun x : X => shiftMatrix I x) = basisMap ℂ f := by
    ext ⟨u, x⟩ ⟨v, y⟩
    by_cases h : x = y
    · subst y; simp [basisMap_apply, f, gate, shiftMatrix]
    · simp [basisMap_apply, f, gate, blockDiagonal_apply, h]
  have hg : (goal I X t).ideal ℂ = (basisMap ℂ g)ᵀ := by
    ext ⟨⟨i, j, ⟨⟩⟩, k, ⟨⟩⟩ ⟨⟨i', j', ⟨⟩⟩, k', ⟨⟩⟩
    simp [Target.ideal, goal, g, basisMap_apply, eq_sub_iff_add_eq]
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨⟨rfl, rfl⟩, e⟩ <;> exact ⟨⟨rfl, rfl⟩, e.symm⟩
  let F := A.kronecker B
  rw [hf, hg]
  change F.change F _ = _
  rw [F.change_eq_iff_comm, mul_basisMap, basisMap_transpose_mul]
  ext ⟨⟨i, j, _⟩, k, _⟩ ⟨⟨i', x⟩, y⟩
  simp [F, A, B, f, g, Y, dft_mat_apply, AddChar.add_apply, AddChar.map_add_eq_mul]
  ring

omit [DecidableEq I] in
lemma extract_clip [AddCommGroup X] [Add G] (t : Dials)
    (shift : X → G) (enc : I × X → U × G) (dec : U × G → I × X)
    (h : ∀ a x, dec ((enc a).1, (enc a).2 + shift x) = (a.1, a.2 + x)) :
    Extract (goal I X t) (gate (fun x => shiftMatrix U (shift x))) := by
  classical
  have inj : Function.Injective enc := by
    intro a b e
    have ha := h a 0
    rw [e, h] at ha
    simpa using ha.symm
  obtain ⟨g, ha, hw, hc, hb, e⟩ := extract_full (I := I) (X := X) t
  let r : Restr (ports (U × G) X) (ports (I × X) X) ℂ :=
    ⟨basisMap ℂ enc, 1, basisMap ℂ dec, 1⟩
  refine ⟨g.comp r, ha.extend_rows inj, ?_, ?_, ?_, ?_⟩
  · simpa [Restr.comp, r]
  · change MatSmall 0 (g.c * basisMap ℂ dec)
    rw [mul_basisMap]
    exact hc.submatrix _ _
  · simpa [Restr.comp, r]
  rw [Restr.comp_act, ← e]
  congr 1
  simp only [r, Restr.act, gate, kronecker]
  rw [kronecker_one, kronecker_one, ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext x
  rw [mul_basisMap]
  ext a b
  simp [Matrix.mul_apply, shiftMatrix, basisMap_apply, h]
end

/-! ## Gap blocks -/

lemma blocks (n w q : ℕ) [NeZero w] (hq : 0 < q) (h : 2 * w * q ≤ n) :
    ∃ (a : Fin q → ZMod w → ZMod n)
      (b : ZMod n → Fin q × ZMod w),
      ∀ i x (y : ZMod w), b (a i x + y.val) = (i, x+y) := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨fun i x => ((2*w*i.val + x.val : ℕ) : ZMod n),
    fun z => (Fin.ofNat q (z.val / (2*w)), z.val), ?_⟩
  intro i x y
  have hxy : x.val + y.val < 2*w := by have := x.val_lt; have := y.val_lt; omega
  have hn : 2*w*i.val + (x.val + y.val) < n := calc
    _ < 2*w*i.val + 2*w := by omega
    _ ≤ _ := by
      rw [← Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ i.isLt).trans h
  dsimp only
  rw [← Nat.cast_add, add_assoc, ZMod.val_natCast_of_lt hn,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxy, Nat.add_zero]
  apply Prod.ext
  · exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · simp

abbrev Idle (U Cell ι : Type) (q : ℕ) := U × (Cell → ι → Fin q)

variable {ℓ : Nat.Primes} {S : Scale ℓ} {D q : ℕ}
  {Cell ι : Type} [DecidableEq Cell] [Fintype Cell] [DecidableEq ι] [Fintype ι]

abbrev target (S : Scale ℓ) (D q : ℕ)
    (U Cell ι : Type) [Fintype U]
    [DecidableEq Cell] [Fintype Cell] [DecidableEq ι] [Fintype ι]
    (d : Dials) :=
  goal (Idle U Cell ι q) (S.Payload Cell ι D) d

theorem extract_goal {U : Type} [Fintype U] [DecidableEq U]
    (d : Dials) (hq : 0 < q) (h : 2 * S.width D * q ≤ S.N) :
    Extract (target S D q U Cell ι d)
      (gate (fun x : S.Payload Cell ι D => shiftMatrix U (S.displace x))) := by
  obtain ⟨a, b, e⟩ := blocks _ _ _ hq h
  apply extract_clip d S.displace
    (fun ((u, i), x) => (u, fun k l => a (i k l) (x k l)))
    (fun (u, z) => ((u, fun k l => (b (z k l)).1), fun k l => (b (z k l)).2))
  rintro ⟨⟨u, i⟩, x⟩ y
  simp only [Scale.displace, e, Pi.add_def]

/-- Restrict a close defeated gate, contradicting the good rule. -/
lemma absurd_near {H X : Type} [Fintype H] [Fintype X] [Nonempty H] [Nonempty X]
    {s : ℝ} {T : Target} (G : Defender T) (hs : 0 ≤ s) (hL : T.L ≤ s)
    (hd : log (card H) + log (card X) + 2 ≤ s)
    {M : Gate (ports H X) ℂ} (he : Extract T M)
    (h : ∃ N : Gate (ports H X) ℂ, G.defeated 0 0 N ∧
      MatSmall (-((T.R^100 + 8) * s)) (M - N)) : False := by
  obtain ⟨r, ha, hw, hc, hb, e⟩ := he
  obtain ⟨N, hN, hn⟩ := h
  apply G.good (hN.restrict r)
  rw [← e, ← r.act_sub, ← neg_sub]
  refine (((hc.kronecker hb).mul hn.neg).mul (ha.kronecker hw)).mono ?_
  simp only [ports, Fintype.card_prod, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith only [hd, hs,
    mul_le_mul_of_nonneg_left hL (show 0 ≤ T.R^100 by positivity)]

theorem obstruction [SensorStrong] {p : ℕ} [Fact p.Prime]
    {ρ : qbar →+* ℂ_[p]} {e save t : ℕ} {ε : ℝ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (d : Dials) (hq : 0 < q) (h : 2 * S.width D * q ≤ S.N)
    (hb : ∀ (H U : Type) [Fintype H] [Nonempty H] [Fintype U] [Nonempty U],
      card H = card U * card (S.Grid Cell ι) →
      card U ≤ S.s ^ e →
        let T := target S D q U Cell ι d
        T.Admissible ∧ Bounds T S H (S.Payload Cell ι D) F e save t ε) :
    ¬ Play ρ S Cell ι D e save t ε F := by
  rintro ⟨H, cmd, dH, fH, neH, fc, A, hh, href, hbr⟩
  obtain ⟨A₀, hnear, hsmall, U, fU, dU, g, hU, hg, hw⟩ := href
  have hcard : card H = card U * card (S.Grid Cell ι) :=
    g.card.trans (Fintype.card_prod _ _)
  have : Nonempty U :=
    Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right (hcard ▸ Fintype.card_pos))
  obtain ⟨ad, b⟩ := hb H U hcard hU
  obtain ⟨G⟩ := SensorStrong.defender _ ad
  exact absurd_near G (Nat.cast_nonneg _) b.format
    (by rw [← g.card]; exact b.size)
    (extract_goal d hq h)
    (b.near_success G hh hbr hnear hsmall g hg _ hw)

/-! ## Tuning

Use a slope inversely proportional to the bits scale
`b=log₂ s`. This keeps rank tolerance a positive constant.
The saving gives at least `b` net horizontal deficit, enough.

* Write `n` for the total number of coordinates.
* State bits ≤ `(e + L*n)*b`.
* Read bits `(L-D)*n*b`.
* Clip idle blocks of count `q^n` at state loss ≤ `2*n` bits.
* Use slope `1000*C/b`, excess budget `max C (1000*C*(L*n))`.
-/

open Tensor
open Real (logb)
open Filter

section
variable {H X : Type} [Fintype H] [Fintype X] {T : Target}

lemma log_le_bits (H : Type) [Fintype H] : log (card H) ≤ bits H := by
  rw [bits_eq, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  apply mul_le_of_le_one_right (Real.log_natCast_nonneg _)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma bits_card (h : card H = card X) : bits H = bits X := by
  rw [bits_eq, bits_eq, h]

variable [Nonempty H]

lemma bits_upper {e : ℕ} (h : card H ≤ S.s ^ e) :
    bits H ≤ e * logb 2 S.s := by
  rw [bits_eq, ← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)

def epsilon (C R : ℝ) : ℝ := 2^(-C - 1000*R) / 4

lemma rankOK [Nonempty X] (hx : bits X ≤ T.M) (hm : bits H ≤ T.N + T.C) :
    4 * fee H X (epsilon T.C T.R) ≤ T.rankBudget := by
  unfold fee epsilon Target.rankBudget
  rw [← rpow_bits H, ← rpow_bits X, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma cellsOK {e save : ℕ} (hc : 0 ≤ T.C) (hL : 0 ≤ T.L)
    (hm : bits H ≤ T.N + T.C) (hτ : e * logb 2 S.s ≤ T.τ)
    (hν : bits H ≤ T.ν + save * logb 2 S.s)
    (U J P : Type) [Fintype U] [Fintype J] [Fintype P]
    (h : card H = card U * (card J * card P))
    (hu : card U ≤ S.s ^ e) (hp : S.s ^ save ≤ card P) :
    CellBounds T (fun _ : J => shape U P) := by
  have h' : card H = card (U × J × P) := by simpa
  obtain ⟨u, j, p⟩ := Classical.choice
    (Fintype.card_pos_iff.mp (h' ▸ Fintype.card_pos) : Nonempty (U × J × P))
  have : Nonempty U := ⟨u⟩
  have : Nonempty J := ⟨j⟩
  have : Nonempty P := ⟨p⟩
  constructor
  · have hp' : save * logb 2 S.s ≤ bits P := by
      rw [← Real.logb_pow, bits_eq]
      have := S.s_pos
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hp)
    rw [bits_card h', bits_prod, bits_prod] at hν
    exact (bits_le_iff ..).mp (by linarith [bits_nonneg U])
  · intro; exact (bits_le_iff ..).mp ((bits_upper hu).trans hτ)
  · simpa [shape]
  · simpa [shape]
  · refine le_trans ?_ ((bits_le_iff ..).mp hm)
    rw [h]
    simp [shape]
    exact le_of_eq (by ring)
end

lemma choose_q (hs : 2 ≤ S.s) (hd : 0 < D) (hL : D ≤ S.L) :
    ∃ q, 0 < q ∧ 2*S.width D*q ≤ S.N ∧
      D * logb 2 S.s - 2 ≤ logb 2 q ∧ logb 2 q ≤ D * logb 2 S.s := by
  have hs' : 2 ≤ S.s^D := hs.trans (Nat.le_self_pow hd.ne' _)
  let q := S.s^D / 2
  have hq : 0 < q := by unfold q; omega
  have hd' : D * logb 2 S.s = logb 2 (↑(S.s^D) : ℝ) := by
    rw [Nat.cast_pow, Real.logb_pow]
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · calc
      _ = S.width D * (2*q) := by ring
      _ ≤ S.width D * S.s^D := by gcongr; unfold q; omega
      _ = S.N := by rw [Scale.width, S.N_eq, ← pow_add, Nat.sub_add_cancel hL]
  · rw [hd', sub_le_iff_le_add]
    calc
      _ ≤ logb 2 (q * (2:ℝ)^2) := by
        apply Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega))
        exact_mod_cast (show S.s^D ≤ q*4 by unfold q; omega)
      _ = _ := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
  · rw [hd']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (Nat.cast_le.mpr (Nat.div_le_self _ _))

theorem tuned [SensorStrong] {p : ℕ} [Fact p.Prime] {ρ : qbar →+* ℂ_[p]}
    {t e save : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (hB : 3 ≤ S.B) (hd : 0 < D) (hL : D ≤ S.L)
    {n C R : ℝ} (hn : n = card Cell * card ι)
    (hmax : (save:ℝ) ≤ S.L * n)
    (hgap : D*n + 3*e + 1 ≤ (save:ℝ))
    (hc : 10 ≤ C) (hc' : 2*n ≤ C)
    (hr : C ≤ R) (hr' : 1000*C*(S.L*n) ≤ R)
    (hs : 2 ≤ S.s) (hb : 10000*C ≤ logb 2 S.s)
    (hstate : (e+2*(S.L*n)) * logb 2 S.s + 2 ≤ S.s)
    (hsize : R ≤ S.s)
    (habs : R^100 + 2*t + 12 ≤ S.s)
    (hcost : 2*R^100*(1+2*t) + t ≤ (S.s-t) * density F) :
    ¬ Play ρ S Cell ι D e save t (epsilon C R) F := by
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  obtain ⟨q, hq, hclip, qlo, qhi⟩ := choose_q hs hd hL
  have : NeZero q := ⟨hq.ne'⟩
  let b := logb 2 S.s
  have hb0 : 0 < b := (show (0:ℝ) < 10000*C by linarith only [hc]).trans_le hb
  let d : Dials :=
    ⟨1000*C/b, (e + S.L*n - save)*b, e*b, C, R, S.s⟩
  apply obstruction d hq hclip
  intro H U _ _ _ _ he hU T
  let X := S.Payload Cell ι D
  have hH : bits H = bits U + S.L*n*b := by
    rw [bits_card (X := U × S.Grid Cell ι) (by simpa using he), bits_prod, Scale.Grid,
      bits_fun, bits_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := ι),
      bits_eq (ZMod _), ZMod.card, S.N_eq, Nat.cast_pow, Real.logb_pow, hn]
    unfold b
    ring
  have hX : bits X = (S.L-D:ℝ)*n*b := by
    rw [bits_fun, bits_fun, bits_eq (ZMod _), ZMod.card, Scale.width, Nat.cast_pow,
      Real.logb_pow, Nat.cast_sub hL, hn]
    simp only [Nat.card_eq_fintype_card, b]
    ring
  have hy : T.bitY = 0 := by
    rw [← T.bits_Y]
    exact bits_subsingleton Unit
  have hx : T.bitX = bits X := by
    rw [← T.bits_X]
    exact bits_card (dft X).card
  have hm : T.M = bits X := by rw [Target.M, hx, hy, add_zero]
  have hi : T.bitI = bits U + n * logb 2 q := by
    rw [← T.bits_I]
    change bits (Idle U Cell ι q) = _
    rw [Idle, bits_prod, bits_fun, bits_fun, bits_eq (Fin q), Fintype.card_fin, hn]
    simp only [Nat.card_eq_fintype_card, mul_assoc]
  have mass : bits H ≤ T.N + C := by
    rw [Target.N, hi, hm]
    linarith only [hH, hX, hc', mul_le_mul_of_nonneg_left qlo hn0]
  have cost : bits H + bits X + 2 ≤ S.s := by
    linarith only [hH, hX, hstate, bits_upper hU, show (0:ℝ) ≤ D*n*b by positivity]
  have hc0 : 0 < C := by linarith only [hc]
  have hg : 0 < T.γ := show 0 < 1000*C/b by positivity
  have heq : T.γ*b = 1000*C := div_mul_cancel₀ _ hb0.ne'
  constructor
  · refine ⟨inferInstance, inferInstance, inferInstance,
      fun _ => sub_left_injective, fun _ => sub_right_injective,
      le_add_of_nonneg_right hc0.le, hg, ?_, ?_, ?_, hc, ?_, hr, ?_, hsize, ?_⟩
    · exact (div_le_iff₀ hb0).mpr (by linarith only [hb])
    · exact mul_nonneg (by linarith only [hmax, Nat.cast_nonneg (α := ℝ) e]) hb0.le
    · exact mul_nonneg (Nat.cast_nonneg _) hb0.le
    · rw [hx, hX, hy]
      change 1000*C ≤ _
      rw [← heq]
      apply mul_le_mul_of_nonneg_left _ hg.le
      change b ≤ _ + _ - (e + S.L*n - save)*b - 2*(e*b)
      linarith only [mul_le_mul_of_nonneg_right hgap hb0.le]
    · calc
        _ ≤ T.γ * ((S.L*n)*b) := by
          rw [hm, hX]; gcongr; exact sub_le_self _ (Nat.cast_nonneg _)
        _ = 1000*C*(S.L*n) := by rw [← heq]; ring
        _ ≤ _ := hr'
    · rw [Target.N, hi, hm]
      change _ ≤ (S.s : ℝ)
      linarith only [cost, hH, hX, bits_nonneg X, mul_le_mul_of_nonneg_left qhi hn0]
  · refine ⟨hB, by unfold epsilon; positivity, rankOK (T := T) hm.ge mass, ?_,
      le_rfl, habs, hcost, cellsOK hc0.le (Nat.cast_nonneg S.s) mass le_rfl ?_⟩
    · exact (add_le_add (add_le_add (log_le_bits H) (log_le_bits X)) le_rfl).trans cost
    · change bits H ≤ (e + S.L*n - save)*b + save*b
      linarith only [hH, bits_upper hU]

lemma eventual_state (a : ℝ) :
    ∀ᶠ s : ℝ in atTop, a * logb 2 s + 2 ≤ s := by
  have h := Real.isLittleO_logb_id_atTop (b := 2)
  filter_upwards [(h.const_mul_left a).bound (show (0:ℝ) < 1/2 by norm_num),
    eventually_ge_atTop 4] with s hs h4
  rw [id_eq, Real.norm_of_nonneg (show 0 ≤ s by linarith)] at hs
  linarith [le_trans (le_abs_self _) hs]

public theorem assemblyStep [SensorStrong] : NoPlay := by
  intro p hp ρ ℓ Cell ι dC fC dI fI a B L D e save hB hd hDL hmax hgap
  let n := ((card Cell * card ι : ℕ) : ℝ)
  let C := max 10 (2*n)
  let R := max C (1000*C*(L*n))
  refine ⟨epsilon C R, by unfold epsilon; positivity, ?_⟩
  intro t F _
  have hf : 0 < density F := inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  let s (k : ℕ) := (⟨a, B, L, k⟩ : Scale ℓ).s
  have hs : Tendsto s atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ℓ.2.one_lt
  have hr : Tendsto (fun k => (s k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  filter_upwards [
    hs.eventually (eventually_ge_atTop 2),
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hr).eventually
      (eventually_ge_atTop (10000*C)),
    hr.eventually (eventual_state (e+2*(L*n))),
    hr.eventually (eventually_ge_atTop R),
    hr.eventually (eventually_ge_atTop (R^100 + 2*t + 12)),
    hr.eventually (eventually_ge_atTop ((2*R^100*(1+2*t) + t)/density F + t))
    ] with k hs hb hstate hsize habs hcost
  exact tuned hB hd hDL.le (show n = _ from Nat.cast_mul ..)
    (show (save:ℝ) ≤ L*n by unfold n; exact_mod_cast hmax)
    (by unfold n; exact_mod_cast hgap)
    (le_max_left ..) (le_max_right ..) (le_max_left ..) (le_max_right ..)
    hs hb hstate hsize habs ((div_le_iff₀ hf).mp (le_sub_iff_add_le.mpr hcost))

end OAI.NumberTheory.Transcendence.Exponential.Transport.NoPlay
