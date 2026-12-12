module

public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# Arithmetic transfer in the sensor

We implement all the rules of the single-gate game from just the multiplicity core.
Work in dual form: we keep one integral functional fixed. Defeat of a gate will
mean it passes all the corresponding multiplicity tests after restriction to target
size, with allowed rank corrections.

* Field passage and closedness are free, because parameters can be moved polynomially.
* The arithmetic transfer rule is now the split-power step with multiplicity as fuel.
  To avoid any dependence on raw format sizes or heights of test parameters:
  (1) after fixing the gate we can sparsify the restriction (even if other
  continuations don't implement the same restrictions anymore!); and
  (2) it suffices to test on roots of unity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual MatrixApprox

namespace Impl
variable {p q : Ports} {K L : Type} {n : ℕ} {f : (Fin n → q.Index) → ℤ}
  {θ θ' r r' : ℝ}

lemma asFn_map (A : Gate q K) (φ : K → L) :
    φ ∘ A.asFn = Gate.asFn (p := q) (A.map φ) := rfl

lemma restrict_map_twice {R : Type} (g : Restr p q K) (φ : K → L) (ψ : L → R) :
    (g.map φ).map ψ = g.map (ψ ∘ φ) := rfl

section
variable [Field K] [Field L] {M X : Gate p K}

/-- Defeat = vanishing against all tests. -/
def Loses (f : (Fin n → q.Index) → ℤ) (θ r : ℝ) (M : Gate p K) : Prop :=
  ∀ (g : Restr p q K) (X : Gate q K), LowRank r X →
    ∀ B : Gate q K, PairVanishes f θ (Gate.asFn (g.act M + X)) B.asFn

lemma Loses.mono (h : Loses f θ' r' M) (hθ : θ ≤ θ') (hr : r ≤ r') :
    Loses f θ r M :=
  fun g X hX B => (h g X (hX.mono hr) B).mono hθ

lemma Loses.restrict (h : Loses f θ r M) {p' : Ports} (g : Restr p p' K) :
    Loses f θ r (g.act M) := by
  intro k X hX
  rw [← Restr.comp_act]
  exact h _ _ hX

lemma Loses.add (h : Loses f θ (r+r') M) (hX : LowRank r' X) :
    Loses f θ r (M + X) := by
  intro g Y hY
  rw [Restr.act_add, add_assoc, add_comm _ Y]
  exact h _ _ (hY.add (g.act_lowRank hX))

open MvPolynomial

lemma loses_zcl (h : M.asFn ∈ zcl (Gate.asFn '' {N | Loses f θ r N})) :
    Loses f θ r M := by
  intro g Y hY B
  let P : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let a := Gate.asFn ((g.map C).act P + Y.map C)
  let b := Gate.asFn (p := q) (B.map (C (σ := p.Index)))
  have eva (N : Gate p K) : eval N.asFn ∘ a = Gate.asFn (g.act N + Y) := by
    have eC : eval N.asFn ∘ C = id := by ext; simp
    have eP : P.map (eval N.asFn) = N := by ext; simp [P, Gate.asFn]
    unfold a
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, Matrix.map_map, eC, eP]
    rfl
  have evb (x : p.Index → K) : eval x ∘ b = B.asFn := by ext; simp [b, Gate.asFn]
  rw [← eva, ← evb M.asFn]
  refine PairVanishes.of_zcl _ _ ?_ h
  rintro _ ⟨N,hN,rfl⟩
  rw [eva, evb]
  exact hN g Y hY B

/-- It suffices to use sparsified restrictions, rank factorizations of controlled
inner size, and replacement of all nonzero parameters by elements of an infinite
set in the ground field. -/
lemma loses_grid (φ : K →+* L) {S : Set K} (hS : S.Infinite)
    (h : ∀ (g : Restr p q L), g.AllSparse (Fintype.card q.Index) →
      ∀ m : ℕ, m ≤ Fintype.card (q.A × q.W) → (m : ℝ) ≤ r →
        ∀ (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L) (B : Gate q L)
          (z : L → K), z 0 = 0 → (∀ x, z x = 0 ∨ z x ∈ S) →
          PairVanishes f θ
            (Gate.asFn ((g.map z).act M + U.map z * V.map z))
            (Gate.asFn (p := q) (B.map z))) :
    Loses (p := p) f θ r (M.map φ) := by
  classical
  intro k Y hY B
  obtain ⟨g, eg, sg⟩ := k.exists_allSparse (M.map φ)
  obtain ⟨U,V,eY⟩ := factor_rank Y
  let z (x : L) : MvPolynomial L K := if x = 0 then 0 else MvPolynomial.X x
  have hp : PairVanishes f θ
      (Gate.asFn ((g.map z).act (M.map C) + U.map z * V.map z))
      (Gate.asFn (p := q) (B.map z)) := by
    apply PairVanishes.of_grid _ (fun _ => hS)
    intro x hx
    have em : (M.map C).map (eval x) = M := by ext; simp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
    apply h g sg _ Y.rank_le_card_width hY U V B _ (by simp [z])
    intro i
    by_cases hi : i = 0
    · left; simp [z, hi]
    · right; simpa [z, hi] using hx i
  have hv := hp.map (eval₂Hom φ id)
  have ez : eval₂Hom φ id ∘ z = id := by
    ext i
    by_cases hi : i = 0 <;> simp [z, hi]
  have em : (M.map C).map (eval₂Hom φ (id : L → L)) = M.map φ := by ext; simp
  rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
    restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map,
    ez] at hv
  rw [← eg, ← eY]
  exact hv

lemma low_prod {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) K) (V : Matrix (Fin m) (q.A × q.W) K)
    (hr : (m : ℝ) ≤ r) : LowRank r (U*V) :=
  (LowRank.mul U V).mono (by simpa)

lemma loses_map [Infinite K] (φ : K →+* L) :
    Loses (p := p) f θ r (M.map φ) ↔ Loses f θ r M := by
  constructor
  · intro h g Y hY B
    apply (PairVanishes.map_iff φ φ.injective).mp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map]
    exact h _ _ (hY.map φ) _
  · intro h
    apply loses_grid φ (Set.infinite_univ)
    intro g _ m _ hr U V B z _ _
    exact h _ _ (low_prod _ _ hr) _

end

/-! ## Estimates at one place -/

open Real (exp)
open Matrix

section
variable [NormedField K] {α β γ δ : Type} {c D a b : ℝ} {d : ℕ}

lemma small_kron {A : Matrix α β K} {B : Matrix γ δ K}
    (hA : MatSmall 0 A) (hB : MatSmall 0 B) : MatSmall 0 (A.kronecker B) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  exact (add_zero (0 : ℝ)) ▸ expbound_mul (hA i j) (hB k l)

lemma small_right [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall a A) (hB : MatSmall 0 B)
    (h : Restr.Sparse d B) : MatSmall (c * D + a) (A*B) := by
  obtain ⟨s,hs,h⟩ := h.exists_rows
  intro i j
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ s)]
  · apply hc.sum ((Nat.cast_le.mpr hs).trans hd)
    intro k _
    simpa only [add_zero] using expbound_mul (hA i k) (hB k j)
  · intro k _ hk
    rw [h k hk, mul_zero]

lemma small_left [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall b B)
    (h : Restr.Sparse d A) : MatSmall (c * D + b) (A*B) := by
  simpa using (small_right hc hd hB.transpose hA.transpose h.transpose).transpose

lemma small_prod [Fintype β] (hc : ArchCost K c) (hd : (Fintype.card β : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall 0 B) :
    MatSmall (c * D) (A*B) := by
  intro i j
  rw [Matrix.mul_apply, ← add_zero (c*D), ← add_zero (0 : ℝ)]
  exact hc.sum (by simpa) (fun k _ => expbound_mul (hA i k) (hB k j))

lemma small_map {z : L → K} (hz : ∀ x, ‖z x‖ ≤ exp 0) (A : Matrix α β L) :
    MatSmall 0 (A.map z) := fun _ _ => hz _

variable [Zero L] {z : L → K} {g : Restr p q L} {N : Gate p K}

lemma small_res (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    (hN : MatSmall a N) :
    MatSmall (c*(4*D) + a) ((g.map z).act N) := by
  have hd₂ : ((d*d : ℕ) : ℝ) ≤ exp (D+D) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hd hd (Nat.cast_nonneg _) (Real.exp_pos _).le
  have sg' := sg.map hz₀
  have hcb := small_kron (small_map hz g.c) (small_map hz g.b)
  have haw := small_kron (small_map hz g.a) (small_map hz g.w)
  rw [show c*(4*D)+a = c*(D+D)+(c*(D+D)+a) by ring]
  exact small_right hc hd₂ (small_left hc hd₂ hcb hN (sg'.c.kronecker sg'.b)) haw
    (sg'.a.kronecker sg'.w)

lemma small_input (hc : ArchCost K c) (hD : 0 ≤ D) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L)
    (hm : (m : ℝ) ≤ exp D)
    (ha : 0 ≤ a) (hN : MatSmall a N) :
    MatSmall (c*(1+4*D) + a) ((g.map z).act N + U.map z * V.map z) := by
  have h₁ := small_res hc hd sg hz₀ hz hN
  have h₂ := small_prod hc (D := D) (by simpa) (small_map hz U) (small_map hz V)
  have hl : c*D ≤ c*(4*D) + a := by linarith [mul_nonneg hc.nonneg hD]
  rw [show c*(1+4*D)+a = c+(c*(4*D)+a) by ring]
  exact fun i j => hc.add (h₁ i j) (h₂.mono hl i j)

end

/-! ## Transfer -/

open Arith Arith.Emb

lemma root_short (v : Emb qbar) {z : L → qbar} (hz : ∀ x, z x = 0 ∨ IsOfFinOrder (z x)) (x : L) :
    ‖(v.cHom ∘ z) x‖ ≤ exp 0 := by
  rw [Real.exp_zero]
  rcases hz x with h | h
  · simp [h]
  · exact (v.cHom.toMonoidHom.isOfFinOrder h).norm_eq_one.le

lemma arch_scale (v : Emb qbar) (a : ℝ) : v.arch a = v.arch 1 * a := by
  unfold arch; split <;> simp

lemma loses_step {M : Gate p qbar} {H P : Emb qbar → ℝ}
    {D F : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hd' : (Fintype.card (q.A × q.W) : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : D + F + 4 + (1 + 4*D + mean qbar H) < (θ'-θ) * mean qbar P)
    (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
    (hstep : ∀ v : Emb qbar, 0 < P v →
      ∃ N : Gate p _, Loses f θ' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    Loses f θ r M := by
  suffices Loses (p := p) f θ r (M.map (RingHom.id _)) from this
  apply loses_grid _ (infinite_roots _)
  intro g sg m hm hr U V B z hz₀ hz
  have hm' := (Nat.cast_le.mpr hm).trans hd'
  have h0 (v : Emb qbar) : (v.cHom ∘ z) 0 = 0 := by simp [hz₀]
  have ein (v : Emb qbar) :
      v.cHom ∘ Gate.asFn ((g.map z).act M + U.map z * V.map z) =
        Gate.asFn ((g.map (v.cHom ∘ z)).act (M.map v.cHom) +
          U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)) := by
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map, Matrix.map_mul]
    rfl
  apply PairVanishes.step (θ' := θ') hn hd hf ((light_arch (1+4*D)).add hH) hP hP₀
  · intro v i
    rw [← Function.comp_apply (f := v.cHom), ein, arch_scale]
    exact small_input (ArchCost.emb v) hD hd sg (h0 v) (root_short v hz) U V hm'
      (hH₀ v) (hheight v) i.1 i.2
  · intro v i
    exact (root_short v hz _).trans (Real.exp_le_exp.mpr
      (add_nonneg (v.arch_nonneg (by positivity)) (hH₀ v)))
  · rw [mean_add, mean_arch]; exact hcost
  intro v hv
  obtain ⟨N,hN,herr⟩ := hstep v hv
  rw [ein]
  let k := g.map (v.cHom ∘ z)
  let X : Gate q _ := U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)
  let E := k.act (M.map v.cHom - N)
  refine ⟨E.asFn, ?_, fun t => ?_⟩
  · have he := small_res (ArchCost.emb v) hd sg (h0 v) (root_short v hz) herr
    have hl : v.arch 1 * (4*D) + -P v ≤ v.arch (1+4*D) + H v - P v := by
      rw [arch_scale _ (1+4*D)]
      linarith only [hH₀ v, v.arch_nonneg zero_le_one]
    exact fun i => he.mono hl i.1 i.2
  · have ee : Gate.asFn (k.act (M.map v.cHom) + X) - E.asFn =
        Gate.asFn (k.act N + X) := by
      change Gate.asFn (_ - k.act _) = _
      congr 1
      rw [k.act_sub]
      abel
    rw [ee]
    exact hN k X (low_prod _ _ hr) (B.map (v.cHom ∘ z) + t • E)

/-! ## Constants -/

lemma pow_le_exp {a : ℝ} (h : 0 ≤ a) : (2 : ℝ)^a ≤ exp a := by
  calc
    _ ≤ (exp 1)^a := Real.rpow_le_rpow (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) h
    _ = _ := by rw [← Real.exp_mul, one_mul]

def fuel (R t : ℝ) := (1+t) / R^6

lemma fuel_mono (R : ℝ) : Monotone (fuel R) := fun _ _ h =>
  div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma fuel_le {R t : ℝ} (hR : 10 ≤ R) (ht : t ≤ 1) : fuel R t ≤ 1 / R^5 := by
  have h : 0 < R := by linarith
  rw [fuel, div_le_div_iff₀ (by positivity) (by positivity), pow_succ R 5, one_mul, mul_comm _ R]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma fuel_cost {R L H P t t' : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) (hH : 0 ≤ H)
    (hc : R^100*(L+H) ≤ (t'-t)*P) :
    5*L + R^20*L + 4 + (1 + 4*(5*L) + H) < (fuel R t' - fuel R t)*P := by
  have h : 1 ≤ R := by linarith
  have hlo : 26 + R^20 ≤ R^94 := by
    apply le_trans _ (pow_le_pow_right₀ h (show 21 ≤ 94 by decide))
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ R^20 by positivity), one_le_pow₀ (n := 20) h]
  calc
    _ < R^94*(L+H) := by
      linarith only [hL, mul_le_mul_of_nonneg_right hlo (show 0 ≤ L by linarith),
        mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 94) h) hH]
    _ ≤ _ := by
      rw [fuel, fuel, ← sub_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hc]

lemma fuel_gain {R L : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) :
    5*L + R^20*L + 4 + 0 < fuel R 0 * (R^100*L) := by
  have h := fuel_cost hR hL (H := 0) le_rfl (P := R^100*L) (t := -1) (t' := 0) (by simp)
  rw [show fuel R (-1) = 0 by simp [fuel]] at h
  linarith only [hL, h]

/-! ## Separation -/

lemma loses_far {f : (Fin n → q.Index) → ℤ} {Y : Gate q ℤ} {M : Gate q ℂ}
    (h : Loses f θ 0 M)
    {D F P : ℝ} (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hne : splitDot f 0 Y.asFn Y.asFn ≠ 0)
    (hY : ∀ i j, |(Y i j : ℝ)| ≤ 1)
    (hP : 0 ≤ P) (hg : D + F + 4 + 0 < θ*P) :
    ¬ MatSmall (-P) (M - Y.map (Int.castRingHom ℂ)) := by
  have hv := h (Restr.id q ℂ) 0 LowRank.zero (Y.map (Int.castRingHom ℂ) - M)
  rw [Restr.id_act, add_zero] at hv
  have hne' : splitDot f 0 Y.asFn 0 ≠ 0 := by simpa [splitDot_zero] using hne
  intro herr
  exact PairVanishes.far hv hn hd hf (fun i => by rw [Real.exp_zero]; exact hY _ _) hne' hP hg
    (fun i => by rw [zero_sub, norm_sub_rev]; exact herr _ _)

end Impl

open Impl
open Real (exp)

/-- It remains to supply the core, independently of any place data. -/
public theorem Core.defender {s : Target} (hc : Core s) (hs : s.Admissible) :
    Nonempty (Defender s) := by
  obtain ⟨n, hn, f, hf, hne, hseam⟩ := hc
  have hR := hs.R_pos
  have hL := hs.L_pos
  have hD : 0 ≤ 5*s.L := by positivity
  have hd := hs.card_index.trans (pow_le_exp hD)
  have hd' := hs.card_columns.trans ((pow_le_exp (by positivity)).trans
    (Real.exp_le_exp.mpr (show 2*s.L ≤ 5*s.L by linarith)))
  have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
  exact ⟨{
    defeated := fun t => Loses f (fuel s.R t)
    mono := fun ht hr h => h.mono (fuel_mono _ ht) hr
    restrict := fun g h => h.restrict g
    add_rank := fun h => h.add
    map_iff := fun φ => loses_map φ
    of_mem_zcl := loses_zcl
    step := fun _ _ _ _ _ hH hP hH₀ hP₀ hcost =>
      loses_step hD hd hd' hn hf' hH hP hH₀ hP₀
        (fuel_cost hs.R_large hs.L_ge (Arith.Emb.mean_nonneg hH hH₀) hcost)
    terminal := fun ht hr h g _ hX B =>
      (hseam _ _ B (h.act g) (hX.mono hr)).mono (fuel_le hs.R_ge ht)
    good := by
      intro M h herr
      have hY (i j) : |(s.ideal ℤ i j : ℝ)| ≤ 1 := by
        simp only [Target.ideal, Matrix.of_apply]
        split <;> simp
      exact loses_far h hd hn hf' hne hY (by positivity) (fuel_gain hs.R_large hs.L_ge)
        (by rwa [s.map_ideal])
  }⟩

public theorem SensorStrong.assemblyStep [SensorCore] : SensorStrong :=
  ⟨fun s h => (SensorCore.core s h).defender h⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor
