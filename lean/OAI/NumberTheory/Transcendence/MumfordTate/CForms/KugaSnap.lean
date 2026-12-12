module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaPrimitive
public import OAI.NumberTheory.Transcendence.Geo.Betti.SmoothCover

/-!
# Transporting Kuga–Sato integration under coefficient automorphisms

For Eichler companions `g`, `h` of a cusp form `f` under σ
(i.e. discrepancy transport), coefficients x, y, we have

  σ [peak(f)] = x [peak(g)] + y conj [peak(h)]

as smooth singular cohomology classes on the open Kuga–Sato variety.
In particular σ here acts on ordinary Betti coefficients.

Proof: use the cover primitive formula in `Primitive` and compare
the two sides recursively via `Betti.Snap`. The affine discrepancy
transformation ensures the bridge coefficients transform *linearly*.
Contracting produces a deck-invariant cochain; descending this
witnesses the desired equality.
-/

public section
noncomputable section

open CongruenceSubgroup MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open MixedTate.Elliptic KCover Analytic Form Eichler Betti Betti.Snap

variable {n M : ℕ}

namespace Snapping

section contract

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  (σ : ℂ →+* ℂ)

def run (a : Fin n → Pair X) : Bridge σ X :=
  (tupleProd fun i => attach σ (a i)) unit

lemma forms_run (a : Fin n → Pair X) :
    forms (run σ a) = tupleProd (fun i => dPair (a i)) := by
  induction n with
  | zero =>
    rw [run, tupleProd_zero, tupleProd_zero]
    exact forms_unit
  | succ n ih =>
    rw [run, tupleProd_succ, tupleProd_succ]
    change forms (attach σ _ (run σ _)) = _
    rw [forms_attach, ih]

lemma pull_run (p : C(Y, X)) (hp : ∀ x, SmoothAt p x) (a : Fin n → Pair X) :
    pullBridge p hp (run σ a) = run σ (fun i => pullPair p hp (a i)) := by
  induction n with
  | zero =>
    rw [run, run, tupleProd_zero, tupleProd_zero]
    exact pull_unit ..
  | succ n ih =>
    rw [run, run, tupleProd_succ, tupleProd_succ]
    change pullBridge p hp (attach σ _ (run σ _)) = _
    rw [pull_attach, ih]
    rfl

variable (a : Index n → Pair X) (u : Fin n → Fin 2 → Pair X)

def contract : Bridge σ X :=
  ∑ b, attach σ (a b) (run σ fun i => u i (b i))

lemma forms_contract :
    forms (contract σ a u) = tensorSum (fun b => dPair (a b)) (fun i j => dPair (u i j)) := by
  simp [contract, forms_attach, forms_run, tensorSum]

lemma contract_eq :
    contract σ a u =
      tensorSum (fun b => attach σ (a b)) (fun i j => attach σ (u i j)) unit := by
  erw [tensorSum, AddMonoidHom.finsetSum_apply]
  rfl

lemma pull_contract (p : C(Y, X)) (hp : ∀ x, SmoothAt p x) :
    pullBridge p hp (contract σ a u) =
      contract σ (fun b => pullPair p hp (a b)) (fun i j => pullPair p hp (u i j)) := by
  simp [contract, pull_attach, pull_run]

lemma invariant (p : C(X, X)) (hp : ∀ x, SmoothAt p x)
    (m : Fin 2 → Fin 2 → ℤ)
    (ha : ∀ b, ∃ c : ℂ, pullPair p hp (a b) =
      (∑ t, (∏ i, m (b i) (t i)) • a t) + discrepancy σ c)
    (hu : ∀ i j, ∃ c : Fin 2 → ℂ,
      ∑ k, m k j • (pullPair p hp (u i k) - discrepancy σ (c k)) = u i j) :
    pullBridge p hp (contract σ a u) = contract σ a u := by
  rw [pull_contract, contract_eq, contract_eq]
  refine DFunLike.congr_fun (tensorSum_transform (fun _ => m) ?_ ?_) _
  · intro b
    obtain ⟨c, h⟩ := ha b
    simp only [h, map_add, map_sum, map_zsmul, attach_discrepancy, add_zero]
  · intro i j
    obtain ⟨c, h⟩ := hu i j
    simpa only [map_sum, map_zsmul, map_sub, sub_zero, attach_discrepancy] using congrArg (attach σ) h

end contract

def deck (δ : Deck M n) : C(KCover n, KCover n) :=
  ⟨δ.act, continuous_iff_continuousAt.mpr fun w => (δ.regAt_act (k := .smooth) w).continuousAt⟩

lemma deck_smooth (δ : Deck M n) (w) : SmoothAt (deck δ) w := δ.regAt_act _

section

variable (σ : ℂ →+* ℂ)
  (a b : Index n → Form UpperHalfPlane)

def packetBridge : Bridge σ (KCover n) :=
  contract σ (fun t => (base n (a t), base n (b t))) (fun i j => (XForm i j, XForm i j))

lemma forms_packetBridge :
    forms (packetBridge σ a b) =
      (total (fun t => d (a t)), total (fun t => d (b t))) := by
  rw [packetBridge, forms_contract]
  apply Prod.ext
  · change RingHom.fst _ _ (tensorSum ..) = _
    rw [map_tensorSum]
    change tensorSum (fun t => d (base n (a t))) dX = _
    simp only [d_base]
    rfl
  · change RingHom.snd _ _ (tensorSum ..) = _
    rw [map_tensorSum]
    change tensorSum (fun t => d (base n (b t))) dX = _
    simp only [d_base]
    rfl

def Law (γ : SL(2,ℤ)) (a : Index n → Form UpperHalfPlane) (c : Index n → ℂ) : Prop :=
  ∀ t, mobiusPull γ (a t) =
    (∑ s : Index n, (∏ i, γ (t i) (s i)) • a s) + algebraMap ℂ _ (c t)

lemma pull_packetBridge (δ : Deck M n) (c : Index n → ℂ)
    (ha : Law δ.γ a c) (hb : Law δ.γ b (σ ∘ c)) :
    pullBridge (deck δ) (deck_smooth δ) (packetBridge σ a b) =
      packetBridge σ a b := by
  refine invariant _ _ _ _ _ δ.γ ?_ ?_
  · intro t
    refine ⟨c t, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
      change δ.actPull (base n (a t)) = _
      rw [Deck.actPull, pull_base _ _ δ.fst_act, ha, map_add, map_sum, AlgHom.commutes]
      simp only [map_zsmul]
      rfl
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
      change δ.actPull (base n (b t)) = _
      rw [Deck.actPull, pull_base _ _ δ.fst_act, hb, map_add, map_sum, AlgHom.commutes]
      simp only [map_zsmul]
      rfl
  · intro i j
    have hi := pull_XForm _ (fun w => δ.regAt_act w) δ.fst_act
      (fun i k => (δ.shift i k : ℝ)) δ.snd_act i j
    simp only [Complex.ofReal_intCast, Int.cast_smul_eq_zsmul] at hi
    refine ⟨fun k => δ.shift i k, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, discrepancy]
      exact hi
    · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, discrepancy, map_intCast σ]
      exact hi

end

section

variable {γ : SL(2,ℤ)} {a b : Index n → Form UpperHalfPlane} {c c' : Index n → ℂ}

lemma Law.add (ha : Law γ a c) (hb : Law γ b c') :
    Law γ (fun t => a t + b t) (fun t => c t + c' t) := by
  intro t
  simp only [map_add, ha t, hb t, smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma Law.smul (ha : Law γ a c) (x : ℂ) :
    Law γ (fun t => x • a t) (fun t => x * c t) := by
  intro t
  simp only [map_smul, ha t, smul_add, Finset.smul_sum, smul_comm x (_ : ℤ)]
  rw [map_mul, ← Algebra.smul_def]

lemma Law.conjugate (ha : Law γ a c) :
    Law γ (fun t => bar (a t)) (fun t => conj (c t)) := by
  intro t
  dsimp only
  rw [show mobiusPull γ (bar _) = bar (mobiusPull γ (a t)) from (bar_pull _).symm, ha]
  simp only [map_add, map_sum, map_zsmul, bar_algebraMap]

lemma law_A [NeZero M] (f : SF n M) (hγ : γ ∈ Gamma1 M) :
    Law γ (A f) (coc f γ) := by
  intro t
  rw [mobiusPull_A _ _ hγ]
  simp only [rep, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end
end Snapping

open Snapping

variable (S : Model M)

def coverMap (n : ℕ) : C(KCover n, (S.kuga n).pt Qc) :=
  ⟨S.unif, continuous_iff_continuousAt.mpr fun w => (S.chart_unif w).continuousAt⟩

lemma coverMap_smooth (n : ℕ) : IsSmoothCover (coverMap S n) := by
  refine .of_deck (S.surj_unif n) S.chart_unif ?_
  intro x y h
  obtain ⟨δ, hδ⟩ := S.unif_eq_iff.mp h
  exact ⟨deck δ, (deck δ).continuous, funext (S.unif_deck δ), hδ⟩

variable (σ : ℂ →+* ℂ) (f g h : SF n M)

theorem integration_transport (x y : ℂ)
    (law : ∀ γ ∈ Gamma1 M, ∀ b : Index n,
      σ (coc f γ b) = x * coc g γ b + y * conj (coc h γ b))
    (i : ℤ) :
    (postMap σ _).H i (integralClass i (peak S f)) =
      x • integralClass i (peak S g) + y • integralClass i (bar (peak S h)) := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  have hcl : d (bar (peak S h)) = 0 := by rw [d_bar, d_peak, map_zero]
  rw [← integralClass_smul _ (d_peak S g), ← integralClass_smul _ hcl,
    ← integralClass_add _ (by simp) (by rw [map_smul, hcl, smul_zero])]
  refine integralClass_descent (coverMap_smooth S n)
    (packetBridge σ (A f) (fun t => x • A g t + y • bar (A h t))) (d_peak ..)
    (by rw [map_add, map_smul, map_smul, d_peak, hcl, smul_zero, smul_zero, add_zero]) ?_ ?_ _
  · rw [forms_packetBridge]
    change _ = (S.unifPull (peak S f), S.unifPull (_ + _))
    have hp : S.unifPull (bar (peak S h)) = bar (S.unifPull (peak S h)) :=
      (bar_pull _).symm
    rw [map_add, map_smul, map_smul, hp, pull_peak, pull_peak, pull_peak,
      topCover_eq f, topCover_eq g, topCover_eq h, bar_total]
    simp only [map_add, map_smul, d_bar]
    rw [← map_smul total, ← map_smul total, ← map_add total]
    rfl
  · intro v w hv
    obtain ⟨δ, hδ⟩ := S.unif_eq_iff.mp hv
    refine ⟨deck δ, deck_smooth δ, funext (S.unif_deck δ), hδ,
      pull_packetBridge _ _ _ _ _ (law_A _ δ.mem) ?_⟩
    intro t
    dsimp only [Function.comp_apply]
    rw [law _ δ.mem]
    exact ((law_A g δ.mem).smul x).add ((law_A h δ.mem).conjugate.smul y) t

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
