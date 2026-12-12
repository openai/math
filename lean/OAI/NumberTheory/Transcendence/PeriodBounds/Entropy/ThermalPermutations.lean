module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ThermalDisplacement
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Keys to thermal permutations

At a temperature-calibrated wire, the thermal displacement under a
permutation keyed pointwise through j is bounded by that under a shear by j.
The constant doesn't care about the width of the calibration.
Uses the permutation identity of Rainbow.Lookup interpreted via stabilization,
up to gates acting as identity by the small-support property (so works also
for odd digits). Credit also OAI.NumberTheory.Transcendence.Schanuel.D.Control for the loop-cost construction;
credits as in D.Ripple.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Filter Topology Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

variable [Digit] {ι : Type} {m : ValuedScale ι}
variable {W : Safe m → Type*} [Wires W] [∀ X, MetricSpace (W X)] [IsometricGates W] [Nice W]
variable (R : TemperatureCalibration W)

variable {X : Safe m} (x : W X)
variable {b t : ℝ}

abbrev drag (b t : ℝ) (Y : Safe m) (f : ∀ i, X i → Perm (Y i)) :=
  dist (run (AdmissibleGate.perm (fun i => byKey (f i))) (x ⊠ R.heat Y b t)) (x ⊠ R.heat Y b t)

variable {Y Z V : Safe m} (f g : ∀ i, X i → Perm (Y i))

lemma drag_mul :
    R.drag x b t Y (f*g) ≤ R.drag x b t Y f + R.drag x b t Y g := by
  unfold drag
  let F : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (f i)
  let G : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (g i)
  have h : G ⨟ F = AdmissibleGate.perm (fun i => byKey ((f*g) i)) := by unfold G F; hatch!; intros; rfl
  rw [← h, run_seq, add_comm]
  exact (dist_triangle _ (run F (x ⊠ R.heat Y b t)) _).trans
    (add_le_add (dist_run F _ _).le le_rfl)

lemma drag_inv :
    R.drag x b t Y f⁻¹ = R.drag x b t Y f := by
  unfold drag
  let F : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (f i)
  have h : invG F = AdmissibleGate.perm (fun i => byKey (f⁻¹ i)) := by unfold F; hatch!; intros; rfl
  rw [← h, ← dist_run F, run_inv', dist_comm]

lemma drag_free (ny : Y.Neat) (h : b ≤ t) (p : ∀ i, Perm (Y i)) :
    R.drag x b t Y (fun i _ => p i) = 0 := by
  have e : (idG : X ⇝ X) ⨷ (AdmissibleGate.perm p : Y ⇝ Y) =
      AdmissibleGate.perm (fun i => byKey (fun _ => p i)) := by hatch!; intros; rfl
  rw [drag, ← e, run_par, run_id, R.run_heat ny _ h, dist_self]

lemma drag_extend (ny : Y.Neat) (nz : Z.Neat) (h : b ≤ t)
    (e : ∀ i, Y i × Z i ≃ V i) (p : ∀ i, X i → Perm (V i))
    (hp : ∀ i k a c, p i k (e i (a,c)) = e i (f i k a,c)) :
    R.drag x b t V p = R.drag x b t Y f := by
  let u := x ⊠ R.heat Y b t
  let F : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (f i)
  let P : X ◇ V ⇝ X ◇ V := AdmissibleGate.perm fun i => byKey (p i)
  let E : (X ◇ Y) ◇ Z ⇝ X ◇ V := assocG ⨟ (idG ⨷ AdmissibleGate.perm e)
  have he : run E (u ⊠ R.heat Z b t) = x ⊠ R.heat V b t := by
    unfold E u
    rw [run_seq, run_assoc, R.pack_heat ny nz h, run_par, run_id, R.run_heat (ny.pair nz) _ h]
  have nat : E ⨟ P = F ⨷ idG ⨟ E := by
    unfold E F P
    hatch!
    rintro i ⟨⟨k,a⟩,c⟩
    exact Prod.ext rfl (hp i k a c)
  change dist (run P _) _ = dist (run F u) u
  rw [← he, ← run_seq, nat, run_seq, dist_run, run_par, run_id]
  simp

lemma drag_eq_sparse (bad : ∀ i, Set (Y i))
    (h : Tendsto (fun i => (Nat.card (bad i) : ℝ) / Y.dim i) m.U (𝓝 0))
    (hs : ∀ i k a, a ∉ bad i → f i k a = g i k a) :
    R.drag x b t Y f = R.drag x b t Y g := by
  let F : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (f i)
  let G : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey (g i)
  let p (i : _) : Perm ((X ◇ Y) i) := (byKey (f i)).trans (byKey (g i)).symm
  have gate : AdmissibleGate.perm p ⨟ G = F := by
    unfold G F
    hatch!
    intro i z
    exact (byKey (g i)).apply_symm_apply (byKey (f i) z)
  unfold drag
  change dist (run F _) _ = dist (run G _) _
  rw [← gate, run_seq, R.perm_small p]
  apply squeeze_zero _ _ h
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) ((X ◇ Y).dim_pos i).le
  intro i
  have sub (k) (a) (hm : p i (k,a) ≠ (k,a)) : a ∈ bad i := by
    by_contra ha
    apply hm
    exact Prod.ext rfl (show (g i k).symm (f i k a) = a by rw [hs i k a ha, symm_apply_apply])
  have card : Nat.card {z // p i z ≠ z} ≤ Nat.card (X i × (bad i)) :=
    Nat.card_le_card_of_injective (fun z => (z.val.1,⟨z.val.2,sub _ _ z.prop⟩))
      (fun _ _ e => Subtype.ext (Prod.ext (Prod.mk.inj e).1
        (congrArg (fun k => (Prod.snd k).val) e)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := X i)] at card
  rw [show (X ◇ Y).dim i = X.dim i * Y.dim i from Frame.dim_prod X.toFrame Y.toFrame i,
    div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (Y.dim_pos i).le
  rw [div_le_iff₀' (X.dim_pos i)]
  simpa [Frame.dim] using (Nat.cast_le (α := ℝ)).mpr card

omit [Digit] in
lemma small_snd (bad : ∀ i, Set (Y i))
    (h : Tendsto (fun i => (Nat.card (bad i) : ℝ) / Y.dim i) m.U (𝓝 0))
    (Z : Safe m) :
    Tendsto (fun i => (Nat.card {z : (Z ◇ Y) i // z.2 ∈ bad i} : ℝ) / (Z ◇ Y).dim i)
      m.U (𝓝 0) := by
  apply h.congr
  intro i
  symm
  let e : {z : (Z ◇ Y) i // z.2 ∈ bad i} ≃ Z i × bad i :=
    ⟨fun z => (z.val.1,⟨z.val.2,z.prop⟩), fun z => ⟨(z.1,z.2.val),z.2.prop⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card (α := Z i),
    show (Z ◇ Y).dim i = Z.dim i * Y.dim i from Frame.dim_prod Z.toFrame Y.toFrame i]
  exact mul_div_mul_left _ _ (Z.dim_pos i).ne'

variable (P : Sites m)

private lemma exists_wide (M : ℕ) :
    ∃ F : Safe m, F.Neat ∧
      Tendsto (fun i => (M ^ P.length i : ℝ) / F.dim i) m.U (𝓝 0) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M Digit.prime.one_lt
  let U := Fin (Digit.val^n)
  have sz : Nat.card U = Digit.val^n := Nat.card_fin _
  refine ⟨P.row U, P.neat_row _, ?_⟩
  have h : (M : ℝ) / (Nat.card U) < 1 := by
    have := Alphabet.card_pos U
    apply (div_lt_one (by positivity)).mpr
    rw [sz]
    exact_mod_cast hn
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).comp P.large).congr ?_
  intro i
  rw [Function.comp_apply, div_pow]
  have w : Fintype.card ((P.row U) i) = Nat.card U ^ P.length i := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Fin (P.length i) → U) = _
    rw [Nat.card_fun, Nat.card_fin (P.length i)]
  rw [Frame.dim, w, Nat.cast_pow]

variable {J D : Type} [Alphabet J] [Alphabet D] [AddCommGroup J]
variable (key : ∀ i, X i → Fin (P.length i) → J)

private lemma bound_involution (h : b ≤ t) (σ : J → Perm D) (hs : ∀ j, (σ j)⁻¹ = σ j) :
    R.drag x b t (P.row D) (fun i k => piCongrRight fun a => σ (key i k a)) ≤
      4 * R.drag x b t (P.row J)
        (fun i k => @Equiv.subRight (Fin (P.length i) → J) _ (key i k)) := by
  obtain ⟨M,hm⟩ := Toll.ripple_dense σ hs
  obtain ⟨F,nF,large⟩ := exists_wide P M
  choose r v u bad hsmall hd using fun i => hm (P.length i) (F i)
  have small : Tendsto (fun i => (Nat.card (bad i) : ℝ) / F.dim i) m.U (𝓝 0) :=
    squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (F.dim_pos i).le)
      (fun i => div_le_div_of_nonneg_right (by exact_mod_cast (hsmall i).le) (F.dim_pos i).le) large
  let J' := P.row J
  let D' := P.row D
  let V := J' ◇ D' ◇ F
  have nV : V.Neat := (P.neat_row J).pair ((P.neat_row D).pair nF)
  let σ' (i) (k : X i) : Perm (D' i) := piCongrRight fun a => σ (key i k a)
  let S (i) (k : X i) : Perm (V i) :=
    prodCongr (@Equiv.subRight (Fin (P.length i) → J) _ (key i k)) (.refl _)
  let goal (i) (k : X i) : Perm (V i) := prodCongr (.refl _) (prodCongr (σ' i k) (.refl _))
  let G := ∀ i, X i → Perm (V i)
  let W₀ : G := Toll.ripple (fun i _ => r i) S (fun i _ => v i) (fun i _ => u i)
  calc
    _ = R.drag x b t V goal := by
      symm
      exact R.drag_extend x _ (P.neat_row D) ((P.neat_row J).pair nF) h
        (fun _ => (prodAssoc ..).symm.trans <|
          (prodCongr (prodComm ..) (.refl _)).trans (prodAssoc ..)) goal (by intros; rfl)
    _ = R.drag x b t V W₀ := by
      symm
      refine R.drag_eq_sparse x W₀ goal (fun i => {z | z.2.2 ∈ bad i}) ?_ ?_
      · exact small_snd (Y := D' ◇ F) _ (small_snd bad small D') J'
      · rintro i k ⟨c,d,z⟩ good
        exact hd i (key i k) c d z good
    _ ≤ 4 * R.drag x b t V S := Toll.ripple_le _ (R.drag_mul x) (R.drag_inv x)
      _ S _ _ (R.drag_free x nV h _) (R.drag_free x nV h _) (R.drag_free x nV h _)
    _ = _ := congrArg (4 * ·) (R.drag_extend x _ (P.neat_row J) ((P.neat_row D).pair nF)
      h (fun _ => .refl _) S (by intros; rfl))

/-- A thermal permutation estimate uniform in the label sets X,J,D. -/
theorem lookup (h : b ≤ t) (σ : J → Perm D) :
    R.drag x b t (P.row D) (fun i k => piCongrRight fun a => σ (key i k a)) ≤
      8 * R.drag x b t (P.row J)
        (fun i k => @Equiv.subRight (Fin (P.length i) → J) _ (key i k)) := by
  choose a c hac ha hc using fun j => Toll.factor (σ j)
  let send (p : J → Perm D) (i) (k : X i) : Perm ((P.row D) i) :=
    piCongrRight fun m => p (key i k m)
  have ha := R.bound_involution x P key h a ha
  have hc := R.bound_involution x P key h c hc
  have fac : send σ = send a * send c := by
    funext i k
    apply Equiv.ext
    intro y
    funext m
    exact DFunLike.congr_fun (hac (key i k m)).symm _
  change R.drag x b t (P.row D) (send σ) ≤ _
  rw [fac]
  apply (R.drag_mul x _ _).trans
  unfold send
  linarith

end OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
