module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.NumberTheory.Langlands.LFieldLocal

/-! The varying congruence level and the raw matrix alphabet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

open ArithmeticGeometry.Langlands

variable (m : Model ℓ)

private lemma bot_unram (v : FinPlace ℚ) : v.Unram (⊥ : GField) := by
  have h : Nat.card (⊥ : GField).G = 1 :=
    (GField.card_G _).trans LField.d_bot
  have : Subsingleton (⊥ : GField).G := (Nat.card_eq_one_iff_unique.mp h).1
  exact (GField.unram_iff _ v).mpr fun _ _ => Subsingleton.elim _ _

private lemma restrict_place (F : GField) (v : FinPlace F) (f : ℚ →+* F) :
    v.restrict f = place v.p :=
  FinPlace.ratEquiv.eq_symm_apply.mpr (v.p_restrict f)

lemma proj_frob (F : GField) (v : FinPlace F) (hu : v.ramIdx ℚ = 1) :
    IsConj (F.proj (fr v.p)) (v.arFrob ℚ) := by
  have h : LField.of (ClosureHom.id ℚ) ≤ F.toLField := by
    apply LField.ofEmb_le (algebraMap ℚ F)
    intro x
    exact DFunLike.congr_fun (show (F.emb.comp (algebraMap ℚ F)) = _ from Subsingleton.elim _ _) x
  have h' : ∃ τ, F.proj ((ClosureHom.id ℚ).galMap τ) = v.arFrob ℚ := by
    simpa only [ClosureHom.id_galMap_apply] using (F.surjective_proj (v.arFrob ℚ))
  obtain ⟨-, σ, eq⟩ := v.frobenius_label h hu h' _ (restrict_place F v _)
  rw [ClosureHom.id_galMap_apply, map_mul, map_mul, map_inv] at eq
  exact isConj_iff.mpr ⟨_, eq⟩

def F (M : ℕ) := m.rep.level (Packet.k M)
def step (M : ℕ) (p : Nat.Primes) := (m.F M).proj (fr p)

lemma carries (M : ℕ) : (m.F M).Carries (m.rep.red (Packet.k M)) :=
  m.rep.carries_level m.cont _

lemma level_unram [RedBounds] (M : ℕ) (v : FinPlace (m.F M)) (hp : v.p ∈ m.s.good) :
    v.ramIdx ℚ = 1 := by
  apply (FinPlace.unram_iff (restrict_place _ v _)).mp
  have e := RedBounds.unram_sup_level m.rep m.cont _ _ (Packet.k M) (bot_unram _) (m.unram hp)
  rw [bot_sup_eq] at e
  exact e

private lemma eventually_cost (c : ℝ) :
    ∀ᶠ M : ℕ in atTop, c * Packet.k M ≤ (M : ℝ) ^ 110 := by
  filter_upwards [((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)] with M h
  unfold Packet.k
  rw [show 110 = 10 + 100 from rfl, pow_add, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma level_disc [RedBounds] [PeriodRings] (hm : m.Valid) :
    ∀ᶠ M in atTop, log (NumberField.rootDiscr (m.F M)) ≤ (M : ℝ) ^ 110 := by
  obtain ⟨c, h⟩ := RedBounds.logRD_sup_level m.rep m.cont hm.geo.finitelyRamified ⊥
  filter_upwards [eventually_cost c, eventually_gt_atTop 0] with M b hM
  apply le_trans _ b
  specialize h (Packet.k M) (pow_pos hM _)
  rw [bot_sup_eq] at h
  have hn : (NumberField.discr (m.F M) : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero _
  rw [NumberField.rootDiscr_def, Int.cast_abs, log_rpow (abs_pos.mpr hn),
    mul_comm, ← div_eq_mul_inv]
  exact h

lemma level_degree :
    ∀ᶠ M in atTop, log (m.F M).d ≤ (M : ℝ) ^ 110 := by
  filter_upwards [eventually_cost ((m.k : ℝ) ^ 2 * log ℓ)] with M b
  refine le_trans (log_le_log (by exact_mod_cast (m.F M).d_pos)
    (Nat.cast_le (α := ℝ) |>.mpr (m.rep.d_level_le m.cont (Packet.k M)))) ?_
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, Nat.cast_pow]
  exact le_trans (le_of_eq (by ring : _ = (m.k : ℝ) ^ 2 * log ℓ * Packet.k M)) b

abbrev W (M : ℕ) := Word m.K (Packet.k M)
abbrev Wire := Fin m.n × Fin m.n

def red (M : ℕ) (x : m.E) := Word.red (Packet.k M) (m.φ x)

def mat (M : ℕ) : G →* Mat m.n (m.W M) :=
  (Word.mk (Packet.k M)).mapMatrix.toMonoidHom.comp m.R

theorem carries_mat (M : ℕ) : (m.F M).Carries (m.mat M) := by
  obtain ⟨f, _, hf⟩ := m.expands (Packet.k M)
  intro g h e
  exact (hf g).1.symm.trans ((congrArg f (m.carries M g h e)).trans (hf h).1)

def label (M : ℕ) := (m.carries_mat M).liftHom

lemma label_proj (M : ℕ) (g : G) : m.label M ((m.F M).proj g) = m.mat M g :=
  (m.carries_mat M).liftHom_proj g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
