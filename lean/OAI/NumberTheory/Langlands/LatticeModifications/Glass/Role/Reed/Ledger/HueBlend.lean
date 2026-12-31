module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger.HueRoot
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.HueMark

/-!
# Flicker agreement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

variable {L : Reed X b a N D n} {δ : ℝ} (M : L.Ledger δ)

lemma agreement (t) (g : D.Key) {ε : ℝ} (he : 0 < ε) :
    On N U n fun i m => ∀ s, 0 ≤ s →
      |flicker (M.flame t g i m) (v.width i * D.H) s / X.cash b (cheap a t) i -
        flicker (M.flame 0 g i m) (v.width i * D.H) s / X.cash b (cheap a 0) i| ≤ ε := by
  by_cases gz : g.val = 0
  · have eq : g = D.keys.root := Subtype.ext gz
    subst g
    have hp := half_pos (half_pos he)
    filter_upwards [M.base t hp, M.base 0 hp] with i h h' m hm s hs
    refine flicker_test (mul_pos (v.width_pos i) D.Hpos) (fun u hu => ?_) hs
    exact (abs_sub_le _ _ _).trans ((add_le_add (h m hm u hu)
      ((abs_sub_comm ..).le.trans (h' m hm u hu))).trans (le_of_eq (by ring)))
  obtain ⟨κ, kp, hk⟩ := M.tailCard g
  have fp := X.factor_pos (cheap a t)
  let η := (ε/2 * D.H * X.factor (cheap a t)) / (D.P * κ)
  have hp := D.Hpos
  have pp := D.Ppos
  have ep : 0 < η := by unfold η; positivity
  filter_upwards [L.tinted t ep, hk] with i h hk m hm s hs
  refine flicker_test (mul_pos (v.width_pos i) D.Hpos) ?_ hs
  intro u hu
  let l := tail (M.list i m) g
  let x (t) := rk (dunk u (l.sup (Mark.item t)))
  simp only [flame, ite_eq_right gz, sup_bot_eq]
  rw [X.cash_scale b (cheap a t), show cheap a 0 = 0 from Pi.single_zero _]
  change |x t / (X.buck b i * _) - x 0 / X.buck b i| ≤ _
  have bp := X.buck_pos b i
  rw [show x 0 / X.buck b i =
      X.factor (cheap a t) * x 0 / (X.buck b i * X.factor (cheap a t)) by field_simp,
    ← sub_div, abs_div, abs_of_pos (mul_pos bp fp), div_le_iff₀ (mul_pos bp fp)]
  refine (h m hm l u hu).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hk m hm)
    (mul_nonneg ep.le (mul_nonneg (v.width_pos i).le pp.le))).trans ?_
  unfold η
  exact le_of_eq (by field_simp)

open Crystal.Singer

lemma tune :
    On N U n fun i m =>
      ∃ z ∈ Set.Icc 0 (D.scale.need * (v.width i * D.H)), ∃ p ∈ D.scale.book,
        ∀ t ∈ D.launches,
          Plucked (fun g => crop (v.width i * D.H) (dunk z (M.flame t (D.keys.press g) i m)))
            (D.pad * X.cash b (cheap a t) i) p := by
  filter_upwards [M.root_flicker 0 D.scale.pos, eventually_all.2 (fun t : D.Launch =>
      eventually_all.2 (fun g => M.agreement t g (div_pos D.scale.pos (by norm_num : (0:ℝ) < 3))))]
    with i bound alike m hm
  obtain ⟨z, hz, p, hp, pl⟩ := D.scale.choose (one_pos.trans D.pad_gt).le
    (mul_pos (v.width_pos i) D.Hpos)
    (fun t : D.Launch => X.cash b (cheap a t) i) (fun _ => cash_pos ..)
    (fun t g => M.flame t g i m) (fun t => M.anti t i m)
    D.start (bound m hm) (fun t g => alike t g m hm)
  exact ⟨_, hz, _, hp, fun t ht => pl ⟨t, ht⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger
