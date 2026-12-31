module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Seed
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Profiles
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Profiles in the scalar cells

A profile in the fixed shell is eventually admissible as we advance
the Frobenius stage. Its scalar restriction is constant across
all stages where admissible. This defines `zval` at each width.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN WeightMonodromy.MT Analysis.Langlands.Square Filter MeasureTheory
open Arrows.Scene.Windows
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {m : Mode}
variable {s h : ℝ} {k l : ℕ} {f g : Image}

public section

theorem rays_shell (p : ℕ) [Fact p.Prime] (s : ℝ) :
    rays.real (Prod.snd ⁻¹' shell p s) = Real.log p := by
  rw [← Set.univ_prod, measureReal_def, rays_band, shell, Real.volume_Ico,
    add_sub_cancel_left, ENNReal.toReal_ofReal (log_prime_pos p).le]

theorem integral_flat (p : ℕ) [Fact p.Prime] (s h : ℝ) :
    ∫ x, flat p s h x ∂rays = Real.log p * max 0 h := by
  rw [flat, integral_indicator ((measurableSet_shell p s).preimage measurable_snd),
    setIntegral_const, rays_shell, smul_eq_mul]

/-- Admissible in scalar stage j. -/
abbrev On (m : Mode) (p : ℕ) [Fact p.Prime] (l : ℕ) (j : ℤ) (f : Image) :=
  WFit m (seed p) l (shiftTo p j f)

variable {j : ℤ}

omit [Fact p.Prime] in
theorem Valid.shifted (hf : Valid p s h f) (j : ℤ) :
    TopLE (shiftTo p j f) (max 0 h) :=
  hf.top.slide _

theorem On.fit (hf : On m p l j f) (A : Sample p 1) :
    WFit m A l (shiftTo p j f) :=
  WFit.incl hf (seed_le p A)

theorem Valid.on (hf : Valid p s h f) {A : Sample p 1}
    (fit : WFit m A l (shiftTo p j f)) : On m p l j f :=
  Fits.of_mask (hf.toMask.slide _)
    (by rw [width_seed]; exact (narrow_shell p s).translate _) fit.energy

theorem Valid.ready (hf : Valid p s h f) (m : Mode) (l : ℕ) :
    ∀ᶠ j : ℤ in atTop, On m p l j f := by
  obtain ⟨z, -, hz⟩ := hf.toFrame.energy_bound
  have ht : Tendsto (fun j : ℤ => Real.exp (j * Real.log p)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_intCast_atTop_atTop.atTop_mul_const (log_prime_pos p))
  filter_upwards [(ht.const_div_atTop z).eventually
    (gt_mem_nhds (stackBudget_pos p l))] with j hj
  exact Fits.of_mask (hf.toMask.slide _)
    (by rw [width_seed]; exact (narrow_shell p s).translate _)
    (fun _ => (hz.slide _).enlarge hj.le)

theorem shiftTo_add (p : ℕ) (j : ℤ) (k : ℕ) (f : Image) :
    shiftTo p (j+k) f = slide (k * Real.log p) (shiftTo p j f) := by
  rw [shiftTo, shiftTo, slide_slide, Int.cast_add, Int.cast_natCast, add_mul, add_comm]

theorem On.add (hf : On m p l j f) (k : ℕ) : On m p l (j+k) f := by
  rw [On, shiftTo_add]
  exact WFit.frob hf k

theorem On.of_le (hf : On m p l j f) (hg : Frame g) (e : g ≤ᵐ[rays] f) :
    On m p l j g :=
  Fits.of_le hf (hg.slide _) (slide_mono _ e)

end

variable [Env] {B : Bank} [B.Radial] (O : Optic B p m)

local notation "S" => B.geo.socket

private def tailValue {X : Type} [Bot X] (u : ℤ → X) : X := by
  classical
  exact if h : ∃ x, ∀ᶠ j in atTop, u j = x then h.choose else ⊥

omit [Env] in
private theorem tailValue_eq {X : Type} [Bot X] {u : ℤ → X} {x}
    (h : ∀ᶠ j in atTop, u j = x) : tailValue u = x := by
  rw [tailValue, dite_eq_left (Exists.intro x h)]
  have H : ∃ x, ∀ᶠ j in atTop, u j = x := ⟨x,h⟩
  obtain ⟨_,ha,hb⟩ := (H.choose_spec.and h).exists
  exact ha.symm.trans hb

public section

/-- Profile subobject in the scalar cell. -/
def zval (l : ℕ) (h : ℝ) (f : Image) :=
  tailValue (fun j => note O l h (shiftTo p j f))

variable [O.Radial] {j : ℤ}

theorem zval_eq (hf : Valid p s h f) (fit : On m p l j f) :
    zval O l h f = note O l h (shiftTo p j f) := by
  refine tailValue_eq ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = j+n := ⟨(i-j).toNat, by omega⟩
  rw [shiftTo_add, note_slide O n fit (hf.shifted j)]

theorem read_zval (hf : Valid p s h f) (fit : On m p l j f) (A : Sample p 1) :
    (restrict B A l h).push (aux O A l h (shiftTo p j f)) = zval O l h f := by
  rw [restrict_aux O A fit (hf.shifted j), zval_eq O hf fit]

theorem len_zval (l : ℕ) (hf : Valid p s h f) :
    (len (S).W.D).sb (zval O l h f) = l * ∫ x, f x ∂rays := by
  obtain ⟨j, hj⟩ := (hf.ready m l).exists
  rw [zval_eq O hf hj, len_note O hj (hf.shifted j), integral_slide]

theorem zval_zero (l : ℕ) (h : ℝ) : zval O l h 0 = ⊥ :=
  tailValue_eq (.of_forall fun _ => note_zero O l h)

omit [Env] in
theorem rate_z (B : Bank) [B.Radial] (p : ℕ) [Fact p.Prime] (l : ℕ) :
    rate B.geo (.ofFinite (Z p l)) = l * Real.log p := by
  rw [B.physicalRad]
  change Real.log (Nat.card (ZMod (p^l))) = _
  rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem zval_flat (l : ℕ) (s h : ℝ) : zval O l h (flat p s h) = ⊤ := by
  apply (len_faithful _).sb_eq le_top
  rw [len_zval O l (valid_flat p s h), integral_flat, Length.sb_top, (S).len_cell, rate_z]
  ring

theorem zval_mono (l : ℕ) (hf : Valid p s h f) (hg : Valid p s h g) (e : f ≤ᵐ[rays] g) :
    zval O l h f ≤ zval O l h g := by
  obtain ⟨j, hf', hg'⟩ := ((hf.ready m l).and (hg.ready m l)).exists
  rw [zval_eq O hf hf', zval_eq O hg hg']
  exact note_mono O hf' hg' (hg.shifted j) (slide_mono _ e)

theorem zval_sup (l : ℕ) (hf : Valid p s h f) (hg : Valid p s h g) :
    zval O l h (f ⊔ g) = zval O l h f ⊔ zval O l h g := by
  obtain ⟨j, hf', hg', hs⟩ :=
    ((hf.ready m l).and ((hg.ready m l).and ((hf.sup hg).ready m l))).exists
  rw [zval_eq O hf hf', zval_eq O hg hg', zval_eq O (hf.sup hg) hs]
  exact note_sup O hf' hg' hs (hf.shifted j) (hg.shifted j)

theorem zval_inf (l : ℕ) (hf : Valid p s h f) (hg : Valid p s h g) :
    zval O l h (f ⊓ g) = zval O l h f ⊓ zval O l h g := by
  obtain ⟨j, hf', hg', hs⟩ :=
    ((hf.ready m l).and ((hg.ready m l).and ((hf.sup hg).ready m l))).exists
  have hi := hf'.of_le (hf.inf hg).toFrame (.of_forall fun _ => inf_le_left)
  rw [zval_eq O hf hf', zval_eq O hg hg', zval_eq O (hf.inf hg) hi]
  exact note_inf O hf' hg' hs (hf.shifted j) (hg.shifted j)

theorem drop_zval (l : ℕ) {a b t} (st : Step a b t) (hf : Valid p s a f) :
    (S).W.drop a b t (zval O l a f) = zval O l b (peel t f) := by
  have hg := hf.peel st
  obtain ⟨j, hf', hg'⟩ := ((hf.ready m l).and (hg.ready m l)).exists
  rw [zval_eq O hf hf', zval_eq O hg hg', drop_note O st hf' (hf.shifted j)]
  rfl

end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
