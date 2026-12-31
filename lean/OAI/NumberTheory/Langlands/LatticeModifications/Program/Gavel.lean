module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Growth
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Ward

/-!
# Upper envelopes via scalar ward laws
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Program
open Filter PressureStat
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}

open AG Wall

variable {R₀ : Roster} {Q : Shape R₀} {O : Layer Q} {M : Farm O}

/-- Gavel supplies absolute upper bounds scalarwise, as well
as countable tab detection and a coarse uniform bound. -/
structure Gavel (hv : j.Valid) (w : Ward M j.sky) : Prop where
  ready : w.Ready j.home
  upper (e) : w.Upper (sheet hv e).surface j.home
  hears (d) : ∃ Γ : Set (Set j.Pose), Γ.Countable ∧
    ∀ e, Hears (sheet hv e) Γ j.home (w.fee d)
  topper : ∃ J ∈ M.special.gd.weak, J - w.L ∈ M.special.gd.weak

omit [Serre.Available] in
private lemma shadows_add {b : j.price} {h}
    (hb : Shadows U j.tier b h) (t : ℝ) :
    Shadows U j.tier (fun x => b x + t) (fun x => h x + t) := by
  simpa only [sub_neg_eq_add] using hb.sub (-t)

variable {hv : j.Valid} {w : Ward M j.sky}

namespace Gavel
variable (hw : Gavel hv w)
include hw

lemma forms d e : (sheet hv e).surface.Forms (w.tab (sheet hv e).surface j.home d)
    j.home (w.fee d) :=
  (hw.upper e).rich.forms (hw.ready.soft d)

lemma env_eq {h d} (eq : Set.EqOn (w.fee d) h j.home) (e) :
    env hv h e = w.tab (sheet hv e).surface j.home d :=
  ((hw.forms d e).congr eq).env

lemma shift_scalar (t : ℝ) :
    Set.EqOn (w.fee ((t / w.depth) • VDivR.scalar _)) (fun _ => t) j.home := by
  intro x hx
  rw [hw.ready.smul _ _ _ hx, hw.ready.scalar _ hx, div_mul_cancel₀ _ hw.ready.depth_pos.ne']


lemma forms_const (t) (e) :
    (sheet hv e).surface.Forms (env hv (fun _ => t) e) j.home (fun _ => t) :=
  Surface.forms_env ⟨_, (hw.forms _ e).congr (hw.shift_scalar t)⟩

lemma ceils {J} (hJ : J ∈ M.special.gd.weak) (hL : J - w.L ∈ M.special.gd.weak)
    (t : ℝ) (e) :
    TailLE (env hv (fun _ => t) e) ⊥ (w.σ * w.C.gross J) := by
  have bot : env hv (fun _ => 0) e = ⊥ :=
    Surface.env_free _ (fun _ _ => le_rfl)
  rw [hw.env_eq (hw.shift_scalar t), ← bot, hw.env_eq (hw.shift_scalar 0)]
  refine ((hw.upper e).tail _ _ hJ (by simpa only [Ward.polar,map_smul,
    Farm.cl_scalar, smul_zero, sub_zero] using hL)).mono ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hw.ready.nonneg
  split
  · exact le_rfl
  · exact hw.ready.honest.load_nonneg (Farm.mild_of_weak hJ _)

lemma bound (d) : ∃ B, ∀ e, value hv (w.fee d) e ≤ B := by
  obtain ⟨J,hJ,hL⟩ := hw.topper
  obtain ⟨t,ht⟩ := (hw.ready.soft d).above
  let c := max t 1
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right ..)
  refine ⟨c * (w.σ * w.C.gross J), fun e => le_trans (rk_mono ((hw.forms _ _).mono
    (hw.forms_const c e) (fun x hx => le_max_of_le_left (ht x hx)))) ?_⟩
  have bot : lower c (env hv (fun _ => c) e) = ⊥ :=
    ((hw.forms_const c e).lower hc.le).eq (Surface.forms_free _ (fun _ _ => sub_nonpos.mpr le_rfl))
  simpa only [clip,bot,gap_eq,sup_bot_eq,Snapshot.rk_bot,sub_zero]
    using hw.ceils hJ hL c e c hc

lemma plays_of {b : j.price} {h d} (eq : Set.EqOn (w.fee d) h j.home)
    (hb : Shadows U j.tier b h) : Plays hv b h where
  shadows := hb
  forms e := Surface.forms_env ⟨_, (hw.forms d e).congr eq⟩
  hears := by
    obtain ⟨Γ,c,hg⟩ := hw.hears d
    refine ⟨Γ,c,fun e => ⟨(hg e).1,?_⟩⟩
    intro z hz x hx
    rw [← eq hx]
    refine (hg e).2 z (fun s hs b hb => hz s hs b ?_) _ hx
    exact fun y hy => (hb y hy).trans_eq (eq (((hg e).1 s hs).2 hy))
  bound := by
    obtain ⟨B,hB⟩ := hw.bound d
    exact ⟨B,fun e => by unfold value; rw [hw.env_eq eq]; exact hB e⟩

lemma plays {b : j.price} {d} (hb : Shadows U j.tier b (w.fee d)) :
    Plays hv b (w.fee d) :=
  hw.plays_of (fun _ _ => rfl) hb

lemma shift_fee (d) (t : ℝ) :
    Set.EqOn (w.fee (d + (t / w.depth) • VDivR.scalar _))
      (fun x => w.fee d x + t) j.home := by
  intro x hx
  rw [hw.ready.add _ _ _ hx, hw.shift_scalar _ hx]

lemma plays_shift {b : j.price} {d} (hb : Shadows U j.tier b (w.fee d)) (t : ℝ) :
    Plays hv (fun x => b x + t) (fun x => w.fee d x + t) :=
  hw.plays_of (hw.shift_fee d t) (shadows_add hb t)

lemma plays_const (t : ℝ) :
    Plays hv (fun _ => t) (fun _ => t) :=
  hw.plays_of (hw.shift_scalar t) (.const t)

variable [U.CI] [Nonempty f.Single] {m : I → Statistic f.Single}

theorem upper_const {J} (hJ : J ∈ M.special.gd.weak)
    (hL : J - w.L ∈ M.special.gd.weak) (hm : ∀ i, (m i).Fair) :
    j.Upper m (w.σ * w.C.gross J) :=
  upper_of_plays hw.plays_const hm (hw.ceils hJ hL)

theorem saturation {wage : ℝ}
    (full : ∀ e, (sheet hv e).surface.Shelf j.home wage) :
    (∀ m, j.Saturates m wage) ∧ j.Grows wage :=
  saturates_grows (fun t _ => hw.plays_const t) fun _ ht e => (full e).height ht.le

end Gavel
end OAI.NumberTheory.Langlands.LatticeModifications.Program
