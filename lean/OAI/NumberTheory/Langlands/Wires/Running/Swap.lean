module

public import OAI.NumberTheory.Langlands.Wires.Running.RunPP
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Column after a spectator

Presenting a cut supported in r by a through arrow same support,
after a spectator (to empty out the extra support of a column).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Wires.Running

open scoped Ac
universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X Y : N} {d : ℝ}

theorem cleared_column {t r : S.Region} {E : N} {s : W.Mat E E}
    (hs : R.stored.IsHandle (t ⊓ rᶜ) s) {f : W.Mat X Y}
    (hf : R.stored.Supports t f) (hp : R.SupportsSb r (W.coeff f d).range) :
    let g := R.active.wl X s ≫ₐ R.active.wr f E ≫ₐ R.active.wl Y s
    R.stored.Supports r g ∧
      (W.coeff g d).range = R.cyl E (W.coeff f d).range := by
  dsimp only
  refine ⟨((hs.release f).inf (t := t) ?_).mono ?_, ?_⟩
  · have h := hs.supports.mono inf_le_left
    exact (h.wl X).seq ((hf.wr E).seq (h.wl Y))
  · rw [compl_inf, compl_compl, inf_comm, inf_sup_left, inf_compl_self, bot_sup_eq]
    exact inf_le_right
  rw [coeff_seq, coeff_seq, coeff_wl, coeff_wr, coeff_wl]
  let u (Z) := (R.activeAt d).wl Z (W.coeff s d)
  have e (Z) : u Z ≫ₐ u Z = aid _ := by
    unfold u
    rw [← Active.wl_seq, ← coeff_seq, hs.invol, coeff_aid, Active.wl_aid]
  have iso (Z) : (u Z).IsIso := ⟨u Z,e Z,e Z⟩
  rw [(iso X).epic.range_seq, Mor.range_seq, ← cyl_range]
  have le := R.cyl_disjoint hp (R.supports_coeff hs.supports d)
    (disjoint_compl_right.mono_right inf_le_right)
  refine le.antisymm ?_
  have le' := (u Y).push_mono le
  rwa [← Mor.seq_push, e, Mor.aid_push] at le'

theorem supported_column (handles : R.HasHandles)
    {r : S.Region} {p : Sb (W.eval d X)} (hp : R.SupportsSb r p) :
    ∃ E, W.rank E = 1 ∧ ∃ g : W.Mat (X ⊗ₒ E) (X ⊗ₒ E),
      R.stored.Supports r g ∧ (W.coeff g d).range = R.cyl E p := by
  obtain ⟨f,rfl⟩ := W.column p
  obtain ⟨t,ht,hf⟩ := R.stored.exists_tiny f
  obtain ⟨E,hE,s,hs⟩ := handles (t ⊓ rᶜ) (ht.mono inf_le_left)
  exact ⟨E,hE,_,R.cleared_column hs hf hp⟩

end OAI.NumberTheory.Langlands.Wires.Running
