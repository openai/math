module

public import OAI.NumberTheory.Langlands.Law.Swap.Defs
import OAI.NumberTheory.Langlands.Port.Rect
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # Allowances and placements -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open CategoryTheory.Langlands

open scoped Ac
open Port Ctx

variable {A : Ac.{0}} [Tensor A]

section
variable [Abel A] [TensorExact A] [QLinear A]

def Syntax.restrict {X Y : A} (S : Syntax Y) (p : Port X Y) : Syntax X where
  writes f := S.writes (p.insert f)
  plus ha hb := by
    rw [map_add]
    exact S.plus ha hb
  comp ha hb := by
    rw [insert_seq]
    exact S.comp ha hb
  rat q := by
    rw [map_rat_smul, insert_aid]
    exact S.rat q
  reads U := S.reads ((p.array _).sub U)
  bot I := by intro;  rw [sub_bot]; exact S.bot _
  inf h g := by rw [Port.sub_inf]; exact S.inf h g
  sup h g := by rw [Port.sub_sup]; exact S.sup h g
  push f w := by
    intro U h
    rw [array_push]
    exact S.push _ (fun j i => by rw [entry_rect]; exact w j i) h
  pull f w := by
    intro U h
    rw [array_pull]
    exact S.pull _ (fun j i => by rw [entry_rect]; exact w j i) h

end

private theorem perm_aux {X Y : Word} (e : Emb X Y) (L : Label → A) (g : Iso X X)
    (h : ∀ i, X.lab i = Label.seed → g i = i) :
    ∃ d : Iso Y Y, (e.port L).insert (g.coh L).hom = (d.coh L).hom ∧
      ∀ i, Y.lab i = Label.seed → d i = i := by
  obtain ⟨Z,s,p⟩ := e.split
  let u := g.pair (.refl Z)
  refine ⟨s.symm.trans (u.trans s), ?_, ?_⟩
  · rw [Emb.port_split L ⟨Z,s,p⟩, insert_mk]
    simp only [u, Iso.coh_trans, Iso.coh_pair, Iso.coh_refl, Iso.coh_symm]
    rfl
  intro i hi
  change s (u (s.symm i)) = i
  have hg : ∀ i, (X.pair Z).lab i = Label.seed → u i = i := by
    rintro (i|i) h1
    · exact congrArg Sum.inl (h i h1)
    · rfl
  rw [hg _ ((s.symm.lab i).trans hi)]
  exact s.equiv.apply_symm_apply _

namespace Kit

variable [Abel A] [TensorExact A] [QLinear A]
  {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}
  {K : Kit op} {T R : Word}

theorem Allows.restrict {S : Syntax (K.obj T)} (h : K.Allows S) (e : Emb R T) :
    K.Allows (S.restrict (K.seat e)) where
  target s d i := by
    have a := h.target s (d.trans e) i
    unfold seat at a
    rw [Emb.port_trans, insert_trans] at a
    exact a
  unit d i j := by
    have a := h.unit (d.trans e) i j
    unfold seat at a
    rw [Emb.port_trans, insert_trans] at a
    exact a
  perm g f := by
    obtain ⟨d,t,o⟩ := perm_aux e K.label g f
    change S.writes ((e.port _).insert _)
    rw [t]
    exact h.perm d o
  seed d i := by
    have a := h.seed (d.trans e) i
    unfold seat at a
    rw [Emb.port_trans, array_trans, sub_trans] at a
    exact a

theorem Can.inflate {I : Type} [Finite I] {U : Sb (copies I (K.obj R))}
    (h : K.Can U) (e : Emb R T) :
    K.Can (((K.seat e).array I).sub U) :=
  fun _ hs => h _ (hs.restrict e)

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
