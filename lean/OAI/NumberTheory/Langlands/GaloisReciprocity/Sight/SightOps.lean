module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotFilm
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
import OAI.NumberTheory.Langlands.RankLipScore

/-!
# Extensionality of a generating sight

In particular, under generation, to lift a pair of beams to the
sight screen via an exact beam it suffices to construct exact maps at
each label; port compatibility is automatic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Sight

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    [Lattice N] [BoundedOrder N] [Ranked N]

theorem sub_equalizer {f g : RankLip L M} (hf : f.Exact) (hg : g.Exact) :
    IsRankSub {x | f x = g x} where
  bot_mem := f.map_bot.trans g.map_bot.symm
  top_mem := f.map_top.trans g.map_top.symm
  sup_mem _ _ hx hy := (hf.sup ..).trans ((congrArg₂ (· ⊔ ·) hx hy).trans (hg.sup ..).symm)
  inf_mem _ _ hx hy := (hf.inf ..).trans ((congrArg₂ (· ⊓ ·) hx hy).trans (hg.inf ..).symm)
  closed := by
    let := Ranked.metricSpace L
    let := Ranked.metricSpace M
    exact isClosed_eq f.continuous g.continuous

theorem sub_preimage {f : RankLip L M} (hf : f.Exact)
    {C : Set M} (h : IsRankSub C) : IsRankSub (f ⁻¹' C) where
  bot_mem := by rw [Set.mem_preimage, f.map_bot]; exact h.bot_mem
  top_mem := by rw [Set.mem_preimage, f.map_top]; exact h.top_mem
  sup_mem _ _ hx hy := by rw [Set.mem_preimage, hf.sup]; exact h.sup_mem hx hy
  inf_mem _ _ hx hy := by rw [Set.mem_preimage, hf.inf]; exact h.inf_mem hx hy
  closed := by
    let := Ranked.metricSpace L
    let := Ranked.metricSpace M
    exact h.isClosed.preimage f.continuous

theorem exact_comp {g : RankLip M N} {f : RankLip L M} (hg : g.Exact) (hf : f.Exact) :
    (g.comp f).Exact where
  inf x y := by simp only [RankLip.comp_apply, hf.inf, hg.inf]
  sup x y := by simp only [RankLip.comp_apply, hf.sup, hg.sup]

variable {S : Static} {X Y Z : Screen S} {l : Sight X Y} {A : Alphabet}

theorem Generates.eq {f g : RankLip (l.screen.Cut A) M} (h : l.Generates)
    (hf : f.Exact) (hg : g.Exact)
    (hX : ∀ x, f (l.left.cut x) = g (l.left.cut x))
    (hY : ∀ y, f (l.right.cut y) = g (l.right.cut y))
    (z) : f z = g z :=
  h _ (sub_equalizer hf hg) hX hY z

theorem Generates.beam_eq {f g : Beam l.screen Z} (h : l.Generates)
    (hf : f.Exact) (hg : g.Exact)
    (hX : ∀ {A} (x : X.Cut A), f.cut (l.left.cut x) = g.cut (l.left.cut x))
    (hY : ∀ {A} (y : Y.Cut A), f.cut (l.right.cut y) = g.cut (l.right.cut y)) :
    f = g :=
  Beam.ext (h.eq (hf _) (hg _) hX hY)

theorem Generates.flip (h : l.Generates) : l.flip.Generates :=
  fun C hC y x => h C hC x y

theorem exact_push (X : Rack) {B} (f : Port A B) :
    (X.pushHom f).toRankLip.Exact :=
  ⟨X.push_inf f, X.push_sup f⟩

theorem Generates.glue (h : l.Generates) (u : Beam X Z) (v : Beam Y Z)
    (f : ∀ A, RankLip (l.screen.Cut A) (Z.Cut A))
    (hf : ∀ A, (f A).Exact)
    (hX : ∀ {A} x, f A (l.left.cut x) = u.cut x)
    (hY : ∀ {A} y, f A (l.right.cut y) = v.cut y) :
    Beam.ExactMap (fun {A} => f A) where
  inf := (hf _).inf
  sup := (hf _).sup
  bound A := (f A).bound
  st d := by rw [← l.left.cut_st, hX, u.cut_st]
  push {A B} p z := by
    refine h.eq (exact_comp (hf B) (exact_push _ p))
      (exact_comp (exact_push _ p) (hf A)) ?_ ?_ z
    · intro x
      simp only [RankLip.comp_apply, RankHom.toRankLip_apply, Rack.pushHom_apply]
      rw [← l.left.cut_push, hX, hX, u.cut_push]
    · intro y
      simp only [RankLip.comp_apply, RankHom.toRankLip_apply, Rack.pushHom_apply]
      rw [← l.right.cut_push, hY, hY, v.cut_push]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Sight
