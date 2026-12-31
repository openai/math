module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Three-by-three lemma, top row
-/

public section

namespace OAI.NumberTheory.Langlands.ShortExactA

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z X' Y' Z' X'' Y'' Z'' : C}

/-- In a map of short exact sequences with epic vertical maps, kernels again
form a short exact sequence. -/
theorem three_by_three_top
    {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'} {f'' : Mor X'' Y''}
    {g'' : Mor Y'' Z''} {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'}
    {p : Mor X' X''} {q : Mor Y' Y''} {r : Mor Z' Z''}
    (hi : ShortExactA i p) (hj : ShortExactA j q) (hk : ShortExactA k r)
    (h' : ShortExactA f' g') (h'' : ShortExactA f'' g'')
    (tl : f ≫ₐ j = i ≫ₐ f') (tr : g ≫ₐ k = j ≫ₐ g')
    (bl : f' ≫ₐ q = p ≫ₐ f'') (br : g' ≫ₐ r = q ≫ₐ g'') :
    ShortExactA f g where
  monic := by
    apply Mor.Monic.of_seq (g := j)
    rw [tl]
    exact hi.monic.seq h'.monic
  exact y := by
    rw [← hk.monic.eq_zero, ← Mor.seq_apply, tr, Mor.seq_apply, h'.exact]
    constructor
    · rintro ⟨x',hx⟩
      have : p x' = 0 := by
        rw [← h''.monic.eq_zero, ← Mor.seq_apply, ← bl, Mor.seq_apply, hx]
        exact (hj.exact _).mpr ⟨_,rfl⟩
      obtain ⟨x,rfl⟩ := (hi.exact x').mp this
      refine ⟨x,hj.monic ?_⟩
      rw [← Mor.seq_apply, tl, Mor.seq_apply, hx]
    · rintro ⟨x,rfl⟩
      exact ⟨i x, by rw [← Mor.seq_apply, ← tl, Mor.seq_apply]⟩
  epic z := by
    obtain ⟨y,hy⟩ := h'.epic (k z)
    have : g'' (q y) = 0 := by
      rw [← Mor.seq_apply, ← br, Mor.seq_apply, hy]
      exact (hk.exact _).mpr ⟨_,rfl⟩
    obtain ⟨x,hx⟩ := (h''.exact _).mp this
    obtain ⟨u,rfl⟩ := hi.epic x
    have : q (y - f' u) = 0 := by
      rw [Mor.map_sub, ← Mor.seq_apply, bl, Mor.seq_apply, hx, sub_self]
    obtain ⟨v,hv⟩ := (hj.exact _).mp this
    refine ⟨v,hk.monic ?_⟩
    have hz : g' (f' u) = 0 := (h'.exact _).mpr ⟨_,rfl⟩
    rw [← Mor.seq_apply, tr, Mor.seq_apply, hv, Mor.map_sub, hz, hy, sub_zero]

open bip in
theorem bip {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : ShortExactA f g) (h' : ShortExactA f' g') : ShortExactA (map f f') (map g g') where
  monic := by
    intro x y e
    rw [map_apply, map_apply, pair_inj] at e
    exact el_ext (h.monic e.1) (h'.monic e.2)
  exact y := by
    rw [map_apply, ← pair_zero_zero, pair_inj, h.exact, h'.exact]
    constructor
    · rintro ⟨⟨x,e⟩,⟨x',e'⟩⟩
      exact ⟨pair x x', by simp [e,e']⟩
    · rintro ⟨x,rfl⟩
      simp
  epic z := by
    obtain ⟨x,e⟩ := h.epic (fst.act z)
    obtain ⟨x',e'⟩ := h'.epic (snd.act z)
    exact ⟨pair x x', by simp [e,e']⟩

end OAI.NumberTheory.Langlands.ShortExactA
