module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Factorization through the width kernel

A rich eye has projectivity on the wire span. Use this to lift an
active map through the depth scalar when its narrow reduction vanishes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {B : Bench}

namespace Bench.Eye.Rich

variable {H : Heart} {e : B.Eye H} {X Y : B.N}

theorem factor_range (h : e.Rich) {Z : H.C} (f : Mor (e.eval X) Z) (g : Mor (e.eval Y) Z)
    (hf : f.range ≤ g.range) :
    ∃ i, i ≫ₐ g = f := by
  let p := (e.eval.bipIso X Y).hom
  let k := p ≫ₐ bip.desc f (-g)
  let l := k.ker.incl ≫ₐ p ≫ₐ bip.fst
  let r := k.ker.incl ≫ₐ p ≫ₐ bip.snd
  have w : l ≫ₐ f = r ≫ₐ g := Mor.ext fun x => by
    have eq : k (k.ker.incl x) = 0 := k.ker.incl_mem x
    simp only [l,r,Mor.seq_apply]
    simpa [k, ← sub_eq_add_neg, sub_eq_zero] using eq
  have epi : l.Epic := by
    intro x
    obtain ⟨y,hy⟩ := hf (show f x ∈ f.range from ⟨x,rfl⟩)
    have pe : p.Epic := (e.eval.bipIso X Y).hom_epic
    obtain ⟨a,ha⟩ := pe (bip.pair x y)
    have mem : a ∈ k.ker := by simp [k,ha,hy]
    obtain ⟨z,hz⟩ : a ∈ k.ker.incl.range := by simpa using mem
    exact ⟨z, by simp [l,hz,ha]⟩
  obtain ⟨c,hc⟩ := h.columns k.ker l
  have epi' : (c ≫ₐ l).Epic := Mor.epic_iff_range.mpr (hc.trans epi.range)
  obtain ⟨d,-,inv⟩ := ((len_faithful _).monic_of_rk ((len _).rk_epic epi')).isIso epi'
  exact ⟨d ≫ₐ c ≫ₐ r, by
    rw [Mor.seq_assoc, Mor.seq_assoc, ← w, ← Mor.seq_assoc c, ← Mor.seq_assoc, inv,
      Mor.aid_seq]⟩

end Bench.Eye.Rich

namespace PIT.Lamp.Shade.Sound

theorem factor {p q : Lamp B} {S : p.Shade q} (h : S.Sound) {X Y} (f : B.Arr X Y)
    (hf : q.eye.map f = 0) :
    ∃ g : B.Arr X Y, p.eye.map f = p.eye.map g ≫ₐ p.τ.app _ := by
  have a : (p.eye.map f).range ≤ p.deep _ := by
    rw [← h.ker, Mor.range_le_ker_iff, h.natural, hf, AF.map_zero, Mor.seq_zero]
  obtain ⟨i,hi⟩ := h.wide.rich.factor_range _ (p.τ.app (p.eval Y)) a
  obtain ⟨g,rfl⟩ := h.wide.rich.onto i
  exact ⟨g,hi.symm⟩

end PIT.Lamp.Shade.Sound
end OAI.NumberTheory.Langlands.LatticeModifications
