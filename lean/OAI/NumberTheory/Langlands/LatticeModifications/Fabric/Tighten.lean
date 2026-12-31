module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.SliceRank
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Trivialize a slice via a wire isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

variable {p : Slice X} {f : Mor Y p.v}

open Classical in
def tighten (p : Slice X) (f : Mor Y p.v) : Slice X :=
  ⟨Y, p.down ≫ₐ (if h : f.IsIso then h.iso.inv else 0), f ≫ₐ p.up⟩

omit [Tensor N] in
theorem tighten_split (hp : p.Split) (hf : f.IsIso) : (tighten p f).Split := by
  unfold Slice.Split tighten
  dsimp only
  rw [dite_eq_left hf, Mor.seq_assoc, ← Mor.seq_assoc p.up, hp, Mor.aid_seq]
  exact hf.iso.hom_inv

omit [Tensor N] in
theorem tighten_proj (hf : f.IsIso) : (tighten p f).proj = p.proj := by
  unfold Slice.proj tighten
  dsimp only
  rw [dite_eq_left hf, Mor.seq_assoc]
  exact congrArg (p.down ≫ₐ ·) (hf.iso.inv_hom_seq _)

omit [Tensor N] in
theorem tighten_same {X' Y' : N} {q : Slice X'} {g : Mor Y' q.v}
    (h : p.Same q) (e : ArrowEq f g) : (tighten p f).Same (tighten q g) := by
  cases h.down.src
  cases h.eq
  cases e.src
  cases e.eq
  exact .refl _

theorem solves_of_zero (T : WireSys N) {q : Slice X}
    (hp : q.Split) (hpq : q.proj = p.proj) :
    Solves T p (0 : Mor X Z) q := by
  refine ⟨hp, ?_⟩
  rw [← range_proj T hp, hpq]
  simp [solution]

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
