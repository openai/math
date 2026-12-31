module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Naturality from the generalized-element formulation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Cell

variable {H : Ac.{0}} [Abel H] {X Y X' Y' : H} {f : Mor X Y} {g : Mor X' Y'}

theorem cover (c : Cell f g) :
    ∃ (P : H) (k : Mor P c.K) (y : Mor P Y'), k.Epic ∧ k ≫ₐ c.d = y ≫ₐ c.p := by
  let r := bip.desc c.d (-c.p)
  refine ⟨_, r.ker.incl ≫ₐ bip.fst, r.ker.incl ≫ₐ bip.snd, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := c.epi (c.d x)
    have m : bip.pair x y ∈ r.ker := by simp [r, hy]
    obtain ⟨z,hz⟩ := Sb.mem_iff.mp m
    exact ⟨z, by rw [Mor.seq_apply, hz, bip.fst_pair]⟩
  · apply Mor.ext
    intro z
    have m := r.exact_ker.apply_eq_zero z
    simpa [r, ← sub_eq_add_neg, sub_eq_zero] using m

variable {A B A' B' : H} {f' : Mor A B} {g' : Mor A' B'}

theorem natural_map (c : Cell f g) (c' : Cell f' g')
    (I : AF H H) (ex : ∀ {U V} (s : Mor U V), s.Epic → (I.map s).Epic)
    {a : Mor (I X) A} {b : Mor (I Y') B'}
    (h : ∀ {P : H} {x : Mor P X} {y : Mor P Y'}, c.Spec x y →
      c'.Spec (I.map x ≫ₐ a) (I.map y ≫ₐ b))
    {u : Mor (I c.K) c'.K} {v : Mor (I c.Q) c'.Q}
    (hu : u ≫ₐ c'.i = I.map c.i ≫ₐ a)
    (hv : I.map c.p ≫ₐ v = b ≫ₐ c'.p) :
    I.map c.d ≫ₐ v = u ≫ₐ c'.d := by
  obtain ⟨P,k,y,e,r⟩ := c.cover
  obtain ⟨l,hl,r'⟩ := h ⟨k,rfl,r⟩
  have eq : I.map k ≫ₐ u = l := c'.mono.cancel.mp (by
    rw [hl, I.map_seq, Mor.seq_assoc, hu, Mor.seq_assoc])
  apply (ex k e).cancel.mp
  rw [← Mor.seq_assoc, ← I.map_seq, r, I.map_seq, Mor.seq_assoc, hv,
    ← Mor.seq_assoc _ u, eq, r', Mor.seq_assoc]

theorem natural (c : Cell f g) (c' : Cell f' g')
    {a : Mor X A} {b : Mor Y' B'}
    (h : ∀ {P : H} {x : Mor P X} {y : Mor P Y'}, c.Spec x y →
      c'.Spec (x ≫ₐ a) (y ≫ₐ b))
    {u : Mor c.K c'.K} {v : Mor c.Q c'.Q}
    (hu : u ≫ₐ c'.i = c.i ≫ₐ a)
    (hv : c.p ≫ₐ v = b ≫ₐ c'.p) :
    c.d ≫ₐ v = u ≫ₐ c'.d :=
  natural_map c c' (AF.id H) (fun _ t => t) h hu hv

end Cell
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
