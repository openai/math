module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram.Trace

/-!
# Reading packed equations

Suppose focusing to a channel is compatible with literal emission:
retaining all channels for "false", summing into channel zero for
"true". Translate the first differential and the extra channel
constraints.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust
open Function (update)

namespace Gram

variable {α : Type} [DecidableEq α] {d : Finset α → ℕ+}
variable {N : Ac.{0}} [Tensor N] {M : Ac.{0}} {Z : M}
variable {m : Mill N α} (g : Gram m d) (c : Cell α)

/-- Focus compatibility laws at one cell. -/
public structure Glint (sel : Finset α → Mor (m.term c.A c.G) (m.term c.A c.G)) : Prop where
  covers : Covers c.G (g.proj c.G)
  test (j) : j ∈ c.G → ∀ x, sel j ≫ₐ g.focus c.A c.G x =
    if x j = 0 then g.focus c.A c.G x else 0
  low (j) : j ∈ c.G → ∀ x, m.emit c.A (c.A ∪ j) c.G j false ≫ₐ g.focus _ _ x =
    g.focus c.A c.G x ≫ₐ g.emit c j none
  high (j) : j ∈ c.G → ∀ x, m.emit c.A (c.A ∪ j) c.G j true ≫ₐ g.focus _ _ x =
    if x j = 0 then ∑ q, g.focus c.A c.G (update x j q) ≫ₐ g.emit c j (some q)
    else 0

namespace Glint

variable {g c} {sel} (h : g.Glint c sel)
variable {F : AF N M} {f : Mor Z (F (m.cell c).col)}

include h

lemma zero_iff {A} {a : Mor Z (F (m.term A c.G))} :
    a = 0 ↔ ∀ x, a ≫ₐ F.map (g.focus A c.G x) = 0 := by
  refine ⟨fun e x => by rw [e, Mor.zero_seq], fun e => ?_⟩
  apply h.covers.ext ((tLeft _).seq F)
  intro x
  erw [Mor.zero_seq]
  exact e x

lemma watch (p : Pair c.G) (x : Dot d) :
    (f ≫ₐ F.map (bipro.proj (m.cell c).X p.lo ≫ₐ (aid _ - sel p.j))) ≫ₐ
      F.map (g.focus c.A c.G x) =
    if x p.j = 0 then 0 else g.unwrap F c f p.lo x := by
  erw [Mor.seq_assoc, ← F.map_seq, Mor.seq_assoc, Mor.sub_seq, Mor.aid_seq,
    h.test _ p.mates.mem]
  split
  · erw [sub_self, Mor.seq_zero, F.map_zero, Mor.seq_zero]
  · erw [sub_zero, F.map_seq]
    rfl

lemma clean_iff : Raster.Clean (g.unwrap F c f) ↔
    ∀ p : Pair c.G, f ≫ₐ F.map (bipro.proj (m.cell c).X p.lo ≫ₐ (aid _ - sel p.j)) = 0 := by
  constructor
  · intro z p
    apply (zero_iff h).mpr
    intro x
    rw [watch h]
    split
    · rfl
    · rename_i n
      exact z.zero _ _ (fun e => n (e p.j p.mates.mem p.mates.notMem))
  · intro t
    constructor
    · intro b x y e
      unfold unwrap focus
      rw [h.covers.reads e]
    · intro b x n
      obtain ⟨j, n⟩ := not_forall.mp n
      obtain ⟨m, n⟩ := Classical.not_imp.mp n
      obtain ⟨n, k⟩ := Classical.not_imp.mp n
      let p := Raster.pair b j m n
      have := (zero_iff h).mp (t p) x
      rw [watch h, ite_eq_right (show x p.j ≠ 0 from k)] at this
      exact this

variable (p : Pair c.G) (x : Dot d)

lemma row_map :
    ((f ≫ₐ F.map (m.cell c).d) ≫ₐ F.map (bipro.proj _ p)) ≫ₐ
      F.map (g.focus (c.A ∪ p.j) c.G x) =
    g.unwrap F c f p.lo x ≫ₐ g.entry F c p.j none -
      (if x p.j = 0 then ∑ q, g.unwrap F c f p.hi (update x p.j q) ≫ₐ
        g.entry F c p.j (some q) else 0) := by
  erw [Mor.seq_assoc f, ← F.map_seq, Problem.d_proj, Mor.seq_assoc f,
    ← F.map_seq, Mor.sub_seq, Mor.seq_assoc, h.low _ p.mates.mem,
    Mor.seq_assoc (bipro.proj _ _) ((m.cell c).leg p true), h.high _ p.mates.mem,
    F.map_sub, Mor.seq_sub]
  congr 1
  · erw [F.map_seq, F.map_seq, unwrap, Mor.seq_assoc f, Mor.seq_assoc]
    rfl
  split
  · erw [F.map_seq, F.map_sum, Mor.seq_sum, Mor.seq_sum]
    apply Finset.sum_congr rfl
    intro q _
    erw [F.map_seq, unwrap, Mor.seq_assoc f, Mor.seq_assoc]
    rfl
  · erw [Mor.seq_zero, F.map_zero, Mor.seq_zero]

public theorem aligned_iff :
    Raster.Aligned (g.entry F c) (g.unwrap F c f) ↔ f ≫ₐ F.map (m.cell c).d = 0 ∧
      ∀ p : Pair c.G, f ≫ₐ F.map (bipro.proj (m.cell c).X p.lo ≫ₐ (aid _ - sel p.j)) = 0 := by
  constructor
  · intro z
    refine ⟨?_, (clean_iff h).mp z.toClean⟩
    apply proj_ext
    intro p
    rw [Mor.zero_seq]
    apply (zero_iff h).mpr
    intro x
    erw [row_map h, sub_eq_zero]
    split
    · rename_i e
      exact z.edge p x e
    · rename_i e
      rw [z.zero _ _ (fun q => e (q p.j p.mates.mem p.mates.notMem)), Mor.zero_seq]
  · rintro ⟨t, k⟩
    refine ⟨(clean_iff h).mpr k, ?_⟩
    intro p x e
    have a := row_map (f := f) h p x
    erw [t, Mor.zero_seq, Mor.zero_seq, ite_eq_left e] at a
    exact sub_eq_zero.mp a.symm

end Glint

end Gram

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
