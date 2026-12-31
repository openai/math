module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cell.CellBasic
public import OAI.NumberTheory.Langlands.Law.Port
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Split enlargements preserve the deformed rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

variable {C H : Ac.{0}} [Abel H]

theorem monic_split {X Y : H} {i : Mor X Y} {p : Mor Y X}
    (h : i ≫ₐ p = aid X) : i.Monic :=
  Mor.Monic.of_seq (by rw [h]; exact (Mor.IsIso.aid _).monic)

theorem epic_split {X Y : H} {i : Mor X Y} {p : Mor Y X}
    (h : i ≫ₐ p = aid X) : p.Epic :=
  Mor.Epic.of_seq (by rw [h]; exact (Mor.IsIso.aid _).epic)

theorem len_split (H : Ac.{0}) [Abel H] [Measured H] : Law.RespectsSplit (len H).rk where
  pre h := (len H).rk_epic_seq (epic_split h)
  post h f := (len H).rk_seq_monic f (monic_split h)

namespace Differential

variable {F G : AF C H} (d : Differential F G)

theorem square {X Y X' Y'} {f : Mor X Y} {g : Mor X' Y'}
    {a : Mor X X'} {b : Mor Y Y'} (h : f ≫ₐ b = a ≫ₐ g) :
    ∃ u v,
      u ≫ₐ (d.app g).i = (d.app f).i ≫ₐ F.map a ∧
      (d.app f).p ≫ₐ v = G.map b ≫ₐ (d.app g).p ∧
      (d.app f).d ≫ₐ v = u ≫ₐ (d.app g).d := by
  have i0 : ((d.app f).i ≫ₐ F.map a) ≫ₐ F.map g = 0 := by
    rw [Mor.seq_assoc, ← F.map_seq, ← h, F.map_seq, ← Mor.seq_assoc,
      (d.app f).ker.seq_eq_zero, Mor.zero_seq]
  have p0 : G.map f ≫ₐ G.map b ≫ₐ (d.app g).p = 0 := by
    rw [← Mor.seq_assoc, ← G.map_seq, h, G.map_seq, Mor.seq_assoc,
      (d.app g).coker.seq_eq_zero, Mor.seq_zero]
  have hu := (d.app g).ker.lift_seq (d.app g).mono _ i0
  have hv := (d.app f).coker.seq_desc (d.app f).epi _ p0
  exact ⟨_, _, hu, hv, Cell.natural _ _ (fun m => d.natural h m) hu hv⟩

variable [Measured H]

theorem rank_eq {X Y X' Y'} {f : Mor X Y} {g : Mor X' Y'}
    {a : Mor X X'} {b : Mor Y Y'} (h : f ≫ₐ b = a ≫ₐ g)
    {a' : Mor X' X} {b' : Mor Y' Y} (h' : g ≫ₐ b' = a' ≫ₐ f)
    (ha : a' ≫ₐ a = aid X') (hb : b ≫ₐ b' = aid Y) :
    d.rank f = d.rank g := by
  obtain ⟨u,v,hi,hp,e⟩ := d.square h
  obtain ⟨u',v',hi',hp',_⟩ := d.square h'
  have ax (I : AF C H) : I.map a' ≫ₐ I.map a = aid _ := by
    rw [← I.map_seq, ha, I.map_aid]
  have bx (I : AF C H) : I.map b ≫ₐ I.map b' = aid _ := by
    rw [← I.map_seq, hb, I.map_aid]
  have hy (I : AF C H) : (len H).rk (I.map f) = (len H).rk (I.map g) := by
    rw [← (len_split H).post (bx I), ← I.map_seq, h, I.map_seq, (len_split H).pre (ax I)]
  have hu : u' ≫ₐ u = aid _ := (d.app g).mono.cancel.mp (by
    rw [Mor.seq_assoc, hi, ← Mor.seq_assoc, hi', Mor.seq_assoc, ax, Mor.seq_aid, Mor.aid_seq])
  have hv : v ≫ₐ v' = aid _ := (d.app f).epi.cancel.mp (by
    rw [← Mor.seq_assoc, hp, Mor.seq_assoc, hp', ← Mor.seq_assoc, bx, Mor.seq_aid, Mor.aid_seq])
  rw [rank, rank, hy F, hy G, ← (len_split H).post hv (d.app f).d,
    e, (len_split H).pre hu]

theorem split : Law.RespectsSplit d.rank where
  pre h f := d.rank_eq (Mor.seq_aid _) (by rw [← Mor.seq_assoc, h]; simp)
    h (Mor.aid_seq _)
  post h f := Eq.symm (d.rank_eq (Mor.aid_seq _).symm (by rw [Mor.seq_assoc, h]; simp)
    (Mor.aid_seq _) h)

@[simp] theorem rank_aid (X : C) :
    d.rank (aid X) = len H (F X) + len H (G X) := by
  let c := d.app (aid X)
  have hz : c.i = 0 := c.ker.monic_iff.mp (by
    rw [F.map_aid]
    exact (Mor.IsIso.aid _).monic)
  have z : IsZeroA c.K := c.mono.cancel.mp (by rw [hz]; simp)
  have e : (d.app (aid X)).d = 0 := z.eq_from _
  rw [rank, e, (len H).rk_zero]
  -- rewrite identities outside dependent cell data
  simp

end Differential
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
