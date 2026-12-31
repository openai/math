module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.OrientKnot

/-! # Book squares and market -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I}

theorem spectator_square {A B C AB BC W}
    (e : CatWords A B AB) (d : CatWords AB C W)
    (e' : CatWords B C BC) (d' : CatWords A BC W)
    (g : EntryCoin M i C) :
    (p i).eval.map ((M.book i).mul A B AB) ≫ₐ (p i).eye.map (put M i AB C W g) =
    (p i).eye.active.wl _ ((p i).eye.map (put M i B C BC g)) ≫ₐ
      (p i).eval.map ((M.book i).mul A BC W) := by
  have h := congrArg (p i).eye.map (put_merge e d e' d' g)
  simpa only [Bench.Eye.map_seq, Bench.Eye.map_passive, Bench.Eye.map_wl] using h

theorem active_market (br : (p i).Bright) {A A' B C}
    (e : Disjoint A B) (e' : Disjoint A' B)
    (d : CatWords A C A') (k : CatWords (A ∪ B) C (A' ∪ B))
    (g : EntryCoin M i C) (L : (p i).Cut (M.V i A)) :
    ((p i).eye.map (put M i (A ∪ B) C (A' ∪ B) g)).push (market p i A B L) =
    market p i A' B (((p i).eye.map (put M i A C A' g)).push L) := by
  have t : CatWords A B (A ∪ B) := ⟨e,rfl⟩
  have t' : CatWords A' B (A' ∪ B) := ⟨e',rfl⟩
  rw [market,market,br.wr_push, ←Mor.seq_push, ←Mor.seq_push,
    M.book_braid_of_cat i t, M.book_braid_of_cat i t', AF.map_seq, AF.map_seq,
    Mor.seq_assoc, spectator_square t.symm k d t'.symm,
    ←Mor.seq_assoc, ←Active.wr_braid, Mor.seq_assoc]

variable {N : Bench} {l : Lamp N}

private theorem vault
    (br : l.Bright) {X Y Y' : N.N} (g : Mor (l.eval Y) (l.eval Y'))
    {L : l.Cut X} (free : l.Free L) :
    let k := l.eye.active.wl X g
    k.push (l.wr L Y) ≤ l.wr L Y' ∧
      l.gap (l.wr L Y') (k.push (l.wr L Y)) ≤ l.ν k.range.quot := by
  obtain ⟨s,hs,hg⟩ := l.eye.store.exists_tiny g
  obtain ⟨f,rfl,hf⟩ := free _ (N.S.bank_top.sdiff hs)
  have hh := l.eye.supports_map hf
  have hc := hh.commute hg disjoint_sdiff_self_left
  dsimp only
  rw [br.wr_range, br.wr_range, ←Mor.range_seq, hc.eq, Mor.range_seq]
  refine ⟨?_,?_⟩
  · exact (Mor.push_mono _ le_top).trans_eq (Mor.push_top _)
  · have h := l.gap_push (l.eye.active.wr (l.eye.map f) Y') ⊤ (l.eye.active.wl X g).range
    rwa [Mor.push_top,l.gap_top] at h

private theorem vault_mapped
    (br : l.Bright) {X Y Y' : N.N} (g : Mor (l.eval Y) (l.eval Y'))
    {L : l.Cut X} (free : l.Free L) {V V' : l.C}
    {u : Mor (l.eval (X ⊗ₒ Y)) V} {u' : Mor (l.eval (X ⊗ₒ Y')) V'}
    (hu : u.IsIso) (hu' : u'.IsIso)
    {v : Mor V V'} (eq : u ≫ₐ v = l.eye.active.wl X g ≫ₐ u') :
    let old := v.push (u.push (l.wr L Y))
    let new := u'.push (l.wr L Y')
    old ≤ new ∧ l.gap new old ≤ l.ν v.range.quot := by
  obtain ⟨a,b⟩ := vault br g free
  dsimp only
  rw [←Mor.seq_push, eq, Mor.seq_push]
  refine ⟨u'.push_mono a,(l.gap_push ..).trans (b.trans_eq ?_)⟩
  rw [←l.gap_top, ←l.gap_push_monic hu'.monic,
    Mor.push_top, hu'.epic.range, ←Mor.range_seq, ←eq, Mor.range_seq, hu.epic.range,
    Mor.push_top, l.gap_top]

theorem passive_market (br : (p i).Bright) {A B B' C}
    (e : Disjoint A B) (e' : Disjoint A B')
    (base : ((M.book i).mul A B (A ∪ B)).IsIso)
    (post : ((M.book i).mul A B' (A ∪ B')).IsIso)
    (d : CatWords B C B') (k : CatWords (A ∪ B) C (A ∪ B'))
    (g : EntryCoin M i C) {L : (p i).Cut (M.V i A)} (free : (p i).Free L) :
    let v := (p i).eye.map (put M i (A ∪ B) C (A ∪ B') g)
    let old := v.push (market p i A B L)
    let new := market p i A B' L
    old ≤ new ∧ (p i).gap new old ≤ (p i).ν v.range.quot :=
  vault_mapped br _ free ((p i).eval.map_isIso base) ((p i).eval.map_isIso post)
    (spectator_square ⟨e,rfl⟩ k d ⟨e',rfl⟩ g)

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
