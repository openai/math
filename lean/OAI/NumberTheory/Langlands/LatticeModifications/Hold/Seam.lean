module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-!
Raw clear isomorphisms, up to almost everywhere equality.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT
namespace Hold

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {a b c : Batch M.N}

def Undo (U : UFrame I) (f : Tape M a b) (g : Tape M b a) :=
  (f.seq g).Same U (Tape.id _ _)

namespace Undo
variable {f : Tape M a b} {g : Tape M b a}
lemma wl (s : Undo U f g) (c) : Undo U (f.wl c) (g.wl c) := by
  rw [Undo, ← Tape.wl_seq, ← Tape.wl_id]
  exact Tape.Same.wl s _
lemma wr (s : Undo U f g) (c) : Undo U (f.wr c) (g.wr c) := by
  rw [Undo, ← Tape.wr_seq, ← Tape.wr_id]
  exact Tape.Same.wr s _

lemma seq_same (s : Undo U f g) (p : Tape M a c) :
    (f.seq (g.seq p)).Same U p := by
  have h := Tape.Same.seq s (Tape.Same.refl (f := p))
  rwa [Tape.assoc, Tape.id_seq] at h

lemma seq {p : Tape M b c} {q : Tape M c b}
    (s : Undo U f g) (t : Undo U p q) : Undo U (f.seq p) (q.seq g) := by
  rw [Undo, Tape.assoc]
  exact ((Tape.Same.refl _).seq (t.seq_same g)).trans s
end Undo

def Free (U : UFrame I) (f : Tape M a b) := ∀ r, f.Uses U r

structure Seam (U : UFrame I) (f : Tape M a b) : Prop where
  free : Free U f
  back : ∃ g : Tape M b a, Free U g ∧ Undo U f g ∧ Undo U g f

namespace Seam

lemma band (r : Rib a b) : Seam U r.band :=
  ⟨r.clear_band _, _, r.clear_rewind _, by rw [Undo, r.band_rewind],
    by rw [Undo, r.rewind_band]⟩

lemma rewind (r : Rib a b) : Seam U r.rewind :=
  ⟨r.clear_rewind _, _, r.clear_band _, by rw [Undo, r.rewind_band],
    by rw [Undo, r.band_rewind]⟩

variable {f : Tape M a b} (s : Seam U f)
include s

lemma wl (c) : Seam U (f.wl c) := by
  obtain ⟨_, v, p, q⟩ := s.back
  exact ⟨fun r => (s.free r).wl _, _, fun r => (v r).wl _, p.wl _, q.wl _⟩

lemma wr (c) : Seam U (f.wr c) := by
  obtain ⟨_, v, p, q⟩ := s.back
  exact ⟨fun r => (s.free r).wr _, _, fun r => (v r).wr _, p.wr _, q.wr _⟩

lemma seq {g : Tape M b c} (t : Seam U g) : Seam U (f.seq g) := by
  obtain ⟨_, u, p, q⟩ := s.back
  obtain ⟨_, v, l, r⟩ := t.back
  exact ⟨fun i => (s.free i).seq (t.free i), _, fun i => (v i).seq (u i), p.seq l, r.seq q⟩

lemma conjugate {d : Batch M.N} {q : Tape M c d} (t : Seam U q) {g : Tape M b d}
    {r} (v : g.Uses U r) :
    ∃ k : Tape M a c, k.Uses U r ∧ (k.seq q).Same U (f.seq g) := by
  obtain ⟨p, m, _, n⟩ := t.back
  refine ⟨_, ((s.free r).seq v).seq (m r), ?_⟩
  have h := (Tape.Same.refl (f.seq g)).seq n
  rw [Tape.seq_id] at h
  rwa [Tape.assoc _ p q]

lemma right {d : Batch M.N} (g : Tape M c d) :
    ((f.wl c).seq (g.wr b)).Same U ((g.wr a).seq (f.wl d)) :=
  ((g.uses_top).interchange (s.free (fun _ => ⊥)) (.of_forall fun _ => disjoint_bot_right)).symm

end Seam
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
