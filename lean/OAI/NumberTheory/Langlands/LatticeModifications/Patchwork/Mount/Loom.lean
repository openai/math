module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pigment

/-!
# Three-tone scheme
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Supply Easel

namespace Mount
variable {I : Type} {U : UFrame I} (p : Mount U)

def scheme : Scheme where
  col := p.col
  fan := p.d
  tone i := if i = p.c.name then .literal else if i = p.b.name then .mid else .old

lemma tone_a : p.scheme.tone p.a.name = .old := by simp [scheme,c,b]
lemma tone_b : p.scheme.tone p.b.name = .mid := by simp [scheme,c,b]
lemma tone_c : p.scheme.tone p.c.name = .literal := by simp [scheme]

variable {p} in
lemma Valid.choir (v : p.Valid) : p.scheme.Choir p.all p.tempo where
  valid := v.all
  nonempty := ⟨_,p.a_all⟩
  shape _ h := v.all_shape h
  tempo _ h := (p.synced h).1

lemma can_ab {d} (h : d ⊆ p.ab) : p.scheme.Can d := by
  left
  intro w hw
  have := h hw
  simp only [ab,Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with rfl|rfl <;> simp [tone_a,tone_b]

lemma can_bc {d} (h : d ⊆ p.bc) : p.scheme.Can d := by
  right
  intro w hw
  have := h hw
  simp only [bc,Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with rfl|rfl <;> simp [tone_b,tone_c]

end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
