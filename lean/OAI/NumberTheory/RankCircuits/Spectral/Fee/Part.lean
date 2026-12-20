/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Mute

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Tally

set_option synthInstance.maxSize 1024

variable {G : Scale} {A : Arena G} {V : A.Obj} {S T : Set V.Aut}
  {L M N : Loss V}

/-- `Part S L M` says `M` contains `L` as a summand, both it and
the remainder muted by `S`. -/
structure Part (S : Set V.Aut) (L M : Loss V) : Prop where
  small : Mute S L
  split : ∃ R, Mute S R ∧ M = L+R

lemma Mute.refl (h : Mute S L) : Part S L L :=
  ⟨h, 0, mute_zero, (add_zero _).symm⟩

lemma Mute.rflPart (h : Mute S L) (e : L = M) : Part S L M :=
  e ▸ h.refl

lemma Mute.part_zero (h : Mute S M) : Part S (0 : Loss V) M :=
  ⟨mute_zero, M, h, (zero_add _).symm⟩

lemma Mute.inl (h : Mute S L) (g : Mute S M) : Part S L (L+M) :=
  ⟨h, M, g, rfl⟩

lemma Mute.inr (h : Mute S L) (g : Mute S M) : Part S M (L+M) :=
  ⟨g, L, h, add_comm ..⟩

namespace Part

lemma big (h : Part S L M) : Mute S M := by
  obtain ⟨R,r,rfl⟩ := h.split
  exact h.small.add r

lemma le (h : Part S L M) (X) : L X ≤ M X := by
  obtain ⟨R,_,rfl⟩ := h.split
  rw [add_apply]; cash

lemma mono (h : Part S L M) (e : S ⊆ T) : Part T L M := by
  obtain ⟨R,r,rfl⟩ := h.split
  exact (h.small.mono e).inl (r.mono e)

lemma trans (h : Part S L M) (g : Part S M N) : Part S L N := by
  obtain ⟨_,s,rfl⟩ := g.split
  obtain ⟨_,r,rfl⟩ := h.split
  exact ⟨h.small, _, r.add s, add_assoc ..⟩

lemma add {L' M'} (h : Part S L M) (g : Part S L' M') : Part S (L+L') (M+M') := by
  obtain ⟨_,s,rfl⟩ := g.split
  obtain ⟨_,r,rfl⟩ := h.split
  exact ⟨h.small.add g.small, _, r.add s, add_add_add_comm ..⟩

lemma smul_le (h : Part S L M) {a b : G.R} (e : a ≤ b) : Part S (a • L) (b • M) := by
  obtain ⟨_,r,rfl⟩ := h.split
  refine ⟨h.small.smul _, _, (h.small.smul (b - max a 0)).add (r.smul b), ?_⟩
  ext X
  simp only [smul_apply,add_apply]
  cash

lemma smul (h : Part S L M) (a : G.R) : Part S (a • L) (a • M) :=
  h.smul_le le_rfl

/-- The residual after removing a summand. -/
def rest (h : Part S L M) : Loss V := h.split.choose

lemma mute_rest (h : Part S L M) : Mute S h.rest :=
  h.split.choose_spec.1

lemma rebuild (h : Part S L M) : M = L + h.rest :=
  h.split.choose_spec.2

lemma rest_apply (h : Part S L M) (X) : h.rest X = M X - L X :=
  eq_sub_of_add_eq' (congrArg (fun D : Loss V => D X) h.rebuild.symm)

end Part

open scoped Classical in
lemma split_rsum {I : NSA.Obj.{0}} [G.Small I] {f : I → Loss V}
    (lf : Legal f) (i : I) :
    rsum f = f i + rsum (fun j => if i = j then 0 else f j) := by
  rw [← rsum_spike i (f i), ← rsum_add (by legal) (by legal)]
  congr 1; funext j; split <;> simp_all

lemma part_rsum {I : NSA.Obj.{0}} [G.Small I] {f : I → Loss V}
    (h : ∀ i, Mute S (f i)) (lf : Legal f) (i : I) : Part S (f i) (rsum f) := by
  classical
  refine ⟨h i, _, Mute.rsum fun j => ?_, split_rsum lf i⟩
  split
  · exact mute_zero
  · exact h j

end OAI.NumberTheory.RankCircuits.Arena.Loss
