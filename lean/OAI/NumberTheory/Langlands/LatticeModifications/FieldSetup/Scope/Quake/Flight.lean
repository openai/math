module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Whorl

/-!
# Robust reachability

A certificate that a path works uniformly for all nearby tags, with
fixed length, angle and crossing cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q r a : l.Quake} {s t u : Bool}

abbrev retune (q : l.Quake) (z : S.Timbre p) : l.Quake := { q with tag := z }

def Flight (q : l.Quake) (s : Bool) (r : l.Quake) (t : Bool) : Prop :=
  ∃ (k : S.Leg → ℤ), r.tag = turned k q.tag ∧
  ∃ c n D, ∀ z, TagSynch D q.tag z →
    ∃ e : (q.retune z).String s ≃ (r.retune (turned k z)).String t,
    Braid c n e ∧ Shuttle k e

lemma Flight.trans (h : Flight q s r t) (h' : Flight r t a u) :
    Flight q s a u := by
  obtain ⟨k,hk,c,n,D,h⟩ := h
  obtain ⟨k',hk',c',n',D',h'⟩ := h'
  obtain ⟨d,hd⟩ := turned_continuous p k D'
  refine ⟨k+k',by rw [hk',hk,turned_add],max c c',n+n',max D d,fun z hz => ?_⟩
  obtain ⟨e,b,m⟩ := h z (hz.mono (le_max_left ..))
  obtain ⟨g,b',m'⟩ := h' (turned k z)
    (hk.symm ▸ hd (hz.mono (le_max_right ..)))
  rw [turned_add]
  exact ⟨_,(b.mono (le_max_left ..)).trans (b'.mono (le_max_right ..)),m.trans m'⟩

lemma Flight.symm (h : Flight q s r t) : Flight r t q s := by
  obtain ⟨k,hk,c,n,D,h⟩ := h
  have mk : q.tag = turned (-k) r.tag := by
    rw [hk,← turned_add,add_neg_cancel,turned_zero]
  obtain ⟨d,hd⟩ := turned_continuous p (-k) D
  refine ⟨-k,mk,c,n,d,fun z hz => ?_⟩
  specialize h (turned (-k) z) (mk.symm ▸ hd hz)
  rw [← turned_add,neg_add_cancel,turned_zero] at h
  obtain ⟨e,b,m⟩ := h
  exact ⟨_,b.symm,m.symm⟩

lemma Same.flight (h : Same q s r t) : Flight q s r t := by
  refine ⟨0,by rw [turned_zero,h.tag],0,1,0,fun z _ => ?_⟩
  rw [turned_zero]
  have g : Same (q.retune z) s (r.retune z) t := ⟨h.order,h.step,rfl⟩
  exact ⟨_,Strand.braid (.same g),g.shuttle⟩

lemma Rotate.retunes {i} (h : Rotate i q s r t) (z) :
    Rotate i (q.retune z) s (r.retune (turned (notch i) z)) t where
  shape := h.shape
  tag_i := by simp [turned,notch]
  tag_leg j hj := by simp [turned,notch,hj]
  tag_aux _ := rfl

lemma Rotate.flight {i} (h : Rotate i q s r t) : Flight q s r t :=
  ⟨notch i,h.shuttle.tag,0,1,0,fun z _ =>
    ⟨_,Strand.braid (.forward (h.retunes z)),(h.retunes z).shuttle⟩⟩
