module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Rate

/-!
# Trial cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table
variable {t : Terrain} {R : Type} [CommRing R] {k : ℕ} {d : Desk t}

open ArithmeticIntersections.Packet

lemma Strong.horiz {x} (h : d.Horiz x) : Strong d x := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,rfl⟩

lemma Strong.inf {x y} (h : Strong d x) (k : Strong d y) : Strong d (x ⊓ y) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,d.sf.app_inf ..⟩

lemma Strong.iInf {I : Sort*} {x : I → d.F.Single} (h : ∀ i, Strong d (x i)) :
    Strong d (⨅ i, x i) := by
  choose y e using h
  exact ⟨_,((d.sf.hom Mat.one).map_iInf y).trans (iInf_congr e)⟩

lemma Strong.sup {x y} (h : Strong d x) (k : Strong d y) : Strong d (x ⊔ y) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,d.sf.app_sup ..⟩

lemma Strong.iSup {I : Sort*} {x : I → d.F.Single} (h : ∀ i, Strong d (x i)) :
    Strong d (⨆ i, x i) := by
  choose y e using h
  exact ⟨_,((d.sf.hom Mat.one).map_iSup y).trans (iSup_congr e)⟩

lemma flatInf {x y : d.F.Single} (h : d.Horiz x) (k : d.Horiz y) : d.Horiz (x ⊓ y) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,d.hf.app_inf ..⟩

lemma flatMany {I : Sort*} {x : I → d.F.Single} (h : ∀ i, d.Horiz (x i)) :
    d.Horiz (⨅ i, x i) := by
  choose y e using h
  exact ⟨_,((d.hf.hom Mat.one).map_iInf y).trans (iInf_congr e)⟩

namespace Chamber

variable {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R} (p : C.Play d c)

include p

lemma Play.pivot (q s) : d.Horiz (C.pivot q s) :=
  flatMany fun _ => flatMany fun _ =>
    flatInf (p.X _ (.inl ⟨_,rfl⟩)) (p.X _ (.inr ⟨_,rfl⟩))

lemma Play.test (q a s) : Strong d (C.test q a s) :=
  Strong.inf (.horiz (p.pivot ..)) (Strong.iInf fun _ => p.D _ _ _ (.inl ⟨_,rfl⟩))

end Chamber

namespace Chamber

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] (C : Chamber R k L) (f : RankHom L M)

lemma pivot_push (q s) : (C.push f).pivot q s = f (C.pivot q s) := by
  simp only [pivot, f.map_iInf, map_inf]
  rfl

lemma test_push (q a s) : (C.push f).test q a s = f (C.test q a s) := by
  rw [test,test,pivot_push,map_inf,f.map_iInf]; rfl

end Chamber

namespace Blade

/-- Goal on row a, offset and tolerance relative to q. -/
def trial (x : Blade R k d) (q e u : ℝ) (a) :=
  x.O.pos.ge (u*q) ⊓ x.C.test q a (e*q)

lemma trial_push (x : Blade R k d) {j} (f : d.Push j) (q e u a) :
    (x.push f).trial q e u a = f.f (x.trial q e u a) := by
  rw [trial,trial,push_C,Chamber.test_push,f.f.app_inf]
  rfl

variable {x : Blade R k d} {c r l q o} (h : x.Sharp c r l q o)
include h

lemma Sharp.offset (u) : d.Horiz (x.O.pos.ge u) := h.flat (.inl ⟨_,rfl⟩)

lemma Sharp.trial (e u a) : Strong d (x.trial q e u a) :=
  Strong.inf (.horiz (h.offset ..)) (h.play.test ..)

end Blade

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
