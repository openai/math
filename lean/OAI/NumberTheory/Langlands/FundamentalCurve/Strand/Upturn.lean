module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
Bridge from an identification of wire presentations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {R S : Arith}
  {F : TFun C R.B} {G : TFun C S.B} {D : WireSys C}

def FitsCuts (e : (R.wireOver F).Emb D) (f : (S.wireOver G).Emb D)
    (m : BasedMap F G) : Prop :=
  ∀ ⦃X⦄ (p : (F.bundle X).Cut), f (m.cut p) = e p

def Solo (m n : BasedTMap F G) : Prop :=
  Subsingleton (m.Iso n) ∧ Nonempty (m.Iso n)

theorem solo [BasedUniqueAPI] (m n : BasedTMap F G)
    (gen : F.FormGenerates false)
    (h : ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p) : Solo m n :=
  ⟨m.subsingleton_iso n gen, (m.nonempty_iso_iff n gen (by simp) (by simp)).mpr h⟩

def Identified (e : (R.wireOver F).Emb D) (f : (S.wireOver G).Emb D) : Prop :=
  (∀ m n, FitsCuts e f m → FitsCuts e f n → Solo m.toBasedTMap n.toBasedTMap) ∧
  ∃ m n, FitsCuts e f m ∧ FitsCuts f e n ∧
    Solo (m.toBasedTMap.seq n.toBasedTMap) (.id F) ∧
    Solo (n.toBasedTMap.seq m.toBasedTMap) (.id G)

variable {e : (R.wireOver F).Emb D} {f : (S.wireOver G).Emb D}

private theorem step [BasedLifts] (gen : F.FormGenerates false)
    (h : e.range ≤ f.range)
    (d : ∀ ⦃X⦄ (p : (F.bundle X).Cut) (q : (G.bundle X).Cut),
      e p = f q → (F.bundle X).d p = (G.bundle X).d q) :
    ∃ m, FitsCuts e f m := by
  obtain ⟨m,t⟩ := BasedLiftAPI.map F G (e.liftThrough f h) gen (by simp)
    (fun _ p _ ↦ (d p _ (WireSys.Emb.app_liftThrough ..).symm).symm)
  exact ⟨m, fun _ p ↦ by rw [t]; exact WireSys.Emb.app_liftThrough ..⟩

theorem identify [BasedLifts] [BasedUniqueAPI]
    (gen : F.FormGenerates false) (gen' : G.FormGenerates false)
    (h : e.range = f.range)
    (d : ∀ ⦃X⦄ (p : (F.bundle X).Cut) (q : (G.bundle X).Cut),
      e p = f q → (F.bundle X).d p = (G.bundle X).d q) :
    Identified e f := by
  constructor
  · intro m n hm hn
    exact solo _ _ gen fun _ p ↦ f.injective ((hm p).trans (hn p).symm)
  obtain ⟨m,hm⟩ := step gen h.le d
  obtain ⟨n,hn⟩ := step gen' h.ge (fun _ p q t ↦ (d q p t.symm).symm)
  refine ⟨m, n, hm, hn, solo _ _ gen ?_, solo _ _ gen' ?_⟩ <;>
    intro _ p <;> simp
  · exact e.injective ((hn _).trans (hm p))
  · exact f.injective ((hm _).trans (hn p))

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
