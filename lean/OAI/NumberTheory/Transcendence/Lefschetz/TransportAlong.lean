module

public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeAlong
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! # Monodromy compatibility along a base change -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell.Along

variable {S T : Scheme.{0}} {u : S ⟶ T}
    {A : Cell (SFT S)} {B : Cell (SFT T)}
    {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (R : Type) [Ring R] (i : ℤ) (f : Along A B u)

lemma evB_probePull {e : C(U, S.pt ℂ)} {d : C(U, T.pt ℂ)}
    (h : ∀ p, u.pt (e p) = d p) (p : U)
    {s : S.pt ℂ} {t : T.pt ℂ}
    (he : e p = s) (hd : d p = t) (hu : u.pt s = t)
    (x) :
    A.evB R i e p he (f.probePull R i h x) =
      f.pullB R i hu (B.evB R i d p hd x) :=
  f.evB_probePull_eq_pullS R i h p he hd hu x

lemma pullB_trPath {e : C(U, S.pt ℂ)} {d : C(V, T.pt ℂ)}
    (hA : A.Stiff (SFT.anOver S) e) (hB : B.Stiff (SFT.anOver T) d)
    {a a' : U} {b b' : V} (p : Path a a') (q : Path b b')
    (h : ∀ t, u.pt (e (p t)) = d (q t))
    (h₀ : u.pt (e a) = d b) (h₁ : u.pt (e a') = d b')
    (x : B.HB (d b) R i) :
    f.pullB R i h₁ (hB.trPath R i q x) =
      hA.trPath R i p (f.pullB R i h₀ x) := by
  obtain ⟨y, rfl, eq⟩ := hB.trPath_exists R i q x
  rw [← eq]
  let c := e.comp p.toContinuousMap
  let g := d.comp q.toContinuousMap
  have hh t : u.pt (c t) = g t := h t
  exact (f.evB_probePull R i hh 1 (congrArg e p.target) (congrArg d q.target) h₁ y).symm.trans
    ((hA.trPath_path R i p _).symm.trans (congrArg _ (f.evB_probePull R i hh 0
      (congrArg e p.source) (congrArg d q.source) h₀ y)))

lemma pullB_tr {e : C(U, S.pt ℂ)} {d : C(U, T.pt ℂ)}
    (hA : A.Stiff (SFT.anOver S) e) (hB : B.Stiff (SFT.anOver T) d)
    (h : ∀ t, u.pt (e t) = d t)
    {a a' : U} (p : Path.Homotopic.Quotient a a')
    (x : B.HB (d a) R i) :
    f.pullB R i (h a') (hB.tr R i p x) =
      hA.tr R i p (f.pullB R i (h a) x) := by
  induction p with | mk p => exact f.pullB_trPath R i hA hB p p (fun _ => h _) _ _ x

end OAI.NumberTheory.Transcendence.Cell.Along
