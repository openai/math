module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleWard

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance

open Lab _root_.Filter Plaques
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {y : σ → ℝ} {t : RateTag} {r : ℝ}

open Till Film
open scoped NNRat

variable {q : Counter S σ}
    [Module ℚ≥0 q.dir.desk.E] [TillLaw] [Collapse.RateTheorem]
    {dim : ℕ}

lemma capAt_parchment {T : Till q.dir} (h : T.Equipped dim)
    {z x l m a} (p : Box q.dir.cone (q.dir.old.vec y) r z x l m a)
    (t : RateTag) (X) :
    ((parchment h X).meter (runeAt x l)).CapAt y t r
      (rateCap t l.length dim r m a * (T.home.P.fare z X).m) :=
  fun _ c => h.value_le p.ok p.aspect p.point ((c.smul p.unit).mono p.lower) l p.asks X

variable [BookLaw] [Price.InitialAPI]
    {I : Type} {U : UFrame I} {T : I → Till q.dir}

lemma capAt_scroll (v : Fleet U T dim) (hy : (orthant σ).NN y)
    {z x l m a} (p : Box q.dir.cone (q.dir.old.vec y) r z x l m a)
    (t : RateTag) (X) :
    ((scroll v X).meter (runeAt x l)).CapAt y t r
      (rateCap t l.length dim r m a * ((merger U T).P.fare z X).m) :=
  fun _ c => v.salary_value_le p.ok p.aspect p.point (c.eligible hy)
    ((c.smul p.unit).mono p.lower) l p.asks X

end Wall.Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications
