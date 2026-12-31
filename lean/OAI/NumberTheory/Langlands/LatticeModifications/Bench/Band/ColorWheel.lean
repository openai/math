module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
public import OAI.NumberTheory.Langlands.Stock.Tight.TightBind

/-!
# Harnesses annually

The annual prize is enough; indexing need not be fixed in advance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

variable {A N : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    [Tensor N] [Abel N] [Measured N]

/-- Conditions at a single year's bench with a single wire payload. -/
structure Band (r : TFun N A) {B : Bench} (u : AF N B.N)
    {W : Stock A B.S} (l : B.Bind W) : Prop where
  d : W.F.Scales 1
  sound : W.Sound
  fits : l.Fits
  aligned : Nonempty (AI r.toAF (u.seq l.t.toAF))
  rote : W.A.Rote r

lemma Band.tight {K : Ac.{0}} [Tensor K] [QLinear K] (u : AF N K)
    {t : TFun K A} {S} {W : Stock A S} [W.Sound] (v : W.Tight t)
    {r : TFun N A} (a : Nonempty (AI r.toAF (u.seq t.toAF)))
    (d : W.F.Scales 1) (h : W.A.Rote r) :
    Band r (u.seq t.expand.toAF) v.bind :=
  ⟨d, inferInstance, v.fits, a, h⟩

lemma Band.weight {B : Bench} {u : AF N B.N} {W : Stock A B.S}
    {l : B.Bind W} {r : TFun N A} (h : Band r u l) (x) :
    B.rank (u x) = len A (r x) :=
  (h.fits.weight h.d _).symm.trans ((len A).iso (h.aligned.some.app x)).symm


variable {I : Type} {B : I → Bench} {r : TFun N A}
    {u : (i : I) → AF N (B i).N}
    {W : ∀ i, Stock A (B i).S} {l : ∀ i, (B i).Bind (W i)}

namespace Band

abbrev binding (h : ∀ i, Band r (u i) (l i)) : Binding B W :=
  ⟨l, fun i => (h i).fits⟩

abbrev cart (h : ∀ i, Band r (u i) (l i))
    (d : ∀ x, len A (r x) = len N x) : Cart B N :=
  ⟨u, fun i x => ((h i).weight x).trans (d x)⟩

lemma regalia (k : Cart B N) (h : ∀ i, Band r (k.take i) (l i)) :
    k.Regalia (binding h) r :=
  ⟨fun i => (h i).d, fun i => (h i).sound,
    fun i => (h i).aligned, fun i => (h i).rote⟩

end Band
end OAI.NumberTheory.Langlands.LatticeModifications.Bench
