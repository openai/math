module

public import OAI.NumberTheory.Langlands.WDPurity
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WD.String

/-!
# Classification and extensions of pure pairs

Deeper results, including P7 prop:adjacent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

/-- Classification and extension properties of pure pairs. -/
class PureTheory : Prop where
  /-- A pure pair decomposes into strings even without semisimplification. -/
  split {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {D : WD k W} {s : Scale k} {w : ℝ}
    (h : D.PureFor s w) :
    D.Split
  /-- Purity recovers actual isomorphism from coinvariants. -/
  iso_iff_coinv {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {D D' : WD k W} {s : Scale k} {w : ℝ}
    (h : D.PureFor s w) (h' : D'.PureFor s w) :
    D.Iso D' ↔ D.coinv.Iso D'.coinv
  /-- Purity recovers actual isomorphism from the Weil representation. -/
  iso_iff_r {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {D D' : WD k W} {s : Scale k} {w : ℝ}
    (h : D.PureFor s w) (h' : D'.PureFor s w) :
    D.Iso D' ↔ D.r.Iso D'.r
  /-- Purity implies vanishing of Hom from lower to higher arithmetic weight. -/
  subsingleton_hom {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {D D' : WD k W} {s : Scale k} {w w' : ℝ}
    (h : D.PureFor s w) (h' : D'.PureFor s w') (hw : w < w') :
    Subsingleton (D.Hom D')

  /-- Splitting after Frobenius semisimplification; single extension. -/
  fss_iso_prod {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {A B C : WD k W} {s : Scale k} {w v : ℝ}
    (e : A.SES B C) (h : A.PureFor s v) (h' : C.PureFor s w) (hv : v < w + 2) :
    B.fss.Iso (A.fss.prod C.fss)
  /-- Purity of fixed weight is closed under extension. -/
  pureFor_extension {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {A B C : WD k W} {s : Scale k} {w : ℝ}
    (e : A.SES B C) (h : A.PureFor s w) (h' : C.PureFor s w) :
    B.PureFor s w
  /-- Unique splitting when subobject slightly heavier than quotient. -/
  existsUnique_section {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {A B C : WD k W} {i : A.Hom B} {p : B.Hom C} {s : Scale k} {w v : ℝ}
    (e : ShortExact i p) (h : A.PureFor s v) (h' : C.PureFor s w)
    (hw : w < v) (hv : v < w + 2) :
    ∃! f : C.Hom B, Function.RightInverse f p
  /-- Filtered case of splitting after Frobenius semisimplification. -/
  fss_iso_pi {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W]
    {n : ℕ} (D : Fin (n + 1) → WD k W) (A : Fin n → WD k W)
    (s : Scale k) (w : Fin n → ℝ)
    (h0 : (D 0).Iso 0) (he : ∀ i, (D i.castSucc).SES (D i.succ) (A i))
    (h : ∀ i, (A i).PureFor s (w i)) (hw : ∀ i j, i < j → w i < w j + 2) :
    (D (Fin.last n)).fss.Iso (pi fun i => (A i).fss)

namespace PureFor
export PureTheory (split iso_iff_coinv iso_iff_r subsingleton_hom)
end PureFor

namespace SES
export PureTheory (fss_iso_prod pureFor_extension)
end SES

namespace ShortExact
export PureTheory (existsUnique_section)
end ShortExact

export PureTheory (fss_iso_pi)

end OAI.NumberTheory.Langlands.WD
