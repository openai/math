module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Shot
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Valid.Stretch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Rates

/-!
# Assembly

Agreement lets us read off horizontal rates and continuity on the wide
side, and vertical rates follow from the successful deposit on the aimed
axis.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Supply Emission PIT XP Keel Filter
open scoped _root_.Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  (P : Palm.Pawn x U F m p)

lemma assemble [Bakery.Kit] {b d n}
    (pos : 0 < P.a) (wide : P.a < P.A) (ne : F.Nonempty)
    (limit : Tendsto P.ε P.J.f (𝓝 0)) (nonneg : ∀ j, 0 ≤ P.ε j)
    (shade : ∀ᶠ i in U.f, (P.s i).Sound)
    (lit : P.t.LitUp U F P.A m n)
    (fits : ∀ j, (P.D j).Fits b d)
    (aim : ∀ j, AimsAt F P.A (P.ρ j) (P.Q j).ledger.heading)
    (lock : ∀ j w, Interlock (m.station U F) (P.υ j) P.k w (Live F P.A w) (P.ε j))
    (low : ∀ j w y, Live F P.A w y →
      OrdLE (m.station U F) w (P.k y true) (P.υ j 0 true) ∧
      OrdLE (m.station U F) w (P.υ j 0 true) (P.k y true)) :
    Stock P b d := by
  have agr := P.t.wide_agrees P.s lit.pledge.flat shade
  refine ⟨fits, aim, agr,
    { limit
      nonneg
      lock
      low := fun j => low j _ _
      continuous := ?_
      pos
      wide
      base := (fits 0).aboard.toFoundation
      pad := rfl
      face := ne
      horizontal := agr.rates lit.pledge.rates
      vertical := ?_ }⟩
  · intro w
    obtain ⟨r, hr, h⟩ := lit.pledge.quotes w
    exact ⟨_, hr, fun _ l => (agr.quote_iff ..).mpr (h _ l)⟩
  · intro j
    exact (aim j).rates (fits j).toValid.regular.toRates

lemma finish {b d}
    (h : Stock P b d) (ci : P.J.CI) (shade : ∀ᶠ i in U.f, (P.s i).Sound)
    (t : P.t.Backed U F P.a m b d)
    (w : P.w.Backed U F P.A m b d)
    (small : (P.t.pull P.pull).Backed P.V F P.a (m.pull P.pull) (fun j => b j.2) d)
    (large : (P.w.pull P.pull).Backed P.V F P.a (m.pull P.pull) (fun j => b j.2) d) :
    P.Fits b d :=
  ⟨t, w, shade, h.laminate.wide, ci, small, large, h.fits, h.aim, h.laminate.limit,
    h.laminate.nonneg, h.laminate.lock, h.laminate.low⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
