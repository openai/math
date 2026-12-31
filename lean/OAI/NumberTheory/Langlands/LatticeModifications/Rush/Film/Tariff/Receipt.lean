module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
An individual receipt (point of payment) at an age old enough
to reflect through the shot. Cost and settlement geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}
  {a : q.Tariff D} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {k : Shift x b (q.finalYears W)} {r : ℝ}
  {i : R.Pad U}

structure Receipt (a : q.Tariff D) (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (c F : Face) (T : J → Terrain l y) (W : J → ℝ) (k : Shift x b (q.finalYears W))
    (i : R.Pad U) (r : ℝ) : Prop where
  shot : q.Shot e d s c F T W k i r
  pocket : a.Pocket V c F T W

namespace Receipt

variable (h : a.Receipt e d s c F T W k i r)
include h

lemma crew (w : D.Law) : Venue.Crew V (terminals q D c F T W) :=
  let ⟨ci, f, b⟩ := h.shot.choir.stock w
  ⟨ci, f, c.light s, b.mono fun _ x => x.bench⟩

lemma solvent (w : D.Law) : Venue.Solvent V (terminals q D c F T W) (a.fees c F T W) :=
  ⟨h.crew w, h.pocket⟩

variable [Theme.GrowLaw] [CableKit]

lemma pos (w : D.Law) : 0 < r :=
  (h.shot.direct_passport w).pos

variable [Price.InitialAPI] [BookLaw]

lemma through (w : D.Law) :
    (D.hub x c i).Through (orth c).base (a.collect c F T W k i) :=
  have hz := (orth c).tube_subset_ctube (orth c).base_mem
  h.pocket.bill_through (h.crew w) hz ((h.shot.direct_passport w).quotes hz)

lemma funds (w : D.Law) {z} (hz : z ∈ (orth c).ctube) {m : ℝ}
    (f : ∀ᶠ j in V.f, (q.terminal D c F (T j) (W j)).Funds z m (a.fee c F (T j) (W j))) :
    (D.hub x c i).Funds z (m * r) (a.collect c F T W k i) :=
  let hp : Venue.Purse _ (terminals q D c F T W) z (a.fees c F T W) := ⟨h.pocket.eventually, m, f⟩
  hp.bill_funds (h.crew w) hz f ((h.shot.direct_passport w).quotes hz)

end Receipt

/-- Each pad in the campaign can claim. -/
structure Counter (a : q.Tariff D) (β : TempoBand U) (γ : TempoBand (stage V))
    (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ) (A : R.Patch) (c F : Face)
    (T : J → Terrain l y) (W : J → ℝ) (k : Shift x b (q.finalYears W))
    (R₀ : Face → ℝ) : Prop where
  finale : q.Finale β γ e d s A F T W k R₀
  pocket : a.Pocket V c F T W
  ne : c.Nonempty

variable {R₀ : Face → ℝ}

lemma Counter.receipt (h : a.Counter β γ e d s A c F T W k R₀) (hi : A.Fits β c F i) :
    a.Receipt e d s c F T W k i (R₀ c) :=
  ⟨h.finale.shot h.ne hi, h.pocket⟩

variable [Theme.GrowLaw] [CableKit] [BookLaw]

namespace Counter

variable (h : a.Counter β γ e d s A c F T W k R₀)
include h

lemma walk (w : D.Law) {i' : R.Pad U} (hi : A.Fits β c F i)
    (hi' : A.Fits β c F i') (t : i.tempo ≤ i'.tempo) :
    (D.walk x A c F i i').pull (a.collect c F T W k i') = a.collect c F T W k i :=
  ((h.receipt hi).solvent w).bill_comp (h.finale.before w h.ne hi hi' t)

end Counter

lemma Receipt.previous {L : Type} {Z : UFrame L} {H : Theme L} {z : Years K H}
    {t : z.Buttons} {b' : Z.Branch U} {k' : Shift z b' x}
    {m : Shift z (b'.trans b) (q.finalYears W)}
    {o : H.Pad Z} {n : R.Records} {u v : ℝ}
    (w : D.Law) (ch : k'.Chains k m)
    (el : k'.Air t e s c o.data n u)
    (h : a.Receipt e d s c F T W k (o.roll b' n) r)
    (h' : q.Shot t d s c F T W m o v) :
    (D.emit k' c o.data n).pull (a.collect c F T W k (o.roll b' n)) =
      a.collect c F T W m o :=
  (h.solvent w).bill_comp (h.shot.previous w ch el h')

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
