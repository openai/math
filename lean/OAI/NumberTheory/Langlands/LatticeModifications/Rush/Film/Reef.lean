module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Luff
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Dues

/-!
# Flag of wages at end plans, campaigned through a palette
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A A' : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}


structure Signal (q : Film l K S) (D : Depot K) (c : Face) (W : J → ℝ) where
  hue : ∀ j, q.Hue D c (W j)

namespace Signal

variable (v : q.Signal D c W)

abbrev huePad (F) (T : J → Terrain l y) :=
  fun j => Hue.atPad (v.hue j) F (T j)

abbrev dues (F) (T : J → Terrain l y)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) :=
  q.dues D c F T W k i (v.huePad F T)

structure Reef (V : UFrame J) (F : Face) (T : J → Terrain l y) : Prop where
  mast : ∀ᶠ j in V.f, q.Mast D c F (T j) (W j) (v.hue j)
  funds : ∃ h, ∀ᶠ j in V.f, ∀ ⦃u m⦄, q.Top c F (T j) u m →
    (D.Venue frame (q.years fun _ => W j) c m).Funds (orth c).base h (v.hue j u m)

lemma Reef.float {v : q.Signal D c W} {G} (h : v.Reef V F T) (le : G ⊆ F)
    (ne : c.Nonempty) (sub : c ⊆ G)
    (a : q.Active γ d s G T W) (l : D.Law) :
    Venue.Solvent V (q.collection D V c G T W).A (v.huePad G T) := by
  have seats : ∀ᶠ j in V.f, q.Top c F (T j) {(q.pad G (T j)).card} (q.pad G (T j)).data := by
    filter_upwards [a.rows] with j h
    obtain ⟨_,e⟩ := h
    have b := (e.seat sub).top ne e
    exact { b with under := b.under.mono le }
  obtain ⟨ci,f,b⟩ := a.stock l ne sub
  refine ⟨⟨ci,f,c.light s,b.mono (fun _ x => x.bench)⟩,?_,?_⟩
  · filter_upwards [h.mast,seats] with j m t using m.wage t
  · obtain ⟨k,r⟩ := h.funds
    refine ⟨k,?_⟩
    filter_upwards [r,seats] with j m t using m t

end Signal

lemma Solvent.dues_charge [BookLaw] {v : q.Signal D c W}
    (h : Venue.Solvent V (q.collection D V c F T W).A (v.huePad F T)) :
    IsCharge (C := (D.hub x c i).C.triCat) (v.dues F T k i) :=
  h.charge.pull _

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
