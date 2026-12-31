module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.SlabBill

/-!
Terrain extension and reseating.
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

namespace Receipt

variable (h : a.Receipt e d s c F T W k i r)
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

include h

lemma expand (w : D.Law) {y' : ℕ → g.QuakeShape} {T' : J → Terrain l y'} {F' : Face}
    {r'} (h' : a.Receipt e d s c F' T' W k i r')
    (e : q.Expands γ d s F F' T T' W)
    (ne : c.Nonempty) (sub : c ⊆ F) (ti : γ.time (i.tempo.roll b))
    (u : ∀ᶠ j in V.f,
      (q.reseat D c F F' (T j) (T' j) (W j)).pull (a.fee c F' (T' j) (W j)) =
        a.fee c F (T j) (W j)) :
    a.collect c F T W k i = a.collect c F' T' W k i :=
  calc
    _ = DG.DMap.pull (𝟙 (D.hub x c i).C) (a.collect c F' T' W k i) :=
      ((h.solvent w).slab_bill (h'.solvent w)
        (e.after ne sub w ti h.shot h'.shot) u).symm
    _ = _ := (h'.through w).isCharge.pull_id

end Receipt

variable {R₀ : Face → ℝ} [Theme.GrowLaw] [CableKit] [BookLaw]

namespace Counter

variable (h : a.Counter β γ e d s A c F T W k R₀)
include h

variable [Price.InitialAPI] {A' : R.Patch} {R₁ : Face → ℝ}

lemma full (w : D.Law) (u : a.Uniform V c F T W)
    (h' : a.Counter β γ e d s A' c c T W k R₁)
    (hi : A.Fits β c F i) (hi' : A'.Fits β c c i) :
    a.collect c c T W k i = a.collect c F T W k i :=
  (h'.receipt hi').expand w (h.receipt hi)
    ⟨h'.finale.active, h.finale.active, hi.pal.1.trans hi.pal.2, fun _ _ g => g⟩
    h.ne le_rfl (h.finale.rolls hi.in_time) u.honors

lemma walk_full (w : D.Law) (u : a.Uniform V c F T W)
    (h' : a.Counter β γ e d s A' c c T W k R₁) {i'}
    (hi : A.Fits β c F i) (hi' : A'.Fits β c c i)
    (he : A.Fits β c F i') (t : i.tempo ≤ i'.tempo) :
    (D.walk x A c F i i').pull (a.collect c F T W k i') = a.collect c c T W k i :=
  (h.walk w hi he t).trans (h.full w u h' hi hi').symm

end Counter

end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
