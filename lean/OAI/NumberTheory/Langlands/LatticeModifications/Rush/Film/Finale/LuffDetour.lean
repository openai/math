module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale.RushDetour

/-!
# Detour: sweep through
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

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

namespace Finale

abbrev isle (q : Film l K S) (D : Depot K) (c : Face) (W : J → ℝ)
    (a : (S.theme (StageIdx J)).Pad (stage V)) :=
  D.crowd (W := V) (Z := fun _ => frame) (q.finalYears W) (.id _) c a.data

abbrev turn (q : Film l K S) (D : Depot K) (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) (a : (S.theme (StageIdx J)).Pad (stage V)) :=
  D.sendOff (W := V) (Z := fun _ => frame) k (q.finalPatch T) (.id _) c F i a

lemma out {a : (S.theme (StageIdx J)).Pad (stage V)}
    (h : q.Finale β γ e d s A F T W k r) (l : D.Law)
    (ne : c.Nonempty) (hi : A.Fits β c F i)
    (ha : (q.finalPatch T).Fits γ c F a) (ta : a.tempo = finalTempo V) :
    Slab V (q.collection D V c F T W).A (isle q D c W a).A (𝟙 _)
      (q.direct D c F T W k i) (turn q D c F T W k i a)
      (fun j => D.walk (q.years fun _ => W j) (q.patch fun _ => T j) c F
        (q.pad F (T j)) (row a j)) := by
  have sub := hi.pal.1.trans hi.pal.2
  obtain ⟨δ,f,v⟩ := h.active.festival ne sub
  exact (h.shot ne hi).delivers.after l (h.gun ne hi ha ta).delivers
    ⟨⟨h.active.sunrise,ne,sub⟩,⟨h.active.sunrise,ne,sub⟩,le_rfl,fun _ _ z => z⟩ f
    (h.rolls hi.in_time) (h.active.pad sub) ha ta.ge v (ta.symm ▸ v) (.of_forall fun _ => le_rfl)

theorem sweep {a a' : (S.theme (StageIdx J)).Pad (stage V)} {ρ : ℝ} {u : J → ℝ}
    (h : q.Finale β γ e d s A F T W k r)
    (h' : q.Finale β γ e d s A' F T' W k r')
    (l : D.Law) (ne : c.Nonempty)
    (hi : A.Fits β c F i) (hi' : A'.Fits β c F i)
    (ha : (q.finalPatch T).Fits γ c F a) (ta : a.tempo = finalTempo V)
    (ha' : (q.finalPatch T').Fits γ c F a') (ta' : a'.tempo = finalTempo V)
    (inc : (q.finalYears W).Incl (stage V) (d.finalButtons _) s c a.data a'.data ρ)
    (span : D.dispatch k (q.finalPatch T) c F i a ≫ D.incl _ _ _ a.data a'.data =
      D.dispatch k (q.finalPatch T') c F i a')
    (pay : PosRate V u)
    (tac : ∀ᶠ j in V.f, q.Tack c F (T j) (T' j) (row a j) (row a' j) (u j)) :
    Slab V (q.collection D V c F T W).A (q.collection D V c F T' W).A (𝟙 _)
      (q.direct D c F T W k i) (q.direct D c F T' W k i)
      (fun j => q.tack D c F (T j) (T' j) (W j) (row a j) (row a' j)) := by
  have g := (h.gun ne hi ha ta).choir
  have g' := (h'.gun ne hi' ha' ta').choir
  have rows : ∀ᶠ j in V.f, (q.years fun _ => W j).Incl frame (d.buttons _) s c
      (row a j).data (row a' j).data (u j) := by
    filter_upwards [h.active.rows,h'.active.rows,tac] with j r r' b
    exact b.incl ne r.choose_spec r'.choose_spec
  have mid : Slab V (isle q D c W a).A (isle q D c W a').A (𝟙 _)
      (turn q D c F T W k i a) (turn q D c F T' W k i a')
      (fun j => D.incl frame (q.years fun _ => W j) c (row a j).data (row a' j).data) := by
    constructor
    · exact (Window.id ..).cheap (g.stock l) (g'.stock l) pay.choose_spec.2
        (rows.mono fun _ b => l.base.incl b)
    · erw [Category.id_comp]
      unfold turn Depot.sendOff
      rw [← span, Category.assoc,
        (l.scanRules.incl g.ci g.bij pay inc rows).w]
      exact (Category.assoc _ _ _).symm
  have full := (h.out l ne hi ha ta).comp (mid.comp (h'.detour ne hi' l ha' ta'))
  rw [Category.id_comp,Category.id_comp] at full
  exact full

end Finale
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
