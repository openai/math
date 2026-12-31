module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale.LuffDetour
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Span

/-!
# Posing the Campaign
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


def Mirrors (q : Film l K S) (D : Depot K) (c F : Face)
    (T : J → Terrain l y) (T' : J → Terrain l y') (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) (u : J → ℝ) : Prop :=
  ∃ f, Slab V (q.collection D V c F T W).A (q.collection D V c F T' W).A (𝟙 _)
      (q.direct D c F T W k i) (q.direct D c F T' W k i) f ∧
    ∀ᶠ j in V.f, q.Swings D c F (T j) (T' j) (W j) (u j) (f j)

theorem Finale.mirrors
    (h : q.Finale β γ e d s A F T W k r)
    (h' : q.Finale β γ e d s A' F T' W k r')
    (l : D.Law) (ne : c.Nonempty)
    (hi : A.Fits β c F i) (hi' : A'.Fits β c F i)
    {M : Theme (StageIdx J)} {z : Years K M} {p : z.Buttons} {C : M.Patch}
    {m : M.Records} {w w' : M.Records → (S.theme (StageIdx J)).Records}
    {ρ : ℝ} {u : J → ℝ}
    (yard : Yard z (q.finalYears W) γ p (d.finalButtons W) s C
      (q.finalPatch T) (q.finalPatch T') c F w w' ρ)
    (plan : ∀ n, (w n).plan = (w' n).plan)
    (rolled : C.Fits γ c F (i.roll b m))
    (fk : k.Links i.data (w m)) (fk' : k.Links i.data (w' m))
    (pay : PosRate V u)
    (fare : ∀ᶠ j in V.f, (q.patch fun _ => T j).Fare (q.patch fun _ => T' j) frame c (u j)) :
    q.Mirrors D c F T T' W k i u := by
  have gz := yard.left.base
  let j := (C.landing F (finalTempo V) 0).stop F
  have fj : C.Fits γ c F j := gz.landing gz.sub h.active.time _
  let a := drawn w j
  let a' := drawn w' j
  have ha := yard.left.fits fj
  have ha' := yard.right.fits fj
  have span := yard.span l rolled fk fk' fj (h.gun ne hi ha rfl).delivers
    (h'.gun ne hi' ha' rfl).delivers
  have tac : ∀ᶠ j in V.f, q.Tack c F (T j) (T' j) (row a j) (row a' j) (u j) := by
    filter_upwards [h.active.rows_seat ne ha rfl,h'.active.rows_seat ne ha' rfl,fare]
      with k f f' v
    exact ⟨f, f', rfl, funext fun i => congrFun (plan j.data) ⟨k,i⟩, v⟩
  exact ⟨_, h.sweep h' l ne hi hi' ha rfl ha' rfl (yard.incl fj) span pay tac,
    tac.mono fun _ t => ⟨_, _, rfl, t, rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
