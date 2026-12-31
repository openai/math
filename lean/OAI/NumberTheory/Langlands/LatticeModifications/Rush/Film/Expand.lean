module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale

/-!
# Expanding the terrain
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}

variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r : Face → ℝ}
  {i : R.Pad U}

variable {y' : ℕ → g.QuakeShape} {T' : J → Terrain l y'} {F' : Face}

/-- Move a seat into a larger campaign. -/
abbrev reseat (q : Film l K S) (D : Depot K) (c F F' : Face)
    (t : Terrain l y) (t' : Terrain l y') (w : ℝ) :
    (q.terminal D c F t w).C ⟶ (q.terminal D c F' t' w).C :=
  D.walk (q.years fun _ => w) (q.patch fun _ => t') c F' (q.pad F t) (q.pad F' t')

structure Expands (q : Film l K S) (γ : TempoBand (stage V)) (d : q.Dials) (s : ℕ → ℕ)
    (F F' : Face) (T : J → Terrain l y) (T' : J → Terrain l y') (W : J → ℝ) : Prop where
  left : q.Active γ d s F T W
  right : q.Active γ d s F' T' W
  le : F ⊆ F'
  opens : (q.finalPatch T).Opens (q.finalPatch T') γ F

namespace Expands

variable (h : q.Expands γ d s F F' T T' W) (ne : c.Nonempty) (sub : c ⊆ F)
include h ne sub

omit [Serre.Available] in
lemma stretch :
    (q.finalYears W).Stretch γ (d.finalButtons W) s (q.finalPatch T) (q.finalPatch T') c F F' :=
  ⟨⟨h.left.sunrise,ne,sub⟩,⟨h.right.sunrise,ne,sub.trans h.le⟩,h.le,h.opens⟩

variable [Theme.GrowLaw]

lemma passport (l : D.Law) :
    ∀ᶠ j in V.f,
      (q.terminal D c F (T j) (W j)).Passport (q.terminal D c F' (T' j) (W j)) (.id _) 1
        (q.reseat D c F F' (T j) (T' j) (W j)) ∧
      IsIso (q.reseat D c F F' (T j) (T' j) (W j)) := by
  obtain ⟨δ,f,v⟩ := h.right.festival ne (sub.trans h.le)
  have m := (h.stretch ne sub).fits (h.left.pad sub)
  filter_upwards [f.rows,Years.Festival.piece m v,
      Years.Festival.piece (h.right.pad (sub.trans h.le)) v] with j g u u'
  exact ⟨g.passport l.toBasicLaw u u' le_rfl,(g.tracks l.toBasicLaw).iso u u' rfl⟩

open Lab
variable [CableKit] [Price.InitialAPI] [BookLaw]

lemma after {a a' : ℝ} (l : D.Law) (ti : γ.time (i.tempo.roll b))
    (u : q.Shot e d s c F T W k i a) (u' : q.Shot e d s c F' T' W k i a') :
    Slab V (q.collection D V c F T W).A (q.collection D V c F' T' W).A (𝟙 _)
      (q.direct D c F T W k i) (q.direct D c F' T' W k i)
      (fun j => q.reseat D c F F' (T j) (T' j) (W j)) :=
  let ⟨_,f,v⟩ := h.right.festival ne (sub.trans h.le)
  u.delivers.after l u'.delivers (h.stretch ne sub) f ti (h.left.pad sub)
    (h.right.pad (sub.trans h.le)) le_rfl v v (.of_forall fun _ => le_rfl)

end Expands
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
