module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Music
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Powered
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-! # Unchanged ruler performances -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

abbrev upright (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    {s : Lab.Stencil σ F} (a : Dial x U F m d s) :
    Pole x U F m d s (Cache.Stand.coeff x U m) where
  dial := a
  via := .id _

inductive unison {G C : Type*} [Category C] (q : G → C) :
    ∀ v w, (q v ≅ q w) → Prop where
  | id (v) : unison q v v (.refl _)

variable {A B : x.Layouts}

/-- A single ruler playing at two layouts. -/
structure CommonDial (x : Years K S) (U : UFrame I) (A B : x.Layouts)
    (F : Face) (m : S.Records) (d : σ → ℕ) (s : Lab.Stencil σ F) where
  src : Dial (x.resize A) U F m d s
  also : src.ruler.Calibrated (bill (x.resize B) U F m).edict s

namespace CommonDial

variable (a : CommonDial x U A B F m d s)

abbrev tgt : Dial (x.resize B) U F m d s := ⟨_,a.also⟩

abbrev left := upright (x.resize A) U F m a.src
abbrev right := upright (x.resize B) U F m a.tgt

abbrev beat : Beat a.left a.right := unison a.left.rate

end CommonDial

abbrev unisonBeat {H : Heart} (a : Pole x U F m d s H) : Beat a a := unison a.rate

class FlatLaw : Prop where
  common {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {A B : x.Layouts} {p t} {σ : Type} [Fintype σ] {L : Daylot σ} :
    x.Enlarges U A B p t F m → L.Ok F t →
    Nonempty (CommonDial x U A B F m L.degree (L.stencil F))
  grow {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
    {A B : x.Layouts} {p t}
    (a : CommonDial x U A B F m d s) :
    x.Enlarges U A B p t F m → Sunny s →
    Music (x.enlarge U A B .direct F m) (fun _ _ _ => True) a.beat
  own {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
    {p t} (a : Dial x U F m d s) (c : Carriers (𝟙 (house x U F m))) :
    x.Grown U p t F m → Sunny s →
    (∀ v, c v v (DMap.objId _ _)) →
    Music (𝟙 _) c (unisonBeat (upright x U F m a))

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
