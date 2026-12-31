module

public import OAI.NumberTheory.Langlands.Low.Door.Step
public import OAI.NumberTheory.Langlands.ThroughCenter
import OAI.NumberTheory.Langlands.Wires.Running.Swap

/-! # Covering recognized cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

open LatticeModifications

/-- Through-matrices of empty support come from wires. -/
def Maximal (D : Cloud) : Prop :=
  ∀ {X Y} (a : D.W.Mat X Y), D.R.stored.Supports ⊥ a → ∃ f, D.W.wire.map f = a

omit [Wires.ExtensionKit] in
lemma maximal_center (D : Cloud) : Maximal D.center :=
  fun a => (D.R.center_passive a).mpr

lemma cover (m : Maximal D) {hd : 0 < d} {u : Sb (win d (F X))} (hu : L.On hd u) :
    ∃ E, rank F E = 1 ∧ ∃ p : Mor (X ⊗ₒ E) (X ⊗ₒ E),
      (gear F hd).c.map p ⊤ = (gear F hd).c.wr u E := by
  obtain ⟨a,h⟩ := hu
  obtain ⟨E,hE,g,hg,he⟩ := D.R.supported_column D.handles h.free
  obtain ⟨p,rfl⟩ := m g hg
  refine ⟨E,(L.rank_eq E).trans hE,p,?_⟩
  apply ((L.push p (L.top hd _)).eq (L.cyl E h)).mp
  rw [Mor.push_top]
  exact he

include L in
lemma ranks (r : ℝ) (hr : 0 < r) : ∃ X, rank F X = r := by
  obtain ⟨X,h⟩ := D.W.has_rank r hr.le
  exact ⟨X,(L.rank_eq _).trans h⟩

/-- Pair with `ranks` to get `Custodian.Stock`. -/
lemma ready (m : Maximal D) (s : Spigot.Supply D.W.rank) (hd : 0 < d)
    (f : ∀ {E}, D.W.rank E = 1 → (gear F hd).c.Floats E) :
    (Mirror.Shop.mk (L.shelf hd) (fun _ => True)).Ready where
  rotors := by
    show Spigot.Supply (rank F)
    rwa [funext L.rank_eq]
  floats {E} h := f ((L.rank_eq E).symm.trans h)
  covers {_ _} h := by
    obtain ⟨E,hE,p,hp⟩ := L.cover m h
    exact ⟨E,_,hE,p,trivial,hp⟩

lemma gear_on (m : Maximal D) (s : Spigot.Supply D.W.rank) (hd : 0 < d)
    (f : ∀ {E}, D.W.rank E = 1 → (gear F hd).c.Floats E)
    (all : ∀ {X} (u : Sb (win d (F X))), L.On hd u) : (gear F hd).On where
  rotors := (L.ready m s hd @f).rotors
  floats h := (L.ready m s hd @f).floats h
  ranks := L.ranks
  covers u := by
    obtain ⟨E,hE,p,hp⟩ := L.cover m (all u)
    exact ⟨E,_,(L.ready m s hd @f).floats hE,p,hp⟩

end Door
end OAI.NumberTheory.Langlands.Low
