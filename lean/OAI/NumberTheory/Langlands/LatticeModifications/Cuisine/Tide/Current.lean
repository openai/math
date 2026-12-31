module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply

variable [Serre.Available.{0}] {I : Type} {M : Machine I}

/-- Nonempty path, allowing inverses, of tape arrows which
become isomorphisms on meals. -/
abbrev Current (s : Station I) (p : Lamps M)
    (firm : Prop) (node : Batch M.N → Prop) :=
  Route (meal s.U p) (fun a b f =>
    ∃ g : Tape M a b, mealMap s.U p g = f ∧ (firm → Hardy s p g)) node

variable {s : Station I} {p : Lamps M} {firm firm' : Prop}
variable {node node' : Batch M.N → Prop} {a b : Batch M.N}

theorem Current.mono {i} (f : firm' → firm) (n : ∀ a, node a → node' a)
    (w : Current s p firm node a b i) : Current s p firm' node' a b i := by
  apply w.change
  rintro _ _ ha hb _ ⟨_,e,h⟩
  exact .edge (n _ ha) (n _ hb) ⟨_,e,fun a => h (f a)⟩

variable {Z : Type}

def Switch (s : Station I) (r : Recipe s.U p Z) (wide : Qty → Prop)
    (firm : Prop) (node : Qty → Batch M.N → Prop) :=
  ∀ {x a b y m c y' m' c' i}, wide x →
    Swell M s x a y m c → Swell M s x b y' m' c' →
    Current s p firm (node x) a b i →
    ∀ z, i.hom.push (r.k x a z) = r.k x b z

theorem Switch.mono {r : Recipe s.U p Z} {W W' N N'}
    (h : Switch s r W firm N) (w : ∀ x, W' x → W x)
    (f : firm → firm') (n : ∀ x a, N' x a → N x a) :
    Switch s r W' firm' N' :=
  fun hw ha hb path => h (w _ hw) ha hb (Current.mono f (n _) path)

variable [GeneralizedBooleanAlgebra Z]

def Live (s : Station I) (r : Recipe s.U p Z) (wide : Qty → Prop) :=
  ∃ fee, r.Good s wide fee ∧ ∀ z, ContinuousOn (fun q => fee q z) {q | wide q}

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
