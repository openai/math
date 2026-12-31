module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Coverage with anchors, for unary slots

For ordinary sources the forward coverage may cost a bounded, fixed
amount of extra anchoring in the source.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open Supply

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {v w : ℕ → S.QuakeShape}

def East (t : Terrain l v) (u : Terrain l w) (J : S.Jog) (j : ℕ)
    (extra : t.venue.Pose {j} → ℕ → Prop) :=
  ∀ n, ∃ m, ∀ x : t.venue.Pose {j}, x.Tier n → extra x n →
    ∃ y : u.venue.Pose {j}, y.Tier m ∧ y.Moored m ∧ Terrain.Hashes (fun _ => J) x y

structure Routes (t : Terrain l v) (u : Terrain l w) (J : S.Jog) (j : ℕ) : Prop where
  west (n : ℕ) : ∃ m, ∀ y : u.venue.Pose {j}, y.Tier n → y.Moored n →
    ∃ x : t.venue.Pose {j}, x.Tier m ∧ x.Moored m ∧ Terrain.Hashes (fun _ => J) x y
  east : East t u J j (fun x n => x.Moored n) ∨
    ((v j).Ordinary ∧ ∃ d : ℝ, 1 ≤ d ∧ East t u J j (fun x n => x.Anchored d n))

end

class SailKit : Prop extends JogKit where
  routes {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {v w : ℕ → S.QuakeShape}
    {f : Face} {t : Terrain l v} {u : Terrain l w} {J : S.Jog} {j : ℕ} :
    Path f t u (fun _ => J) {j} → Routes t u J j

end OAI.NumberTheory.Langlands.LatticeModifications.Author
