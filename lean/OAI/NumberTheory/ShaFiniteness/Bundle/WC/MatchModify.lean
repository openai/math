module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Match

/-!
# Criterion to recognize a modification
-/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.WC.Coat.Matches
open Filter

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem modify_of_ge (A : W.Bundle) (L : A.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v)
    (d : W.Coat (A.modify L h).face)
    (i : d.bundle.Integral A A.obj.id)
    (s : ∀ v, d.bundle.Sync A A.obj.id v (A.loc v).id)
    (m : (A.modify L h).mass ≤ d.bundle.mass) :
    (A.modify L h).coat.Matches d := by
  have j := i.modify_right L h (fun v => by rw [(s v).hot]; exact fun _ hu => hu)
  exact symm ⟨j,j.inverse (fun _ => rfl) (fun _ => rfl) m,s⟩

end OAI.NumberTheory.ShaFiniteness.WC.Coat.Matches
