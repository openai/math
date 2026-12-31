module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bare
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.BareProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LanternClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LightboxClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Bare representatives (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open scoped AG.Concrete

theorem bare_lantern (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (periodic : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)
    (n : ℕ) (npos : 0 < n) (E : Type) [Finite E] (σ : Equiv.Perm E) :
    BareLantern p k n E σ := by
  classical
  have := chowField k p
  have := wrapAPI k
  refine ⟨?_, Wick.charge_unique⟩
  intro w neutral L a
  let := Fintype.ofFinite E
  let R : Wall.Roster := { p, k, periodic, n, npos, E, σ, I := Unit }
  have : Subsingleton R.I := inferInstanceAs (Subsingleton Unit)
  let S : Wall.Shape R := ⟨fun _ => ⟨w,0,0⟩, fun _ => neutral⟩
  let i : R.I := ()
  change SlotLevel (S.profile i).word at L
  let W : Wall.Subpacket.Subbranch (Wall.Lightbox.hanging L) :=
    ⟨_, 𝟙 _, .of_isIso _, Wall.Lightbox.hanging L, ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩
  exact Wall.Lightbox.spark L (pi.lift (fun j => Fin.elim0 j.2)) ((lightbox R).2.1 S i L).2
    (lightbox_lantern L W) a

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
