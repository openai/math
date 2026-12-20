module
public import OAI.NumberTheory.RankCircuits.Crystal.Series

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

namespace Series
variable {p : Fog} {X D : Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable {S : Series p X D} {d e : D} {f g : X → ℂ}

theorem At.plus (hf : S.At d f) (hg : S.At e g) :
    S.At (d+e) (fun x => f x + g x) :=
  (hf.inflate le_self_add).add (hg.inflate le_add_self)

theorem At.minus (hf : S.At d f) (hg : S.At e g) :
    S.At (d+e) (fun x => f x - g x) :=
  (hf.inflate le_self_add).sub (hg.inflate le_add_self)

theorem At.congr (hf : S.At d f) (h : ∀ x, g x = f x) :
    S.At d g := funext h ▸ hf

theorem Fr.congr (hf : S.Fr d f) (h : ∀ x, g x = f x) :
    S.Fr d g := funext h ▸ hf

theorem fr_c {c} (h : p.B 0 c) : S.Fr 0 (fun _ => c) :=
  (at_c h).fr

theorem Fr.div (hf : S.Fr d f) (hg : S.Fr e g) (u : ∀ x, p.Tight 0 (g x)) :
    S.Fr (d+e) (fun x => f x / g x) :=
  (hf.mul (hg.inv u)).congr fun _ => div_eq_mul_inv _ _

variable {n : ℕ}

theorem inv_one (hg : (S.soft n).At d g) (u : ∀ x, p.Same 1 (g x) 1) :
    (S.soft n).At (n • d) g⁻¹ := by
  have u' (x) := (u x).tight p.t1 (by decide)
  rw [←add_zero d]
  refine soft_inv hg u' (at_one.near fun x => ?_)
  simpa [(u' x).ne] using (u' x).inv.down.same (u x).symm

end Series
end OAI.NumberTheory.RankCircuits.Crystal
