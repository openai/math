module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Surge
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Edge
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable {q : Primes}
variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]
variable [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {x : Sect W} {g : GA}
variable {R C J : AddSubgroup W} {b : ℕ} {w : W}
variable (h : Shelf q R C b)

/-!
## Level lowering

On a connected value `v` (in the right domain), specify its
 lowered value by S-level, Cartier and residue conditions.
Show consistency away from q (using original Iwahori level),
then build a spherical section with the lowered values.
-/

variable (q R C b) in
structure LowPoint (v y : W) : Prop where
  cartier : y ∈ C
  held : Held q ⊤ y
  residue : y - b • v ∈ R

section
omit [DistribMulAction QG W] [DistribMulAction GQ (Sect W)]
variable {v v' y y' : W}

lemma LowPoint.add (p : LowPoint q R C b v y) (p' : LowPoint q R C b v' y') :
    LowPoint q R C b (v+v') (y+y') where
  cartier := C.add_mem p.cartier p'.cartier
  held _ _ _ := by rw [smul_add, p.held.top, p'.held.top]
  residue := by
    rw [smul_add, add_sub_add_comm]
    exact R.add_mem p.residue p'.residue

variable (q R C b) in
def lowerPoint (v : W) : W :=
  Classical.epsilon (LowPoint q R C b v)

include h

lemma LowPoint.unique (p : LowPoint q R C b v y) (p' : LowPoint q R C b v y') :
    y = y' := by
  refine sub_eq_zero.mp (h.separates (p.held.sub p'.held) (C.sub_mem p.cartier p'.cartier) ?_)
  simpa using R.sub_mem p.residue p'.residue

lemma LowPoint.move (p : LowPoint q R C b v y)
    {a : Link} (ha : a.base = 1) (hi : evG q a.ga ∈ integral q)
    (ht : (evG q a.ga).c = 0) :
    LowPoint q R C b (a • v) (a • y) where
  cartier := h.anchor.plain p.cartier ha
  held := p.held.move hi
  residue := by
    rw [smul_comm, ← smul_sub]
    exact h.residue a 1 (by simp [ha]) ht _ p.residue

lemma Shelf.lowerPoint_ok (hc : v ∈ C) (hv : Held q (flag q 1) v) :
    LowPoint q R C b v (lowerPoint q R C b v) := by
  obtain ⟨z, hz⟩ := h.lift v hc hv
  exact Classical.epsilon_spec ⟨z, hz.1, hz.2.1, hz.2.2⟩

end

variable (s : Sound W)
include h s

namespace Shelf

lemma low_away (hx : Shallow q x) (hg : evG q g = 1) :
    LowPoint q R C b (x g) (lowerPoint q R C b (x g)) :=
  h.lowerPoint_ok (h.alt s hx.alt g) (s.held hg hx.fixed)

lemma low_compat (hx : Shallow q x)
    (γ : QG) (g : GA) (k : Kq q) (hg : evG q g = 1)
    (e : qrat q γ * kin q k = 1) :
    lowerPoint q R C b (x (irat γ * g * hereK q k)) =
      γ • lowerPoint q R C b (x g) := by
  -- Split k into SL part (absorbed into the link)
  -- and diagonal part (using original level).
  let d := diagA k.det
  let l := k * d⁻¹
  have hl : l.det = 1 := by simp [l, d]
  let r : Link := ⟨irat γ, 1, by simp⟩
  let a := r * tab q l hl
  have ha : a.base = 1 := by simp [a, r]
  have ev : evG q a.ga = kin q d⁻¹ := by
    simp [a, r, l, ← mul_assoc, e]
  have p := h.low_away s hx hg
  have z : x (irat γ * g * hereK q k) = a • x g := by
    have c : Commute g (hereK q l) :=
      commute_hereG _ (by rw [hg]; exact Commute.one_left _)
    have m : irat γ * g * hereK q k = a.ga * g * hereK q d := by
      change _ = irat γ * hereK q l * g * hereK q d
      rw [mul_assoc (irat γ) (hereK q l), ← c.eq, ← mul_assoc (irat γ),
          mul_assoc (_ * g), ← map_mul]
      simp [l]
    rw [m, ← Sect.shift_apply, hx.fixed d (diagA_mem_flag ..), s.carry _ ha]
  refine (h.low_away s hx (g := irat γ * g * hereK q k) (by simp [hg, e])).unique h ?_
  have y : γ • lowerPoint q R C b (x g) = a • lowerPoint q R C b (x g) := by
    unfold a
    rw [mul_smul, p.held.top, s.rat r γ rfl rfl]
  rw [z, y]
  refine p.move h ha ⟨_, ev.symm⟩ ?_
  rw [ev]
  unfold d
  rw [← map_inv, kin_diagA, diagA_c]

lemma spring_exists (hx : Shallow q x) :
    ∃ y : Sect W, Sph q y ∧
      ∀ g, evG q g = 1 → LowPoint q R C b (x g) (y g) := by
  let v g := lowerPoint q R C b (x g)
  obtain ⟨y, sph, val⟩ := extend_sph (dense_qrat q) v
    (x.smooth.mono fun _ e _ g _ => congrArg (lowerPoint q R C b) (e g))
    (h.low_compat s hx)
  exact ⟨y, sph, fun g hg => (val g hg).symm ▸ h.low_away s hx hg⟩

/-- Existence of Mazur lowering. -/
lemma spring [SMulCommClass GA GQ (Sect W)] :
    ∃ f : Sect W → Sect W, Runoff q f ∧
      ∀ x, Shallow q x → ∀ g, evG q g = 1 → f x g - b • x g ∈ R := by
  let f (x : Sect W) := Classical.epsilon (fun y : Sect W => Sph q y ∧
    ∀ g, evG q g = 1 → LowPoint q R C b (x g) (y g))
  have pt {x : Sect W} (hx : Shallow q x) :
      Sph q (f x) ∧ ∀ g, evG q g = 1 → LowPoint q R C b (x g) (f x g) :=
    Classical.epsilon_spec (h.spring_exists s hx)
  have away {u x} (e : evG q u = 1) (hx : Shallow q x) :
      f (u • x) = u • f x :=
    ext_away (dense_qrat q) fun g hg =>
      ((pt (hx.away e)).2 g hg).unique h ((pt hx).2 (g*u) (by simp [hg, e]))
  refine ⟨f, ⟨?_, away, fun hx => (pt hx).1, ?_⟩,
    fun _ hx g hg => ((pt hx).2 g hg).residue⟩
  · intro x y hx hy
    exact ext_away (dense_qrat q) fun g hg =>
      ((pt (hx.add hy)).2 g hg).unique h (((pt hx).2 g hg).add ((pt hy).2 g hg))
  · intro x hx hc
    exact s.centered (q:=q) fun z hz e => by rw [← away e hx, hc z hz]
