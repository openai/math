module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Moonlight

/-!
Eye residue agreement under stamping.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

namespace Libration
open scoped Ac
open Supply
variable {I : Type} {M : Machine I} {i : I} (p : Lamp (M.bench i))

def mist {a b} (f g : Mat (M.R i) (M.bench i).A a b) : Prop :=
  ∀ j k, p.eye.map (f.at j k).arr = p.eye.map (g.at j k).arr

namespace mist
private theorem tick {d e : Grade} (de : d = e) {X Y}
    {f g : Car (M.R i) (M.bench i).A d X Y} (h : p.eye.map f.arr = p.eye.map g.arr) :
    p.eye.map (f.regrade de).arr = p.eye.map (g.regrade de).arr := by
  cases de; exact h

variable {p} {a b} {f g : Mat (M.R i) (M.bench i).A a b} (h : mist p f g)
include h
set_option backward.isDefEq.respectTransparency.types false in
theorem wl (r) : mist p (f.wl r) (g.wl r) := by
  rintro ⟨m, j⟩ ⟨n, k⟩
  dsimp [Mat.at, Mat.wl, onlyAt]
  split
  · subst n; refine tick p _ ?_
    simp only [Car.whiskL, Car.mk, Car.arr, Bench.Eye.map_seq, Bench.Eye.map_wl]
    congr 2; exact h j k
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem wr (r) : mist p (f.wr r) (g.wr r) := by
  rintro ⟨j, m⟩ ⟨k, n⟩
  dsimp [Mat.at, Mat.wr, onlyAt]
  split
  · subst n; refine tick p _ ?_
    simp only [Car.whiskR, Car.whiskL, Car.mk, Car.arr, Bench.Eye.map_seq, Bench.Eye.map_wl]
    congr 4; exact h j k
  · rfl

private theorem line (j k) :
    p.eye.map ((M.bench i).F.map (M.off i a j) ≫ₐ (f.at j k).eval ≫ₐ
    (M.bench i).F.map (M.into i b k)) =
    p.eye.map ((M.bench i).F.map (M.off i a j) ≫ₐ (g.at j k).eval ≫ₐ
    (M.bench i).F.map (M.into i b k)) := by
  simp only [Ent.eval, Car.act, Bench.Eye.map_seq, Bench.Eye.map_wr, h j k]

theorem fire :
    p.eye.map (M.fire i f) = p.eye.map (M.fire i g) := by
  simp only [Machine.fire, Bench.Eye.map, AF.map_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => h.line j k

end mist
end Libration

namespace Playbill
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
 {B : Playbill M D ι} {a b : B.grove.V} (f g : B.grove.edge a b)

theorem horizontal_mist (d : D) (p : B.edict.Packet) {i : I} (k : M.Mask i)
    (l : Lamp (M.bench i))
    (e : l.eye.map ((f.shoot.val i).arr - (g.shoot.val i).arr) = 0) :
    Libration.mist l ((B.edgeMX (.horizontal f d) p).val i k)
    ((B.edgeMX (.horizontal g d) p).val i k) := by
  apply Libration.mist.wr
  apply Libration.mist.wl
  rw [Bench.Eye.map_sub, sub_eq_zero] at e
  exact fun _ _ => e

theorem Moonlight.agree_of_eye {v : Viewer M} (h : B.Moonlight v)
    (e : ∀ᶠi in B.edict.st.U.f, (v.lamp i).eye.map
    ((f.shoot.val i).arr - (g.shoot.val i).arr) = 0)
    (d : D) (p : B.edict.Packet) (ha : B.roll.live (a, d) p) (hb : B.roll.live (b, d) p) :
    B.roll.stroke (.horizontal f d) p = B.roll.stroke (.horizontal g d) p :=
  h.agrees _ _ d p ha hb <| e.mono fun i e =>
    (horizontal_mist f g d p (v.mask i) (v.lamp i) e).fire

end Playbill
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
