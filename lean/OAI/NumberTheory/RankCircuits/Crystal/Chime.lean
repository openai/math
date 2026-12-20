module
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl
public import OAI.NumberTheory.RankCircuits.Harp.Play

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

open Spectral
open Igneous.Rack (actorShift)

abbrev Wand (r : Rack) (u : Job E) := Grid u.d → r.Stroke u

/-- A stroke for each grid element, along which the given rod is struck. -/
def Chime (v : r.Rod u) (s : Wand r u) :=
  ∀ z x, u.bow (v x) z = Rack.hum (s z) x

namespace Chime
variable {v v' : r.Rod u} {s t : Wand r u}

lemma recall (a : r.Cord) : Chime (u:=u) (Rack.recall a) (Rack.strikeCord a) :=
  fun _ _ => Rack.recall_bow ..

lemma add (h : Chime v s) (g : Chime v' t) : Chime (v+v') (s+t) := by
  intro z x
  rw [Pi.add_apply,Bichar.add_left,h,g]
  unfold Rack.hum; exact (Bichar.add_right ..).symm

lemma compose (h : Chime v s)
    (f g : Grid u.d → Grid u.d) (e : ∀ x y, u.bow (f x) y = u.bow x (g y)) :
    Chime (f ∘ v) (s ∘ g) :=
  fun _ _ => (e ..).trans (h ..)

open Classical in
lemma entry [DecidableEq (r.Actor u)] (h : Chime v s) (f) (a b) :
    Rack.play (Rack.pluck v f) a b =
      ∑ z, if a = actorShift (s z) b then kern u.bow f z else 0 := by
  rw [Rack.play_eq]
  have g := Shift.row_affine (s := r.strum u) (r.pitch_perfect u) u.bow_perfect
    (fun x => v (a.1,x)) (fun z => s z a.1) (fun _ => 1)
    (fun x z => by rw [one_mul]; exact h z (a.1,x))
    (i := a) (v := f) (u := Rack.pluck v f) (fun _ => rfl) b
  simpa only [mul_one,Rack.strum_eq] using g

lemma pull (h : Chime v s) (g : Chime v' t) (p : Perm (r.Actor u))
    (move : ∀ z, p * actorShift (s z) = actorShift (t z) * p)
    (f a b) :
    Rack.play (Rack.pluck v f) a b =
      Rack.play (Rack.pluck v' f) (p a) (p b) := by
  classical
  rw [h.entry,g.entry]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Equiv.Perm.mul_apply, ← move, Equiv.Perm.mul_apply, Equiv.apply_eq_iff_eq]

end Chime

/-- Stroke for a oneRow rod. -/
def lash (b : r.Row) (w : r.Cols) : Wand r u :=
  Rack.strikeCord (Rack.insertCord b w)

lemma lash_chime (b : r.Row) (w : r.Cols) :
    Chime (u:=u) (Rack.oneRow b w) (lash b w) := Chime.recall _

lemma lash_at (b : r.Row) (w : r.Cols) (z : Grid u.d) (d j) :
    lash b w z d (b,j) = w d j • z := by
  simp [lash,Rack.strikeCord,Rack.insertCord]

lemma lash_off {b k : r.Row} (hne : k ≠ b) (w : r.Cols) (z : Grid u.d) (d j) :
    lash b w z d (k,j) = 0 := by
  simp [lash,Rack.strikeCord,Rack.insertCord,hne]

def masthead (p : Perm (r.Cell u)) : Perm (r.Actor u) :=
  Equiv.prodCongr (Equiv.refl _) p

lemma masthead_shift (p : Perm (r.Cell u)) {x y : r.Stroke u}
    (h : ∀ d, p * cellShift (x d) = cellShift (y d) * p) :
    masthead p * actorShift x = actorShift y * masthead p := by
  apply Equiv.ext; rintro ⟨d,i⟩
  exact Prod.ext rfl (DFunLike.congr_fun (h d) i)

lemma chase_pull [PlaceAPI] (a : StdDuet r) (i : Square.Focus u.K) (hi : u.Test i.p)
    (w : r.Cols) (f x y) :
    let p := masthead (spin a (plain (-Forecast.strain u i)))
    Rack.play (Rack.pluck (Forecast.bud u i ∘ Rack.oneRow (a.slot 0) w) f) x y =
      Rack.play (Rack.pluck (Rack.oneRow (a.slot 0) w) f) (p x) (p y) := by
  have r := lash_chime (u:=u) (a.slot 0) w
  apply (r.compose _ _ (Forecast.bud_dual u i hi)).pull r
  intro z
  apply masthead_shift
  intro d
  rw [spin_shift]
  congr 2
  simp only [Function.comp_apply]
  funext ⟨k,j⟩
  by_cases hk : k = a.slot 0
  · subst k
    rw [twirl_plain_h, lash_at, lash_at,map_zsmul]
    exact congrArg (fun y => _ • y) ((Forecast.strain u i).symm_apply_apply z)
  · rw [twirl_plain_out _ _ _ _ hk, lash_off hk,lash_off hk]

end Wire
end OAI.NumberTheory.RankCircuits.Crystal.Deck
