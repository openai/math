module
public import OAI.NumberTheory.RankCircuits.Crystal.Shunt
public import OAI.NumberTheory.RankCircuits.Crystal.Flywheel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)


variable (a : StdDuet r) (w : r.Cols)

def pinion (j : Fin 2) (z : Grid u.d) (d : r.Tile) : Cord r u :=
  fun k i => if i = j then w d k • z else 0

lemma lash_thread (j : Fin 2) (z : Grid u.d) (d : r.Tile) :
    lash (a.slot j) w z d = thread a (pinion w j z d) := by
  funext ⟨k,l⟩
  rcases in_or_out a k with ⟨i,rfl⟩|h
  · rw [thread_at,pinion]
    split
    · subst i; rw [lash_at]
    · rename_i ne
      rw [lash_off (a.inj.ne ne)]
  · rw [thread_out _ _ h,lash_off (h j).symm]

abbrev Tape (r : Rack) (u : Job E) := Grid u.d → r.Tile → Cord r u
def reel (s : Tape r u) : Wand r u := fun z d => thread a (s z d)
lemma lash_reel (j : Fin 2) : lash (u:=u) (a.slot j) w = reel a (pinion w j) :=
  funext fun _ => funext fun _ => lash_thread ..

lemma chime_reel (j : Fin 2) :
    Chime (u:=u) (Rack.oneRow (a.slot j) w) (reel a (pinion w j)) :=
  lash_reel _ _ _ ▸ lash_chime _ _

lemma duet_chime {v v' : r.Rod u} {s t : Tape r u}
    (h : Chime v (reel a s)) (k : Chime v' (reel a t)) :
    Chime (v+v') (reel a (s+t)) := by
  convert h.add k using 1
  funext z d; exact map_add (thread a) _ _

def patch (n m : ℤ) : r.Rod u :=
  n • Rack.oneRow (a.slot 0) w + m • Rack.oneRow (a.slot 1) w

lemma patch_chime (n m : ℤ) :
    ∃ s, Chime (u:=u) (patch a w n m) (reel a s) := by
  have part (j) (n : ℤ) :
      Chime (u:=u) (n • Rack.oneRow (a.slot j) w) (reel a (fun z => pinion w j (n • z))) :=
    (chime_reel a w j).compose (n • ·) (n • ·) (by intro x y; rw [Bichar.zsmul_left,Bichar.zsmul_right])
  exact ⟨_,duet_chime a (part 0 n) (part 1 m)⟩

lemma shunt_patch {b} (h : a.Next b) (n m : ℤ) (f x y) :
    let A := Rack.play (j:=u) (Rack.pluck (patch a w n m) f)
    A x y = A (masthead (shunt b) x) (masthead (shunt b) y) := by
  obtain ⟨s,g⟩ := patch_chime (u:=u) a w n m
  exact g.pull g _ (fun z => masthead_shift _ (fun _ => shunt_flat b (block_ab h _))) ..

open Square Forecast
variable (i : Focus u.K) (A : Square (gust E i.p).Order) (j : Fin 2)

/-- Two legs with ore column coefficients. -/
def vane : r.Rod u :=
  grow u i (star (A 0 j)) ∘ Rack.oneRow (a.slot 0) w +
  grow u i (star (A 1 j)) ∘ Rack.oneRow (a.slot 1) w

lemma vane_congr {x y} (t : x.1 = y.1)
    (h : ∀ k l, x.2 (a.slot k, l) = y.2 (a.slot k, l)) :
    vane a w i A j x = vane a w i A j y := by
  simp only [vane, Pi.add_apply, Function.comp_apply,Rack.oneRow_apply,t,h]

def reedy : Tape r u := fun z d =>
  onCord (Gear.drive u i A) (pinion w j z d)

lemma reedy_at (z d l k) :
    reedy w i A j z d l k = w d l • grow u i (A k j) z := by
  fin_cases j <;> simp [reedy,onCord,Gear.drive,pinion]

lemma reedy_add : reedy w i A j =
    pinion w 0 ∘ grow u i (A 0 j) + pinion w 1 ∘ grow u i (A 1 j) := by
  funext z d l k
  rw [reedy_at]
  fin_cases k <;> simp [pinion]

lemma vane_chime [PlaceAPI] (hi : u.Test i.p) :
    Chime (vane a w i A j) (reel a (reedy w i A j)) := by
  have leg (k) : Chime (grow u i (star (A k j)) ∘ Rack.oneRow (a.slot k) w)
      (reel a (pinion w k ∘ grow u i (A k j))) :=
    (chime_reel a w k).compose _ (grow u i _) fun _ _ => by
      rw [(viable u i hi).2,star_star]
  rw [reedy_add]
  exact duet_chime a (leg _) (leg _)

variable [PlaceAPI] (hi : u.Test i.p)
include hi

lemma vane_pull {b} (h : a.Next b) (B : Square (gust E i.p).Order)
    (P : Perm (r.Cell u))
    (haul : ∀ v, P * (cellShift (thread a (onCord (Gear.drive u i A) v)) *
      hush (thread b (onCord (Gear.drive u i B) v))) =
      cellShift (thread b v) * P)
    (f x y) :
    let Q := masthead (P * (shunt b)⁻¹)
    Rack.play (Rack.pluck (vane a w i A j + vane b w i B j) f) x y =
      Rack.play (Rack.pluck (Rack.oneRow (b.slot j) w) f) (Q x) (Q y) := by
  apply ((vane_chime a w i A j hi).add (vane_chime b w i B j hi)).pull (chime_reel b w j)
  intro z
  apply masthead_shift
  intro d
  simp only [Pi.add_apply,reel,reedy]
  rw [mul_assoc,shunt_block h, ← mul_assoc,haul,mul_assoc]

lemma vane_split (X Y : Fin 2 → ℤ) (α β)
    (h : ∀ k, A k j = X k • α + Y k • β) (x) :
    vane a w i A j x =
      grow u i (star α) (patch a w (X 0) (X 1) x) +
      grow u i (star β) (patch a w (Y 0) (Y 1) x) := by
  obtain ⟨ψ,m⟩ := (viable u i hi).1
  simp only [vane,Pi.add_apply,Function.comp_apply,h,patch,Pi.smul_apply, ← m,star_add,
    star_zsmul,map_add,map_zsmul,LinearMap.add_apply, LinearMap.smul_apply]
  abel

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
