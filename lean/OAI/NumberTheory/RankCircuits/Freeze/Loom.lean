module

public import OAI.NumberTheory.RankCircuits.Freeze.Reel
public import OAI.NumberTheory.RankCircuits.Crystal.Spin
public import OAI.NumberTheory.RankCircuits.Harp.Rod
public import OAI.NumberTheory.RankCircuits.Archive.Actor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Keys


namespace Loom

variable {E : Env} {r : Rack} {u : Job E}

open Equiv (Perm)

section
variable {I : Type} [Fintype I]

/-- Horizontal or vertical shifts in a frame. -/
def castShuttle (ρ : r.Row) (Γ : I → r.Cols) (x : I → Grid u.d) : r.Stroke u :=
  ∑ i, Rack.strikeCord (Rack.insertCord ρ (Γ i)) (x i)

def roll (ρ : r.Row) (Γ : I → r.Cols) (x : I → Grid u.d) : Perm (r.Actor u) :=
  Rack.actorShift (castShuttle ρ Γ x)

theorem castShuttle_add (ρ : r.Row) (Γ : I → r.Cols) (x y : I → Grid u.d) :
    castShuttle ρ Γ (x+y) = castShuttle ρ Γ x + castShuttle ρ Γ y := by
  unfold castShuttle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  funext _ _
  exact smul_add ..

theorem roll_add (ρ : r.Row) (Γ : I → r.Cols) (x y : I → Grid u.d) :
    roll ρ Γ (x+y) = roll ρ Γ x * roll ρ Γ y := by
  rw [roll,castShuttle_add,Rack.actorShift_add]; rfl

theorem roll_zero (ρ : r.Row) (Γ : I → r.Cols) :
    roll ρ Γ (0 : I → Grid u.d) = 1 := by simpa using roll_add ρ Γ (0 : I → Grid u.d) 0

end

variable (a : StdDuet r) (Γ : Fin E.r → r.Cols)

def wheel (f : AddAut (Wire.Duo u)) : Perm (r.Actor u) :=
  Equiv.prodCongr (Equiv.refl _) (Wire.spin a f)

theorem wheel_add (f g : AddAut (Wire.Duo u)) :
    wheel a (f+g) = wheel a f * wheel a g := by
  rw [wheel,Wire.spin_add]; rfl

def doubles (x y : Pad u) (b : r.Tile) : Wire.Cord r u :=
  fun j => ∑ i, Γ i b j • (![x i,y i] : Wire.Duo u)

theorem thread_doubles (x y : Pad u) (b : r.Tile) :
    Wire.thread a (doubles Γ x y b) =
    castShuttle (a.slot 0) Γ x b + castShuttle (a.slot 1) Γ y b := by
  classical
  funext ⟨ρ,j⟩
  simp only [Pi.add_apply,castShuttle,Finset.sum_apply,Rack.strikeCord,Rack.insertCord]
  rcases Wire.in_or_out a ρ with ⟨i,rfl⟩ | h
  · rw [Wire.thread_at]
    fin_cases i <;> simp [doubles,Finset.sum_apply,a.inj.eq_iff]
  · rw [Wire.thread_out _ _ h]
    simp [(h 0).symm,(h 1).symm]

abbrev horizontal (x : Pad u) := roll (a.slot 0) Γ x
abbrev vertical (x : Pad u) := roll (a.slot 1) Γ x

theorem commute (x y : Pad u) : Commute (vertical a Γ x) (horizontal a Γ y) := by
  unfold Commute SemiconjBy vertical horizontal roll
  rw [← Rack.actorShift_add,← Rack.actorShift_add,add_comm]

theorem wheel_both (f : AddAut (Wire.Duo u)) (x y v w : Pad u)
    (e : ∀ i, f ![x i,y i] = ![v i,w i]) :
    wheel a f * (horizontal a Γ x * vertical a Γ y) =
    horizontal a Γ v * vertical a Γ w * wheel a f := by
  have c (b) : Wire.castCord f (doubles Γ x y b) = doubles Γ v w b := by
    funext j
    change f (∑ i, _) = _
    rw [map_sum,doubles]
    simp only [map_zsmul,e]
  unfold horizontal vertical roll
  rw [← Rack.actorShift_add,← Rack.actorShift_add]
  apply Equiv.ext
  rintro ⟨b,z⟩
  refine Prod.ext rfl ?_
  have h := Wire.spin_thread a f (doubles Γ x y b)
  rw [c,thread_doubles,thread_doubles] at h
  exact DFunLike.congr_fun h z

theorem wheel_ver (f : AddAut (Wire.Duo u)) (y : Pad u)
    (e : ∀ z, f ![0,z] = ![0,z]) :
    Commute (vertical a Γ y) (wheel a f) := by
  have h := wheel_both a Γ f 0 y 0 y (fun _ => e _)
  rw [horizontal,roll_zero,one_mul] at h
  exact h.symm

def reel : Reel u (r.Actor u) where
  hor := horizontal a Γ
  ver := vertical a Γ
  pitch f := wheel a (Wire.inclineBy f)
  spin g := wheel a (Wire.plain g)
  hor_add := roll_add _ _
  ver_add := roll_add _ _
  pitch_add f g := by rw [Wire.inclineBy_add,wheel_add]
  spin_add f g := by rw [Wire.plain_add,wheel_add]
  ver_hor := commute a Γ
  ver_pitch y f := wheel_ver _ _ _ _ (by intro z; funext i; fin_cases i <;> simp)
  ver_spin y g := wheel_ver _ _ _ _ (by intro z; funext i; fin_cases i <;> simp)
  hor_pitch x f := by
    rw [mul_assoc,(commute ..).eq,
      wheel_both _ _ _ _ (braid u f x) x 0 ?_,vertical,roll_zero,mul_one]
    intro i; funext j; fin_cases j <;> simp [braid]
  spin_hor g x := by
    have k := wheel_both a Γ (Wire.plain g) x 0
      (braid u g.toAddMonoidHom x) 0 (by intro i; funext j; fin_cases j <;> rfl)
    rwa [vertical,roll_zero,mul_one,mul_one] at k
  pitch_spin f g := by rw [← wheel_add,← wheel_add,Wire.inclineBy_plain]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Loom
