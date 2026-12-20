module

public import OAI.NumberTheory.RankCircuits.Harp.Harp
public import OAI.NumberTheory.RankCircuits.Archive.Lift
public import OAI.NumberTheory.RankCircuits.Grid.KArray
public import OAI.NumberTheory.RankCircuits.Grid.Permute

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Square EC Igneous

abbrev Line (E : Env) := ToneSpace E ⟶ᵢ (field E).K

variable {E : Env}

@[internal] def Ringing (u : Line E) := ∀ p, u p ≠ 0

theorem Ringing.mul {u v : Line E} (hu : Ringing u) (hv : Ringing v) :
    Ringing (u * v) := by
  standardize with hu hv
  exact fun p => mul_ne_zero (hu p) (hv p)

theorem Ringing.div {u v : Line E} (hu : Ringing u) (hv : Ringing v) :
    Ringing (u / v) := by
  standardize with hu hv
  exact fun p => div_ne_zero (hu p) (hv p)

theorem Ringing.inv {u : Line E} (hu : Ringing u) : Ringing u⁻¹ := by
  standardize with hu; exact fun p => inv_ne_zero (hu p)

theorem Ringing.mul_inv {u : Line E} (hu : Ringing u) : u * u⁻¹ = 1 := by
  standardize with hu; exact funext fun p => mul_inv_cancel₀ (hu p)

theorem Ringing.inv_mul {u : Line E} (hu : Ringing u) : u⁻¹ * u = 1 := by
  standardize with hu; exact funext fun p => inv_mul_cancel₀ (hu p)

theorem ringing_one : Ringing (1 : Line E) := by
  standardize; exact fun _ => one_ne_zero

@[internal] def play (u : Line E) : ActorMat E := ★(Rack.play u)

@[internal] def shade (c : Tile ⟶ᵢ (field E).K) : Line E := ★(Rack.shade c)

@[internal] def hum (x : Stroke E) : Line E := ★(Rack.hum x)

@[internal] def pluck (rod : Rod E) (f : GridM E ⟶ᵢ (field E).K) : Line E :=
  ★(Rack.pluck rod f)

theorem shade_apply (c : Tile ⟶ᵢ (field E).K) (p : ToneSpace E) :
    shade c p = c (ifst p) := by standardize; rfl

theorem pluck_apply (rod : Rod E) (f : GridM E ⟶ᵢ (field E).K) (p) :
    pluck rod f p = f (rod p) := by standardize; rfl

theorem ringing_hum (x : Stroke E) : Ringing (hum x) := by
  standardize; exact Rack.hum_ne _

theorem play_add (u v : Line E) : play (u+v) = play u + play v := by
  standardize; exact Rack.play_add ..

theorem play_mul (u v : Line E) : play (u*v) = play u * play v := by
  standardize; exact @Rack.play_mul _ _ _ (Fintype.ofFinite _) _ _

theorem play_comm (u v : Line E) : play u * play v = play v * play u := by
  rw [← play_mul, ← play_mul]
  congr 1; standardize; exact mul_comm ..

theorem play_zero : play (0 : Line E) = 0 := by standardize; exact Rack.play_zero

theorem play_one : play (1 : Line E) = 1 := by
  standardize; exact @Rack.play_one _ _ _ (Classical.typeDecidableEq _)

theorem play_hum (x : Stroke E) :
    play (hum x) = (field E).pm (actorShift x) := by
  standardize; ext; exact @Rack.play_hum _ _ _ (Classical.typeDecidableEq _) _ _ _

theorem play_const (x : (field E).K) :
    play (iconst (ToneSpace E) x) = NF.scalar (Actor E) x := by
  standardize
  exact @Rack.play_const _ _ _ (Classical.typeDecidableEq _) _

private theorem full_of_inv {k : NF} {I : Obj} [i : HFinite I] {A B : k.mat I I}
    (hab : A * B = 1) (hba : B * A = 1) : NF.Full A := by
  standardize with i hab hba
  let := Fintype.ofFinite I
  classical
  rw [Matrix.mulVec_injective_iff_isUnit,isUnit_iff_exists]
  exact ⟨_,hab,hba⟩

theorem Ringing.full {u : Line E} (hu : Ringing u) : NF.Full (play u) :=
  full_of_inv (B := play u⁻¹)
    (by rw [← play_mul,hu.mul_inv,play_one])
    (by rw [← play_mul,hu.inv_mul,play_one])

end OAI.NumberTheory.RankCircuits.Harp
