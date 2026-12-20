module
public import OAI.NumberTheory.RankCircuits.Crystal.Wave
public import OAI.NumberTheory.RankCircuits.Crystal.Breeze

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Igneous Square

variable {E : EC.Env}

@[internal] def steer (σ : HPerm (Cell E)) : HPerm (Actor E) :=
  pprod 1 σ

lemma steer_one : steer (E:=E) 1 = 1 := by standardize; ext <;> rfl

lemma steer_mul (σ τ : HPerm (Cell E)) :
    steer (σ*τ) = steer σ * steer τ := by standardize; rfl

lemma steer_move (σ : HPerm (Cell E)) (m : Move) (h : ∀ b, Commute σ (moveCell E m b)) :
    Commute (steer σ) (moveActor E m) := by
  change _ * _ = _ * _
  change ∀ _, _ * _ = _ * _ at h
  standardize with h
  apply Equiv.ext; rintro ⟨b,x⟩
  exact Prod.ext rfl (DFunLike.congr_fun (h b) x)

@[internal] def spiral (a : Duet) (f : CoupleAut E) := steer (spin a f)

lemma spiral_add (a : Duet) (f g : CoupleAut E) :
    spiral a (f+g) = spiral a f * spiral a g := by
  rw [spiral, spin_add, steer_mul]; rfl

lemma spiral_move (a : Duet) (f : CoupleAut E) (m : Move) :
    Commute (spiral a f) (moveActor E m) :=
  steer_move _ m (spin_move _ _ m)

@[internal] def ice (i : Iris E) : Tone E := ★[u := job E](Forecast.strain u i)
lemma ice_apply (i : Iris E) (x) : ice i x = frob i x := by standardize; rfl

@[internal] def rivet (E : EC.Env) (a : Duet) (k : ℤˢ) : HPerm (Actor E) :=
  spiral a (inclineBy (EC.zscale k))

@[internal] def latch (a : Duet) (k : ℤˢ) (i : Iris E) : HPerm (Actor E) :=
  spiral a (inclineBy (EC.gridComp (EC.zscale k) (EC.gridEnd (ice i))))

@[internal] def chase (a : Duet) (i : Iris E) : HPerm (Actor E) :=
  spiral a (plain (-ice i))

lemma chase_slot {a b} (h : duetRow a 0 = duetRow b 0) (i : Iris E) :
    chase a i = chase b i := by
  unfold chase spiral
  rw [spin_plain_eq _ _ _ h]

lemma latch_chase (a k) (i : Iris E) :
    latch a k i * chase a i = chase a i * rivet E a k := by
  have e : EC.gridComp (EC.gridComp (EC.zscale k) (EC.gridEnd (ice i)))
      (EC.gridEnd (-ice i)) = EC.zscale k := by
    generalize ice i = f
    standardize
    apply AddMonoidHom.ext; intro x
    exact congrArg (fun y => k • y) (f.apply_symm_apply x)
  unfold latch chase rivet
  rw [← spiral_add, inclineBy_plain,e,spiral_add]

lemma rivet_add (E a k j) : rivet E a (k+j) = rivet E a k * rivet E a j := by
  rw [rivet,EC.zscale_add,inclineBy_add,spiral_add]; rfl

lemma rivet_zero (E a) : rivet E a 0 = 1 := by
  rw [rivet,EC.zscale_zero,inclineBy_zero,spiral,spin_zero,steer_one]

end OAI.NumberTheory.RankCircuits.Crystal.Deck
