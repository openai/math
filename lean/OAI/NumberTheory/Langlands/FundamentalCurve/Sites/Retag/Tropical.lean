module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic

/-!
# Transport of tropical terms by positioning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


/-- A tropical test transports without change to its valuation on the ring. -/
abbrev backward (t : Trop.Test l (e.al R)) : Trop.Test k R :=
  letI : Algebra k t.F := ((algebraMap l t.F).comp e.equiv).toAlgebra
  { t with
    algebra := inferInstance
    pt := {
      t.pt.toRingHom with
      commutes' := fun a => by rw [← e.al_scalars]; exact t.pt.commutes _ }
    trivial := by
      have := t.trivial
      exact ⟨fun a ha => Valuation.IsTrivialOn.eq_one (e.equiv a) ((map_ne_zero _).mpr ha)⟩ }

/-- The same in reverse. -/
abbrev forward (t : Trop.Test k R) : Trop.Test l (e.al R) :=
  letI : Algebra l t.F := ((algebraMap k t.F).comp e.equiv.symm).toAlgebra
  { t with
    algebra := inferInstance
    pt := {
      t.pt.toRingHom with
      commutes' := fun a => by
        obtain ⟨a,rfl⟩ := e.equiv.surjective a
        rw [e.al_scalars]
        change t.pt _ = algebraMap k t.F (e.equiv.symm (e.equiv a))
        rw [t.pt.commutes, e.equiv.symm_apply_apply] }
    trivial := by
      have := t.trivial
      exact ⟨fun a ha => Valuation.IsTrivialOn.eq_one (e.equiv.symm a) ((map_ne_zero _).mpr ha)⟩ }


open Trop

namespace Internal

def Fits (x : Trop k R) (y : Trop l (e.al R)) : Prop :=
  (∀ t, eval t y = eval (e.backward t) x) ∧
  ∀ t, eval t x = eval (e.forward t) y

theorem mx_fit (s h) : Fits e (R := R) (mx k s h) (mx l s h) :=
  ⟨fun _ => by rw [eval_mx,eval_mx]; rfl,
   fun _ => by rw [eval_mx,eval_mx]; rfl⟩

theorem zero_fit : Fits e (R := R) 0 0 := by simp [Fits]

variable {e} {x x' : Trop k R} {y y' : Trop l (e.al R)}

theorem Fits.add (h : Fits e x y) (h' : Fits e x' y') : Fits e (x+x') (y+y') :=
  ⟨fun _ => by rw [map_add,map_add,h.1,h'.1],
   fun _ => by rw [map_add,map_add,h.2,h'.2]⟩

theorem Fits.smul (h : Fits e x y) (q : ℚ) : Fits e (q • x) (q • y) :=
  ⟨fun _ => by rw [map_smul,map_smul,h.1],
   fun _ => by rw [map_smul,map_smul,h.2]⟩

theorem Fits.sup (h : Fits e x y) (h' : Fits e x' y') : Fits e (Max.max x x') (Max.max y y') :=
  ⟨fun _ => by rw [eval_sup,eval_sup,h.1,h'.1],
   fun _ => by rw [eval_sup,eval_sup,h.2,h'.2]⟩

theorem Fits.inf (h : Fits e x y) (h' : Fits e x' y') : Fits e (Min.min x x') (Min.min y y') :=
  ⟨fun _ => by rw [eval_inf,eval_inf,h.1,h'.1],
   fun _ => by rw [eval_inf,eval_inf,h.2,h'.2]⟩

theorem Fits.right (h : Fits e x y) (h' : Fits e x y') : y = y' :=
  Trop.ext fun _ => (h.1 _).trans (h'.1 _).symm

theorem Fits.left (h : Fits e x y) (h' : Fits e x' y) : x = x' :=
  Trop.ext fun _ => (h.2 _).trans (h'.2 _).symm

variable (e)

theorem right (a : Trop k R) : ∃ b, Fits e a b := by
  induction a with
  | mx => exact ⟨_, mx_fit ..⟩
  | zero => exact ⟨_, zero_fit ..⟩
  | add _ _ h g => exact ⟨_, h.choose_spec.add g.choose_spec⟩
  | smul _ _ h => exact ⟨_, h.choose_spec.smul _⟩
  | sup _ _ h g => exact ⟨_, h.choose_spec.sup g.choose_spec⟩
  | inf _ _ h g => exact ⟨_, h.choose_spec.inf g.choose_spec⟩

theorem left (a : Trop l (e.al R)) : ∃ b, Fits e b a := by
  induction a with
  | mx => exact ⟨_, mx_fit ..⟩
  | zero => exact ⟨_, zero_fit ..⟩
  | add _ _ h g => exact ⟨_, h.choose_spec.add g.choose_spec⟩
  | smul _ _ h => exact ⟨_, h.choose_spec.smul _⟩
  | sup _ _ h g => exact ⟨_, h.choose_spec.sup g.choose_spec⟩
  | inf _ _ h g => exact ⟨_, h.choose_spec.inf g.choose_spec⟩

end Internal

open Internal

@[no_expose]
def tropic (R : CommAlgCat.{0} k) : Trop k R ≃ₗ[ℚ] Trop l (e.al R) where
  toFun a := (right e a).choose
  invFun b := (left e b).choose
  left_inv _ := (left ..).choose_spec.left (right ..).choose_spec
  right_inv _ := (right ..).choose_spec.right (left ..).choose_spec
  map_add' _ _ := (right ..).choose_spec.right ((right ..).choose_spec.add (right ..).choose_spec)
  map_smul' _ _ := (right ..).choose_spec.right ((right ..).choose_spec.smul _)

private theorem fits (a) : Fits e a (e.tropic R a) := (right ..).choose_spec

theorem eval_tropic (t a) : eval t (e.tropic R a) = eval (e.backward t) a :=
  (fits e a).1 t

theorem tropic_le_iff {a b} : e.tropic R a ≤ e.tropic R b ↔ a ≤ b := by
  rw [le_iff,le_iff]
  exact ⟨fun h t => by rw [(fits e a).2 t,(fits e b).2 t]; exact h _,
    fun h t => by rw [eval_tropic,eval_tropic]; exact h _⟩

theorem tropic_map (f : R ⟶ S) (a) :
    e.tropic S (Trop.map f.hom a) = Trop.map (e.via f).hom (e.tropic R a) :=
  Trop.ext fun _ => by rw [eval_tropic,eval_map,eval_map,eval_tropic]; rfl

theorem tropic_sup (a b) : e.tropic R (a ⊔ b) = e.tropic R a ⊔ e.tropic R b :=
  (fits ..).right ((fits ..).sup (fits ..))

theorem tropic_inf (a b) : e.tropic R (a ⊓ b) = e.tropic R a ⊓ e.tropic R b :=
  (fits ..).right ((fits ..).inf (fits ..))

theorem tropic_abs (a) : e.tropic R |a| = |e.tropic R a| := by
  change e.tropic R (a ⊔ -a) = _
  rw [tropic_sup,map_neg]
  rfl

theorem tropic_mx (s h) : e.tropic R (mx k s h) = mx (R := e.al R) l s h :=
  (fits ..).right (mx_fit ..)

theorem tropic_pair (x : R) : e.tropic R (pair k x) = pair (R := e.al R) l x :=
  tropic_mx ..

theorem tropic_prin (x : Rˣ) : e.tropic R (prin k x) = prin (R := e.al R) l x :=
  tropic_mx ..

theorem tropic_of_tuple {ι : Type*} [Finite ι] (v : ι → R) (h) :
    e.tropic R (of_tuple k v h) = of_tuple (R := e.al R) l v h :=
  tropic_mx ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
