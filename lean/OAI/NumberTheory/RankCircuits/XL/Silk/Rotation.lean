module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Burn
public import OAI.NumberTheory.RankCircuits.XL.Silk.Eisen
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Rotor realization from a cyclic presentation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


universe u
variable {A C₀ : Type u} [CommRing A] [CommRing C₀]
variable {ι : A →+* C₀} {y : C₀} {a ζ : A} {r : ℕ}
variable {L : Type u} [Field L]

/-- The realization needed on a special fiber. -/
def Rotates (ι : A →+* C₀) (y : C₀) (ζ : A) (r : ℕ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
    Function.Injective j ∧
    (∀ b, τ (j (ι b)) = j (ι b)) ∧ τ (j y) = j (ι ζ) * j y ∧
    Sealed (imageSpan j) ∧
    (Noeth (imageSpan j) (imageSpan j) → ∀ n : ℕ, 0 < n →
      Burns (imageSpan j) τ n (Twist.norm r))

lemma Generates.image_adj (g : Generates ι y) (j : C₀ →+* L) :
    imageSpan j = adj (imageSpan (j.comp ι)) (j y) := by
  have b := box_imageSpan (j.comp ι)
  refine le_antisymm (fun x hx => ?_) ((b.adj_le (box_imageSpan j)).mpr
    ⟨fun x hx => ?_,image_mem j y⟩)
  · obtain ⟨x,rfl⟩ := (mem_imageSpan j).mp hx
    exact g ((b.box_adj (j y)).ring.comap j)
      (fun a => le_adj _ _ (image_mem (j.comp ι) a)) (b.mem_adj _) x
  · obtain ⟨a,rfl⟩ := (mem_imageSpan _).mp hx
    exact image_mem j _

open IsFractionRing in
lemma fraction_action [IsDomain C₀] (f : C₀ ≃+* C₀) (h : f ^ r = 1) :
    ∃ (L : Type u) (_ : Field L) (j : C₀ →+* L) (τ : L ≃+* L),
      Function.Injective j ∧ (∀ b, τ (j b) = j (f b)) ∧ τ ^ r = 1 := by
  refine ⟨FractionRing C₀,inferInstance,algebraMap _ _,
    ringEquivOfRingEquivHom _ _ f,IsFractionRing.injective _ _,fun b => ?_,?_⟩
  · rw [ringEquivOfRingEquivHom_apply,ringEquivOfRingEquiv_algebraMap]
  · rw [←map_pow,h,map_one]

def RootUnits (A : Type*) [CommRing A] : Prop :=
  ∀ a : A, IsUnit a → ∀ n : ℕ, 0 < n → ∃ b, b ^ n = a

lemma RootUnits.image (u : RootUnits A)
    {φ : A →+* L} (inj : Function.Injective φ)
    {n : ℕ} (hn : 0 < n) (x : L) (hx : UnitAt (imageSpan φ) x) :
    ∃ y ∈ imageSpan φ, y ^ n = x := by
  obtain ⟨a,rfl⟩ := (mem_imageSpan φ).mp hx.mem
  obtain ⟨b,rfl⟩ := u a ((image_unit inj).mp hx) n hn
  exact ⟨_,image_mem φ b,(map_pow ..).symm⟩

theorem Generates.rotates [IsDomain A] [UniqueFactorizationMonoid A]
    (g : Generates ι y) (inj : Function.Injective ι)
    (hr : 0 < r) (tame : IsUnit (r : A)) (prim : IsPrimitiveRoot ζ r)
    (ha : Squarefree a) (nu : ¬ IsUnit a) (root : y ^ r = ι a)
    (u : RootUnits A) : Rotates ι y ζ r := by
  obtain ⟨_,f,fix,turn,order⟩ := g.rotation inj hr ha nu root prim.pow_eq_one
  obtain ⟨L,_,j,τ,hj,e,o⟩ := fraction_action f order
  have base b : τ (j (ι b)) = j (ι b) := by rw [e,fix]
  have rot : τ (j y) = j (ι ζ) * j y := by rw [e,turn,map_mul]
  let φ := j.comp ι
  have i : Function.Injective φ := hj.comp inj
  have eqn : j y ^ r = φ a := by rw [←map_pow,root]; rfl
  have c : Rotor (imageSpan φ) (imageSpan j) (j y) (φ ζ) r τ := {
    base := image_factored i
    generate := g.image_adj j
    ne := fun h => (map_ne_zero_iff φ i).mpr ha.ne_zero
      (by rw [←eqn,h,zero_pow hr.ne'])
    branch := eqn.symm ▸ image_mem φ a
    radical := by rw [eqn]; exact fun _ => image_radical i ha.isRadical
    pos := hr
    tame := map_natCast φ r ▸ (image_unit i).mpr tame
    root := image_mem φ ζ
    prim := prim.map_of_injective i
    fixes := by
      intro x hx
      obtain ⟨b,rfl⟩ := (mem_imageSpan φ).mp hx
      exact base b
    turn := rot
    order := o }
  exact ⟨L,inferInstance,j,τ,hj,base,rot,c.sealed,
    fun noeth _ hn => c.burns noeth hn (u.image i hn)⟩

end OAI.NumberTheory.RankCircuits.XL.Silk
