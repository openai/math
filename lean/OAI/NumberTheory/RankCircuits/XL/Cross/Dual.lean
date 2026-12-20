module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Mirror
public import OAI.NumberTheory.RankCircuits.XL.Auto.Injective

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}

private theorem onto {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    (D : (H →ₗ[ℤ_[p]] Divs p) →ₗ[ℤ_[p]] H)
    {S : Set H} (fin : S.Finite) (mem : ∀ f, D f ∈ S)
    (inj : ∀ f g, D f = D g → ∀ x ∈ S, f x = g x)
    {x} (hx : x ∈ S) : ∃ f, D f = x := by
  /- D injective on restrictions. Each evaluation on S therefore splits
  across D via a functional G. Applying D to G gives an injection on S. -/
  choose G e using fun y : S => Divs.extend p D (LinearMap.applyₗ y.val)
    (fun f hf => inj f 0 (by rw [map_zero, hf]) _ y.property)
  change ∀ y f, G y (D f) = f y at e
  have h : Function.Injective (fun y => (⟨D (G y), mem _⟩ : S)) := by
    intro y z r
    refine Subtype.ext (sub_eq_zero.mp (Divs.cogenerates p _ ?_))
    intro f
    rw [map_sub, sub_eq_zero, ← e, ← e]
    exact inj _ _ (congrArg Subtype.val r) _ (mem f)
  have := fin.fintype
  obtain ⟨y,r⟩ := Finite.surjective_of_injective h ⟨x,hx⟩
  exact ⟨_, congrArg Subtype.val r⟩

namespace Columns

variable [Width] (C : Columns p t) {U V : Level} (hu : TameLevel p U) (m : ℕ)

def dual : Functional p t →ₗ[ℤ_[p]] SymH p t where
  toFun f := SymH.of _ (C.mirror_centered hu m f) (C.mirror_localized hu m f)
  map_add' _ _ := SymH.ext (by simp)
  map_smul' _ _ := SymH.ext (by simp)

theorem val_dual (f) : SymH.val (C.dual hu m f) = C.mirror hu m f :=
  SymH.val_of _ (C.mirror_centered hu m f) (C.mirror_localized hu m f)

theorem dual_eq (f k) :
    C.dual hu m f = C.dual hu m k ↔ ∀ x ∈ layer U m, f x = k x := by
  rw [← SymH.val_injective.eq_iff, val_dual, val_dual, mirror_eq]

theorem dual_zero (f) :
    C.dual hu m f = 0 ↔ ∀ x ∈ layer U m, f x = 0 := by
  simpa only [map_zero, LinearMap.zero_apply] using C.dual_eq hu m f 0

theorem fixed_dual (f) : Fixed U (C.dual hu m f) := by
  rw [← SymH.fixed_val, val_dual]
  exact C.mirror_fixed hu m f

theorem torsion_dual (f) : (p.val ^ m : ℕ) • C.dual hu m f = 0 := by
  apply SymH.ext
  rw [map_nsmul, val_dual, map_zero, mirror_torsion]

theorem dual_onto {x : SymH p t} (hx : x ∈ layer U m) :
    ∃ f, C.dual hu m f = x :=
  onto (C.dual hu m) (SymH.finite p t hu.good m)
    (fun f => ⟨C.fixed_dual hu m f, C.torsion_dual hu m f⟩)
    (fun _ _ => (C.dual_eq ..).mp) hx

theorem dual_trSum (hv : TameLevel p V) (le : V ≤ U)
    {ι : Type} [Fintype ι] {g : ι → GA} (r : Reps U.ga V.ga g)
    (f) :
    C.dual hv m (f.comp (trSum g)) = C.dual hu m f :=
  SymH.ext (by rw [val_dual, val_dual, C.mirror_trSum hu m hv le r])

variable {q : Primes}

theorem dual_equation (r : Fork p q U V) (f g h) :
    C.dual r.hv m f = C.dual r.hu m g + Wq q 1 • C.dual r.hu m h ↔
    ∀ z ∈ layer V m, f z = g (trL q z) + h (trR q z) := by
  rw [← SymH.val_injective.eq_iff, val_dual, map_add, val_dual, SymH.val_shift, val_dual,
    ← C.mirror_trR m r, ← C.mirror_trL m r, ← map_add, mirror_eq]
  rfl

omit [Width] in
theorem split_test (w : SymH p t × SymH p t →ₗ[ℤ_[p]] Divs p) :
    ∃ g h : Functional p t, ∀ x y, w (x,y) = g x + h y := by
  refine ⟨w.comp (LinearMap.inl ..), w.comp (LinearMap.inr ..), fun x y => ?_⟩
  change _ = w (x,0) + w (0,y)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

include C

/-- Dualizing oldform injectivity. -/
theorem pair_onto [Ihara] (d : Diagnostic p t) (r : Fork p q U V)
    {x y : SymH p t} (hx : x ∈ layer U m) (hy : y ∈ layer U m) :
    ∃ z ∈ layer V m, both q z = (x,y) := by
  change (x,y) ∈ (layer V m).map (both q)
  apply Divs.mem p
  intro w hw
  obtain ⟨g,h,e⟩ := split_test w
  have eqn := (C.dual_equation m r 0 g h).mpr (by
    intro z hz
    rw [← e]
    exact (hw _ ⟨z,hz,rfl⟩).symm)
  rw [map_zero] at eqn
  obtain ⟨hg,hh⟩ := SymH.ihara d q
    ((C.fixed_dual r.hu m g).sph r.top)
    ((C.fixed_dual r.hu m h).sph r.top)
    eqn.symm
  rw [e, (C.dual_zero ..).mp hg _ hx, (C.dual_zero ..).mp hh _ hy, zero_add]

end Columns

end OAI.NumberTheory.RankCircuits.XL.Cross
