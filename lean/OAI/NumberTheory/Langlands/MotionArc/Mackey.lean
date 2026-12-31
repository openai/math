module

public import OAI.NumberTheory.Langlands.MotionMackey

/-!
# Mackey condition for presentations
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace MotionArc

open RepresentationTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}

/-- If `g` presents the local stabilizer, and our presentation maps at
places above are Cartesian for compatible transport, we get Mackey. -/
theorem mackey_of_presentations (a : MotionArc K ι ι')
    {v : Place F} (P : Prolong K ι v)
    {I : Type*} {w : I → Place E} (Q : ∀ i, Prolong K ι' (w i))
    (hi : Function.Injective w) (hs : ∀ u : Place E, u.restrict a.f.base = v → u ∈ Set.range w)
    (b : ∀ i, LocalArc P (Q i))
    (h : ∀ i, (b i).a.f.base = a.f.base)
    {B : Type*} [Group B] {A : I → Type*} [∀ i, Group (A i)]
    (g : B →* ZF K ι) (g' : ∀ i, A i →* ZF K ι') (f : ∀ i, A i →* B)
    (hg : Set.range g = P.D)
    (hc : ∀ i x, g (f i x) = (b i).a.map (g' i x))
    (hr : ∀ i x, g x ∈ Set.range (b i).a.map → x ∈ Set.range (f i)) :
    MackeyCondition a.map.toMonoidHom g g' f (fun i => (b i).rep a (h i)) := by
  have M := a.mackey P Q hi hs b h
  constructor
  · intro i x
    exact (congrArg (· * _) (hc i x)).trans ((b i).rep_mul_map ..).symm

  · intro z
    obtain ⟨i,d,y,e⟩ := M.surj z
    have : (d : ZF K ι) ∈ Set.range g := hg.symm ▸ d.2
    obtain ⟨x,hx⟩ := this
    exact ⟨i,x,y, by rw [hx]; exact e⟩
  · intro i j x y e
    have hx : g x ∈ (P.D : Set _) := hg ▸ Set.mem_range_self _
    exact M.distinct (t := ⟨_,hx⟩) e
  · intro i x y e
    have hxy : g x = (b i).a.map y := mul_right_cancel (e.trans ((b i).rep_mul_map ..))
    obtain ⟨z,rfl⟩ := hr i x ⟨y,hxy.symm⟩
    exact ⟨z,rfl,(b i).a.map_injective ((hc i z).symm.trans hxy)⟩
