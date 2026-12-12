module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum

/-!
# Products and sums of homotopy Cartesian squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {I : Type*} {A : I → Cx} {B : I → Cx} {C : I → Cx} {D : I → Cx}
  {t : ∀ i, A i ⟶ₖ B i} {l : ∀ i, A i ⟶ₖ C i}
  {r : ∀ i, B i ⟶ₖ D i} {b : ∀ i, C i ⟶ₖ D i}

namespace pi

variable (t)

def fiberCmp : fiber (map t) ⟶ₖ pi (fun i => fiber (t i)) :=
  lift fun i => fiber.map (π A i) (π B i) rfl

lemma fiberCmp_bijective (n) : Function.Bijective ((fiberCmp t).f n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => fiber.mk
    (mk fun i => fiber.fst (eval i y)) (mk fun i => fiber.snd (eval i y)),
      fun _ => ?_, fun _ => ?_⟩ <;> rfl

lemma fiberCmp_qiso : (fiberCmp t).Qiso :=
  Hom.qiso_of_bijective _ (fiberCmp_bijective t)

end pi

lemma IsCart.pi (h : ∀ i, IsCart (t i) (l i) (r i) (b i)) :
    IsCart (pi.map t) (pi.map l) (pi.map r) (pi.map b) where
  comm := Hom.ext fun n x => pi.ext fun i =>
    congrArg (fun u => Hom.f u n (pi.eval i x)) (h i).comm
  qiso := by
    refine (qiso_iff_square ?_ (pi.fiberCmp_qiso t) (pi.fiberCmp_qiso b)).mpr
      (pi.qiso_map (fun i => (h i).qiso))
    rfl

namespace sum

variable (t)

def fiberCmp : (sum fun i => fiber (t i)) ⟶ₖ fiber (map t) :=
  desc fun i => fiber.map (ι A i) (ι B i) (map_ι t)

lemma fiberCmp_ι (i) :
    (fiberCmp t).comp (ι _ i) = fiber.map (ι A i) (ι B i) (map_ι t) :=
  desc_ι _ _

lemma π_fiberCmp (i) :
    (fiber.map (π A i) (π B i) (π_map t).symm).comp (fiberCmp t) =
      π (fun i => fiber (t i)) i := by
  apply hom_ext
  intro j
  rw [Hom.comp_assoc,fiberCmp_ι]
  obtain rfl|h := eq_or_ne i j
  · rw [π_ι]
    ext <;> simp
  · rw [π_ι_ne h]
    ext <;> simp [h]

lemma fiberCmp_bijective (n) : Function.Bijective ((fiberCmp t).f n) := by
  constructor
  · intro x y h
    apply ext; intro i
    rw [← π_fiberCmp, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h]
  · intro y
    let x : (sum fun i => fiber (t i)).E n :=
      DFinsupp.zipWith (fun i => fiber.mk (f := t i) (i := n)) (fun _ => rfl)
        (fiber.fst y) (fiber.snd y)
    have e (i) := congrArg (fun u => Hom.f u n x) (π_fiberCmp t i)
    exact ⟨x,fiber.ext (ext fun i => congrArg fiber.fst (e i))
      (ext fun i => congrArg fiber.snd (e i))⟩

lemma fiberCmp_qiso : (fiberCmp t).Qiso :=
  Hom.qiso_of_bijective _ (fiberCmp_bijective t)

end sum

lemma IsCart.sum (h : ∀ i, IsCart (t i) (l i) (r i) (b i)) :
    IsCart (sum.map t) (sum.map l) (sum.map r) (sum.map b) where
  comm := by
    rw [← sum.map_comp, ← sum.map_comp]
    exact congrArg _ (funext fun i => (h i).comm)
  qiso := by
    refine (qiso_iff_square ?_ (sum.fiberCmp_qiso t) (sum.fiberCmp_qiso b)).mp
      (sum.qiso_map _ (fun i => (h i).qiso))
    apply sum.hom_ext; intro i
    rw [Hom.comp_assoc, sum.fiberCmp_ι]
    conv_rhs => rw [Hom.comp_assoc,sum.map_ι, ← Hom.comp_assoc,sum.fiberCmp_ι]
    ext <;> simp

end OAI.NumberTheory.Transcendence.Cx
