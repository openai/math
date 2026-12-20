/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec
public import OAI.NumberTheory.RankCircuits.HX.Hyper

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve

/-- Small products. -/
class HasPi {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} (W : Curve C H t) where
  pi' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i)) :
    Legal A → Legal A' → Legal α → W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p)
  legal_pi' : Legal @pi'
  arrow_eval' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (pi' α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i)
  arrow_single' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (α i).Arrow (pi' α hA hA' hα) (Hom.single A i) (fun p => Hom.single (fun j => A' j p) i)

end Curve

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable [W.HasPi] {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

variable (α)

def pi (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p) :=
  HasPi.pi' α hA hA' hα

@[legal] theorem legal_pi : Legal (@pi G _ C _ H t W _) :=
  HasPi.legal_pi'

theorem arrow_eval (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i) :=
  HasPi.arrow_eval' α hA hA' hα i

theorem arrow_single (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
      (fun p => Hom.single (fun j => A' j p) i) :=
  HasPi.arrow_single' α hA hA' hα i

variable [W.Sound]

theorem spec_eval (hp : p ∈ t.primes) (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).Spec (α i) p (Hom.eval A i) (Hom.eval _ i) := by
  exact (arrow_eval α i).spec hp

theorem spec_single (hp : p ∈ t.primes) (i : I)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (α i).Spec (pi α hA hA' hα) p (Hom.single A i)
      (Hom.single (fun j => A' j p) i) := by
  exact (arrow_single α i).spec hp

theorem red_pi (hp : p ∈ t.primes) (U : ∀ i, (A i).Sub)
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) (hU : Legal U := by legal) :
    (pi α hA hA' hα).red p (Sub.pi U) =
      Sub.pi (fun i => (α i).red p (U i)) := by
  ext x
  rw [Sub.mem_pi]
  constructor
  · intro hx i
    exact Hom.map_mem ((spec_eval α hp i).red_maps (Hom.image_eval_pi ..).le) hx
  · intro hx
    rw [← El.sum_single_eval x]
    exact Sub.sum_mem _ (fun i => Hom.map_mem ((spec_single α hp i).red_maps
      (Hom.image_le.mpr (Hom.preimage_single_pi ..).ge)) (hx i))

theorem spec_of_eval (hp : p ∈ t.primes)
    {f : X ⟶ₕ Πₕ i, A i} {f' : X' p ⟶ₕ Πₕ i, A' i p}
    (h : ∀ i, a.Spec (α i) p ((Hom.eval A i).comp f) ((Hom.eval _ i).comp f'))
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    a.Spec (pi α hA hA' hα) p f f' := by
  apply Spec.of_le hp
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_graph]
  ext i
  simpa using (h i).pull (a.arrow_fst (pi α)) ((arrow_eval α i).comp
    (a.arrow_snd (pi α))) (by simp +contextual) x hx

theorem spec_of_single (hp : p ∈ t.primes)
    {f : (Πₕ i, A i) ⟶ₕ X} {f' : (Πₕ i, A' i p) ⟶ₕ X' p}
    (h : ∀ i, (α i).Spec a p (f.comp (Hom.single A i))
      (f'.comp (Hom.single (fun j => A' j p) i)))
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal) :
    (pi α hA hA' hα).Spec a p f f' := by
  apply Spec.of_ge hp
  rw [Sub.le_iff]
  intro x hx
  rw [show x = ((Hom.id _).pair f') x.fst by simp [Hom.mem_graph.mp hx],
    ← El.sum_single_eval x.fst, Hom.apply_sum ((Hom.id _).pair f')]
  refine Sub.sum_mem _ (fun i => ?_)
  have h₁ := ((spec_single α hp i).pair (h i)).red_maps
    (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff]; simp)
  rw [(α i).red_top hp] at h₁
  simpa using Hom.map_mem h₁ (x:=x.fst.eval i) Sub.mem_top

theorem spec_pi (hp : p ∈ t.primes)
    {f : ∀ i, X ⟶ₕ A i} {f' : ∀ i, X' p ⟶ₕ A' i p}
    (h : ∀ i, a.Spec (α i) p (f i) (f' i))
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal)
    (hf : Legal f := by legal) (hf' : Legal f' := by legal) :
    a.Spec (pi α hA hA' hα) p (Hom.pi f) (Hom.pi f') := by
  refine spec_of_eval α hp (fun i => ?_)
  rw [Hom.eval_comp_pi, Hom.eval_comp_pi]
  exact h i

theorem spec_copi (hp : p ∈ t.primes)
    {f : ∀ i, A i ⟶ₕ X} {f' : ∀ i, A' i p ⟶ₕ X' p}
    (h : ∀ i, (α i).Spec a p (f i) (f' i))
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal)
    (hf : Legal f := by legal) (hf' : Legal f' := by legal) :
    (pi α hA hA' hα).Spec a p (Hom.copi f) (Hom.copi f') := by
  refine spec_of_single α hp (fun i => ?_)
  rw [Hom.copi_comp_single, Hom.copi_comp_single]
  exact h i

variable (β)

theorem spec_block (hp : p ∈ t.primes)
    {f : ∀ i, A i ⟶ₕ B i} {f' : ∀ i, A' i p ⟶ₕ B' i p}
    (h : ∀ i, (α i).Spec (β i) p (f i) (f' i))
    (hA : Legal A := by legal) (hA' : Legal A' := by legal)
    (hα : Legal α := by legal)
    (hB : Legal B := by legal) (hB' : Legal B' := by legal)
    (hβ : Legal β := by legal)
    (hf : Legal f := by legal) (hf' : Legal f' := by legal) :
    (pi α hA hA' hα).Spec (pi β hB hB' hβ) p (Hom.block f) (Hom.block f') := by
  exact spec_pi β hp (fun i => (h i).comp (spec_eval α hp i))

variable (I)

/-- Constant bundle product. -/
def copow (a : W.Bundle X X') :
    W.Bundle (Πₕ _ : I, X) (fun p => Πₕ _ : I, X' p) := by
  have : Legal X' := a.legal_hot
  exact pi (fun _ => a)

omit [W.Sound] in
@[legal] theorem legal_copow :
    Legal (fun I [G.Small I] [t.r.Small I] X X' (a : W.Bundle X X') => a.copow I) := by
  unfold copow; legal

theorem spec_diag (a : W.Bundle X X') (hp : p ∈ t.primes) :
    a.Spec (a.copow I) p (Hom.diag I X) (Hom.diag ..) := by
  have : Legal X' := a.legal_hot
  exact spec_of_eval (fun _ => a) hp (fun _ =>
    (a.spec_id hp).congr (by ext; simp) (by ext; simp))

theorem spec_codiag (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (a.copow I).Spec a p (Hom.codiag I X) (Hom.codiag ..) := by
  have : Legal X' := a.legal_hot
  exact spec_of_single (fun _ => a) hp (fun _ =>
    (a.spec_id hp).congr (by ext; simp) (by ext; simp))

variable {I}

theorem spec_sum (hp : p ∈ t.primes)
    {f : I → (X ⟶ₕ Y)} {f' : I → (X' p ⟶ₕ Y' p)}
    (h : ∀ i, a.Spec b p (f i) (f' i))
    (hf : Legal f := by legal) (hf' : Legal f' := by legal) :
    a.Spec b p (∑ₕ i, f i) (∑ₕ i, f' i) := by
  have : Legal Y' := b.legal_hot
  exact (b.spec_codiag I hp).comp (spec_pi (fun _ => b) hp h)
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
