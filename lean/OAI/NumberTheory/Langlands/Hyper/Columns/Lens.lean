module

public import OAI.NumberTheory.Langlands.Hyper.Columns.Window
public import OAI.NumberTheory.Langlands.Hyper.Section

/-!
# Passing to a stalk diagram in hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

namespace Columns

open scoped TensorProduct

variable {B : Type 1} [SmallCategory B] (D : Columns J) (F : Frame B)

/-! Tensor comparison -/

section

variable (U V : Coeff k C)

def tensor : Cycle (D.spaces F (U.tensor V)) ((D.spaces F U).tensor (D.spaces F V)) 0 :=
  D.descendCycle F
    (fun _ i => TensorProduct.map (D.germ U.toSys _ i) (D.germ V.toSys _ i))
    (by
      intro p i j e x
      rw [← zero_add x, map_add, map_add, map_add]
      refine congrArg₂ (· + ·) (by simp) ?_
      induction x using TensorProduct.inductionOn with
      | tmul =>
        rw [Coeff.res_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
          D.germ_res _ _ e, D.germ_res _ _ e]
      | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy])
    (by
      intro p q u i x
      rw [← zero_add x, map_add, map_add, map_add]
      refine congrArg₂ (· + ·) (by simp) ?_
      induction x using TensorProduct.inductionOn with
      | tmul => rw [TensorProduct.map_tmul,Coeff.res_tmul,TensorProduct.map_tmul]; rfl
      | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy])
    (by
      intro p i
      refine Grade.degree_zero_iff.mpr fun t x => ?_
      rw [← zero_add x, map_add, map_add, map_add, map_add]
      refine congrArg₂ (· + ·) (by simp) ?_
      induction x using TensorProduct.inductionOn with
      | tmul =>
        rw [Coeff.scale_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,Coeff.scale_tmul]
        rfl
      | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy])
    (by
      intro p i x
      rw [← zero_add x, map_add, map_add, map_add, map_add]
      refine congrArg₂ (· + ·) (by simp) ?_
      induction x using TensorProduct.inductionOn with
      | tmul =>
        rw [Coeff.d_tmul,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
          TensorProduct.map_tmul,Coeff.d_tmul]
        rfl
      | add _ _ hx hy => simp only [map_add,hx,hy])

lemma tensor_tmul (p) (i : D.Near (F.w p)) (x y) :
    (D.tensor F U V).app p (D.germ _ _ i (x ⊗ₜ y)) =
      D.germ U.toSys _ i x ⊗ₜ D.germ V.toSys _ i y := TensorProduct.map_tmul ..

@[elab_as_elim]
lemma tensor_induction (w : Window) {P : D.Stalk (U.tensor V).toSys w → Prop} (x)
    (zero : P 0) (tmul : ∀ i x y, P (D.germ _ _ i (x ⊗ₜ y)))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← zero_add x]
  apply add 0 x zero
  obtain ⟨i,x,rfl⟩ := D.represented _ _ x
  induction x using TensorProduct.inductionOn with
  | tmul => exact tmul ..
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

end

def compare (R S : ScalarRes k J) :
    (D.project F (R.tensor S)).Map ((D.project F R).tensor (D.project F S)) where
  hom := D.tensor F R.toCoeff S.toCoeff
  over p x := by
    induction x using D.tensor_induction R.toCoeff S.toCoeff (F.w p) with
    | zero => simp
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul i x y =>
      rw [tensor_tmul,Res.ε_tmul]
      exact (R.ε_tmul S x y).symm

lemma compare_tmul (R S : ScalarRes k J) (p) (i : D.Near (F.w p)) (x y) :
    (D.compare F R S).hom.app p (D.germ _ _ i (x ⊗ₜ y)) =
      D.germ R.toSys _ i x ⊗ₜ D.germ S.toSys _ i y :=
  D.tensor_tmul ..

/-- Comparing coefficients on all the stalks, compatibly. -/
structure Lens (V : CDGA k C) (W : CDGA k B) where
  app (p) (i : D.Near (F.w p)) : (V.str (D.X i.i)).Hom (W.str p)
  edge (p i j) (e : i ≤ j) (x) : app p j (V.res (D.edge e) x) = app p i x
  nat {p q} (u : p ⟶ q) (i x) :
    W.res u (app q i x) = app p (D.widen (F.incl u) i) x

namespace Lens

variable {D F} {V : CDGA k C} {W : CDGA k B} (t : D.Lens F V W)
  {m n : ℤ} {R S : ScalarRes k J}

def send₀ (f : Cycle R.toCoeff V.coeff m) :
    Cycle (D.project F R).toCoeff W.coeff m :=
  D.descendCycle F (fun p i => (t.app p i).toLinearMap ∘ₗ f.app _)
    (by
      intro p i j e x
      rw [LinearMap.comp_apply, ← f.natural]
      exact t.edge ..)
    (fun _ _ _ => t.nat ..)
    (fun p i => by
      have h := ((t.app p i).degree).comp (f.degree _)
      rw [zero_add] at h; exact h)
    (by
      intro p i x
      rw [LinearMap.comp_apply,LinearMap.comp_apply, ← f.comm]
      exact (t.app p i).commute _)

def send (R : ScalarRes k J) :
    Cycle R.toCoeff V.coeff m →ₗ[k] Cycle (D.project F R).toCoeff W.coeff m where
  toFun := t.send₀
  map_add' f g := Cycle.ext fun p x => by
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    exact map_add (t.app p i) (f.app _ x) (g.app _ x)
  map_smul' r f := Cycle.ext fun p x => by
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    exact map_smul (t.app p i) r (f.app _ x)

lemma send_germ (R : ScalarRes k J) (f : Cycle R.toCoeff V.coeff m)
    (p) (i : D.Near (F.w p)) (x) :
    (t.send R f).app p (D.germ _ _ i x) = t.app p i (f.app _ x) := rfl

def onH : AbsH J V.coeff →ₗ[k] AbsH ⊥ W.coeff :=
  H.lift (fun R _ => H.roof (D.project F R) ∘ₗ t.send R) (by
    intro R S a m f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      ← H.roof_refine (D.refine F a) (t.send R f)]
    refine H.roof_congr rfl fun p x => ?_
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    rfl)

lemma onH_roof (R : ScalarRes k J) (f : Cycle R.toCoeff V.coeff m) :
    t.onH (H.roof R f) = H.roof (D.project F R) (t.send R f) := by
  rw [onH,H.lift_roof]; rfl

lemma degree : (H.gr ..).Degree (H.gr ..) 0 t.onH := by
  refine Grade.degree_zero_iff.mpr fun u x => ?_
  induction x using H.induction with
  | roof =>
    rw [onH_roof,H.homog_roof _ _ u,H.homog_roof _ _ u,map_smul,onH_roof]
  | add _ _ hx hy => simp only [map_add,hx,hy]

lemma cup (x y) : t.onH (V.cup x y) = W.cup (t.onH x) (t.onH y) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | roof R m f =>
    induction y using H.induction with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | roof S n g =>
      rw [CDGA.cup_roof,onH_roof,onH_roof,onH_roof,CDGA.cup_roof,
        ← H.roof_refine (D.compare F R S)]
      refine H.roof_congr rfl fun p z => ?_
      induction z using D.tensor_induction R.toCoeff S.toCoeff (F.w p) with
      | zero => simp
      | add _ _ hx hy => rw [map_add,map_add,hx,hy]
      | tmul i x y =>
        rw [send_germ,CDGA.pair_tmul,map_mul,Cycle.pre_app,LinearMap.comp_apply,
          compare_tmul,CDGA.pair_tmul]
        rfl

lemma cls (f : Cycle ((scalars k C).single 0) V.coeff m)
    (g : Cycle ((scalars k B).single 0) W.coeff m)
    (h : ∀ p i, t.app p i (f.app _ (.up 1)) = g.app p (.up 1)) :
    t.onH (H.cls J f) = H.cls ⊥ g := by
  rw [H.cls,onH_roof,H.cls_eq (D.project F (.trivial J _))]
  refine H.roof_congr rfl fun p x => ?_
  obtain ⟨i,x,rfl⟩ := D.represented _ _ x
  change t.app p i (f.app _ x) = g.app p x
  rw [f.app_scalars _ x,g.app_scalars _ x,map_smul,h]

lemma unit : t.onH (V.unit J) = W.unit ⊥ :=
  t.cls V.one W.one (fun _ _ => by rw [V.one_app,W.one_app,map_one])

variable [CharZero k]

def onRing : (RingH.signed J V).Hom (RingH.signed ⊥ W) where
  toAlgHom := AlgHom.ofLinearMap
    (RingH.ofH.toLinearMap ∘ₗ t.onH ∘ₗ RingH.ofH.symm.toLinearMap)
    (congrArg RingH.ofH t.unit) (fun _ _ => congrArg RingH.ofH (t.cup ..))
  degree := t.degree

lemma post (f : V.Hom V) (g : W.Hom W)
    (h : ∀ p i x, t.app p i (f.app _ x) = g.app p (t.app p i x)) (z) :
    t.onRing (RingH.post f z) = RingH.post g (t.onRing z) := by
  refine congrArg RingH.ofH
    (show t.onH (H.post f.cycle (RingH.ofH.symm z)) = H.post g.cycle (t.onH _) from ?_)
  induction RingH.ofH.symm z using H.induction with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | roof =>
    rw [H.post_roof,onH_roof,onH_roof,H.post_roof]
    refine H.roof_congr rfl fun p x => ?_
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    exact h p i _

lemma sections {A A' : Type*} [Ring A] [Ring A'] [Algebra k A] [Algebra k A']
    {a : DGA k A} {b : DGA k A'} (s : Section a V) (s' : Section b W)
    (f : a.Hom b) (h : ∀ p i x, t.app p i (s.app _ x) = s'.app p (f x)) (x) :
    t.onRing (s.onCoh J x) = s'.onCoh ⊥ (f.onCoh x) := by
  obtain ⟨x,rfl⟩ := a.surj_q x
  induction x using a.Z.induction with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | homog m x hx =>
    rw [DGA.Hom.onCoh_q]
    obtain ⟨v,ev,pv⟩ := s.rep_q J (a.homog_Z.mp hx)
    obtain ⟨w,ew,pw⟩ := s'.rep_q ⊥ (b.homog_Z.mp (f.onZ.homog hx))
    rw [← ev, ← ew]
    exact congrArg RingH.ofH (t.cls v w fun p i => by rw [pv,pw]; exact h p i x)

end Lens
end Columns
end OAI.NumberTheory.Langlands.Hyper
