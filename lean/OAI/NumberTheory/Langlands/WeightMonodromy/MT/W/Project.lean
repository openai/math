module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Shell
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureTensor
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample.Slot

/-!
# Tracing query ceilings to pictures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

def Hub.baseOptic {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] (H : Hub B p) :
    Optic B p .base where
  plain := H.w
  stack A := H.display ⟨1,A⟩

open Thread Analysis.Langlands.Square

variable {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
    {G : Geo finiteKit} {C : Input T G} (A : Sample p 1)

def slots (l : ℕ) : T.Tag → Fin l → Stack p l A → Cp p :=
  fun _ i x => A.lift (x.coeff i)

variable [Bose.FreshAPI] (r : T.Rated)
include r

lemma slots_fresh (l : ℕ) : T.Fresh (Nat.card A.residue) (slots A l) :=
  A.fresh r ((Stack.equiv p l).trans ((Equiv.prodUnique _ Unit).symm.trans (Equiv.prodComm ..)))
    _ (fun i x => by
      change ‖(A.lift (x.coeff i) : Cp p) - A.lift (x.coeff i)‖ < 1
      simp)

variable [Basis (makeBank C)] [PictureAPI] [SensorAPI]
    {H : Hub (makeBank C) p} (law : RayLaw C H.baseOptic)

omit r [Bose.FreshAPI] [PictureAPI] [SensorAPI] in
private lemma mask_narrow {f} (hf : OFit .base A f) :
    ∃ I, Narrow A.width I ∧ Mask f I :=
  let ⟨_,i,j⟩ := hf.narrow
  ⟨_,i,hf.toFrame,j⟩

def stitch (l) : Fin l ⊕ Unit ≃ Fin (l+1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last _)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := by rintro (_|⟨⟩) <;> simp
  right_inv := by intro i; induction i using Fin.lastCases <;> simp

include law in
lemma plait_project {l} (f : Fin l → Image) (hf : ∀ i, OFit .base A (f i)) :
    plait p (fun i => H.w A (f i)) = C.picture (pile p l A).lab 0 f (slots A l) := by
  induction l with
  | zero =>
    have : f = 0 := funext fun i => Fin.elim0 i
    rw [this,C.pictureLaw.zero (pile p 0 A).lab (p := 0) (.const 0) (slots_fresh A r _),C.pictureLaw.lens_zero,plait]
    rfl
  | succ l ih =>
    rw [plait,ih _ (fun _ => hf _)]
    have e : (H.w A (f (Fin.last _))).state =
        C.ray (labOf A).lab 0 (f (Fin.last _)) (fun _ x => A.lift x) :=
      law.plain_ray _ (hf _)
    rw [e,Input.ray]
    have z := C.tensor_picture (gate p l A).symm (stitch l)
      (w := f) (z := slots A (l+1)) (slots_fresh A r _) (A.slot r) (.const 0)
      (fun _ => mask_narrow A (hf _)) (fun _ => mask_narrow A (hf _)) ?_ ?_
    · exact (congrArg (push (gate p l A)) z.symm).trans (push_push_symm _ _)
    · intro _ i x
      change ↑(A.lift _) = (A.lift ((Stack.init x).coeff i) : Cp p)
      rw [Stack.coeff_trunc]
      rfl
    · intros; rfl

lemma tensor_project (C : Input T G) {l} (f : Fin l → Image)
    (hf : ∀ i, OFit .base A (f i)) (X : L) :
    C.picture (pile p l A).lab 0 f (slots A l) ⊗ₑ (0 : State G X) =
    C.picture ((pile p l A).lab.prod X) 0 f (fun t i x => slots A l t i x.1) := by
  have y : T.Fresh 2 (fun _ (_ : Empty) (_ : X) => 0) := fun _ _ => .empty
  let e := Equiv.sumEmpty (Fin l) Empty
  have k := C.tensor_picture (.refl ((pile p l A).lab.prod X)) e
    (w := f) (p := 0) (z := fun t i x => slots A l t i x.1)
    (slots_fresh A r l) y (.const 0) (fun _ => mask_narrow A (hf _))
    (fun x => x.elim) (fun _ _ _ => rfl) (fun _ => (fun x => x.elim))
  rw [push_refl,show (fun j : Empty => f (e (.inr j))) = 0 from funext (fun x => x.elim),
    C.pictureLaw.zero X (p := 0) (.const 0) y,C.pictureLaw.lens_zero] at k
  exact k.symm

include law in
lemma shell_law [EmMetricTheorem] : QueryLaw C H.baseOptic where
  shell A l hw s h nn he := by
    refine ⟨_,(Shell.bound (A := ⟨1,A⟩) H rfl hw nn he).1,?_⟩
    rintro t ⟨a,b⟩
    change ∃ z, H.display ⟨1,A⟩ l (t • Shell.cell p s h) ≤ z ∧ _
    have bnd := Shell.bound (A := ⟨1,A⟩) H rfl hw (mul_nonneg a nn)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left nn b) (Real.exp_pos _).le) (by positivity)).trans he)
    rw [Shell.cell_scale,Shell.q_scale _ _ _ _ a,mul_left_comm t]
    obtain ⟨z,d,u,k⟩ := bnd.2
    have fit i := (bnd.1 i).1
    refine ⟨z,d,u,fun X => Eq.trans (congrArg (· ⊗ₑ _) ?_) (tensor_project A r C _ fit X)⟩
    rcases k with e|⟨rfl,e⟩
    · exact e.trans (plait_project A r law _ fit)
    · rw [e,C.pictureLaw.zero (pile p l A).lab (p := 0) (.const 0) (slots_fresh A r l),
        C.pictureLaw.lens_zero, floorQ,Em.c_zero]
      rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
