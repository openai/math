module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.TateSplit
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Cancellation

/-!
# Cancellation for affine sources

Using the Laurent extension theorem on K to suspend raw classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory Stable Raw Plus DAgm

namespace System

variable {k : Type} [Field k] (S : System k) (M : RingKModel)
variable {A B : Cell (SmFT k)}
local notation "q" => Functor.obj (Q k)

def liftRaw (A) : Raw A (Theory k M) →+ Raw (T k ⊗ A) (Theory k M) :=
  (pre (σ k ▷ A)).comp (suspend M)

lemma liftRaw_pre (f : A ⟶ B) (x) :
    liftRaw M A (pre f x) = pre (T k ◁ f) (liftRaw M B x) := by
  simp only [liftRaw, AddMonoidHom.comp_apply,suspend_pre, ← pre_comp,whisker_exchange]

lemma liftRaw_seed (n) :
    liftRaw M _ (seed k M n) = seed k M (n+1) := by
  rw [seed,seed,liftRaw, AddMonoidHom.comp_apply,suspend_pre,
    ← Trace.succ, ← pre_comp, ← pre_comp, Box.back,
    tensorHom_def]
  rfl

lemma affineU (h : A.AllAffine) : (U k ⊗ A).AllAffine :=
  ((Cell.allAffine_single (Plus.G k)).shift 1).tensor h

def hemi (A) : Raw A (Theory k M) →+ S.Group M (T k ⊗ A) :=
  (S.pass M _).comp (liftRaw M _)

lemma act_comp {C} (f : q A ⟶ q B) (g : q B ⟶ q C) (x) :
    S.act M (f ≫ g) x = S.act M f (S.act M g x) := S.pull_comp_apply ..

lemma π_hemi (x) :
    S.act M ((Q k).map (π k ▷ A)) (S.hemi M A x) = S.pass M _ (suspend M x) := by
  rw [hemi,liftRaw,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply, ← act_pass, ← act_comp,
    ← Functor.map_comp, ← comp_whiskerRight, π_σ, whiskerRight_diff,
    Functor.map_sub,(Q k).map_id,act,pull_sub,pull_id]
  rw [AddMonoidHom.sub_apply, ← act,act_pass,minus_suspend,map_zero,sub_zero]
  rfl

lemma π_split (x) :
    S.act M ((Q k).map (σ k ▷ A)) (S.act M ((Q k).map (π k ▷ A)) x) = x := by
  have e : (Q k).map (σ k ▷ A) ≫ (Q k).map (π k ▷ A) = 𝟙 _ := by
    simpa only [comp_whiskerRight, whiskerRight_Q_map,id_whiskerRight] using!
      congrArg (· ▷ q A) (σ_π k)
  rw [← act_comp,e,act,pull_id]; rfl

lemma hemi_bij (h : A.AllAffine) : Function.Bijective (S.hemi M A) := by
  have b := S.k_iso M (affineU h) 0
  constructor
  · intro x y hxy
    exact suspend_inj M h (b.1 (show S.pass M _ _ = S.pass M _ _ by
      rw [← π_hemi, ← π_hemi,hxy]))
  · intro x
    obtain ⟨y,hy⟩ := b.2 (S.act M ((Q k).map (π k ▷ A)) x)
    have m : (Q k).map (minus k ▷ A) ≫ (Q k).map (π k ▷ A) = 0 := by
      simpa only [comp_whiskerRight, whiskerRight_Q_map] using!
        ((congrArg (· ▷ q A) (minus_π k)).trans (by simp))
    have z : S.pass M _ (pre (minus k ▷ A) y) = S.pass M _ 0 := by
      change S.pass M _ y = _ at hy
      rw [← act_pass,hy, ← act_comp,m,map_zero,act,pull_zero]
      rfl
    obtain ⟨r,rfl⟩ := suspend_range M h _ (b.1 z)
    exact ⟨r,(Function.LeftInverse.injective (S.π_split M)) ((S.π_hemi M _).trans hy)⟩

def twist (h : A.AllAffine) : S.Group M A ≃+ S.Group M (T k ⊗ A) :=
  (S.read M h).trans (AddEquiv.ofBijective _ (S.hemi_bij M h))

lemma hemi_nat (f : A ⟶ B) (x) :
    S.act M (q (T k) ◁ (Q k).map f) (S.hemi M B x) = S.hemi M A (pre f x) := by
  simp only [hemi,AddMonoidHom.comp_apply,liftRaw_pre, ← act_pass,whiskerLeft_Q_map]
  rfl

lemma twist_inc (h : A.AllAffine) (n) (f) :
    S.twist M h (S.inc M A n f) = S.inc M (T k ⊗ A) (n+1) (q (T k) ◁ f) := by
  refine (S.transform M S (tensorLeft (q (T k))) (fun C => S.hemi M C)
    (fun f => S.hemi_nat M f) f (S.read M h (S.inc M A n f)) (seed k M n)
    (S.pass_read M h _)).trans ?_
  rw [hemi,AddMonoidHom.comp_apply,liftRaw_seed]
  rfl

end System

theorem assemblyStepCancellation : HasSystems → HasRingKModel → UnitsQiso → TwistCancel := by
  rintro _ ⟨M⟩ u
  constructor
  · intro k _ _ A h n
    obtain ⟨S⟩ := HasSystems.ne k
    have a := S.splitting M u A
    have b := S.splitting M u (T k ⊗ A)
    constructor
    · intro f g e
      exact a.injective n ((S.twist M h).injective
        (((S.twist_inc M h n f).trans (congrArg _ e)).trans (S.twist_inc M h n g).symm))
    · intro f
      obtain ⟨x,hx⟩ := (S.twist M h).surjective (S.inc M _ (n+1) f)
      exact ⟨a.proj n x,(a.proj_map b Nat.succ_injective
        (fun _ => (tensorLeft ((Q k).obj (T k))).mapAddHom)
        (S.twist M h).toAddMonoidHom (S.twist_inc M h) n x).symm.trans
          ((congrArg (b.proj _) hx).trans (b.proj_self ..))⟩
  · intro k _ _ A h
    obtain ⟨S⟩ := HasSystems.ne k
    have a := S.splitting M u A
    have b := S.splitting M u (T k ⊗ A)
    have z (x) : b.proj 0 (S.twist M h x) = 0 := by
      induction x using a.induction with
      | zero => simp
      | add _ _ ih jh => rw [map_add,map_add,ih,jh,add_zero]
      | single _ => rw [S.twist_inc,b.proj_ne (by omega)]
    refine subsingleton_of_forall_eq 0 fun f => ?_
    obtain ⟨x,hx⟩ := (S.twist M h).surjective (S.inc M _ 0 f)
    exact (b.proj_self 0 f).symm.trans ((congrArg _ hx.symm).trans (z x))

end OAI.NumberTheory.Transcendence.MixedTate.DAK
