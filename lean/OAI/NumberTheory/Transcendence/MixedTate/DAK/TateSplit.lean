module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Trace
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Realization

/-!
# K theory is a sum of Tate motives

Namely on probe groups. The inclusions are given by explicit raw
classes on the Tate powers (`seed`).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Box DAgm Raw Trace KTheory Stable

namespace System

variable {k : Type} [Field k] (S : System k) (M : RingKModel)
variable {A B : Cell (SmFT k)}

local notation "q" => Functor.obj (Q k)

abbrev Group (A) := (S.probe A).H (Theory k M) 0

abbrev act (f : q A ⟶ q B) : S.Group M B →+ S.Group M A := S.pull f _ _

abbrev pass (A) : Raw A (Theory k M) →+ S.Group M A := S.cl _ _ _

lemma act_pass (f : A ⟶ B) (x) :
    S.act M ((Q k).map f) (S.pass M _ x) = S.pass M _ (pre f x) :=
  S.pull_cl ..

def read {A : Cell (SmFT k)} (h : A.AllAffine) :
    S.Group M A ≃+ Raw A (Theory k M) :=
  (AddEquiv.ofBijective _ (S.k_iso M h 0)).symm

lemma pass_read (h : A.AllAffine) (x) : S.pass M A (S.read M h x) = x :=
  (S.read M h).symm_apply_apply _

lemma read_pass (h : A.AllAffine) (x) : S.read M h (S.pass M A x) = x :=
  (S.read M h).apply_symm_apply _

variable (k) in
def seed (n) : Raw (Tpow k n) (Theory k M) := pre (back k n) (θ M k n)

def inc (A n) : (q A ⟶ q (Tpow k n)) →+ S.Group M A :=
  AddMonoidHom.mk' (fun x => S.pull x _ _ (S.pass M _ (seed k M n))) (by simp)

lemma inc_comp (f : q A ⟶ q B) (n) (x : q B ⟶ q (Tpow k n)) :
    S.inc M A n (f ≫ x) = S.act M f (S.inc M B n x) :=
  S.pull_comp_apply ..

lemma inc_cube (n) (x : q A ⟶ q (Tpow k n)) :
    S.inc M A n x = Cube.enter M (S.probe A).rings 0 n (S.cross A n x) := by
  change S.act M x (S.pass M _ (pre (back k n) (θ M k n))) =
    (S.probe A).map (globalizeMap k (Cube.ch M n)) 0
      ((S.probe A).map (Global.send (Box.rep k n) n) 0
        (S.rep _ _ (x ≫ (Q k).map (back k n))))
  rw [← Probe.map_comp_apply,map_rep,pull_comp_apply, ← act_pass]; rfl

theorem splitting [CharZero k] (u : UnitsQiso) (A) : Splitting (S.inc M A) :=
  (Splitting.congr (S.cross A) (.id _) (S.cross_bij A) Function.bijective_id
    (fun n x => S.inc_cube M n x)).mpr
    (Cube.split_K u (S.etProbe A) (S.geometric A) M 0)

lemma inc_proj (n) :
    S.inc M _ n ((Q k).map (Box.proj k n)) = S.pass M _ (θ M k n) := by
  let x := S.pass M _ (θ M k n)
  change S.pull _ _ _ (S.pass M _ (pre (back k n) _)) = _
  rw [← act_pass,act, ← pull_comp_apply, ← Functor.map_comp]
  refine project_induction k n (fun f => S.pull ((Q k).map f) _ _ x = x) (by simp)
    (fun _ _ a b => by rw [Functor.map_comp,pull_comp_apply,b,a]) ?_
  intro i
  have h : S.pull ((Q k).map (reset k i)) _ _ x = 0 :=
    (S.act_pass M _ _).trans (by rw [reset_θ,map_zero])
  rw [Functor.map_sub,(Q k).map_id,pull_sub,AddMonoidHom.sub_apply,h]; simp

lemma inc_via_box (n) (f : A ⟶ J k n) :
    S.inc M A n ((Q k).map (f ≫ Box.proj k n)) = S.pass M _ (pre f (θ M k n)) := by
  rw [Functor.map_comp,inc_comp,inc_proj,act_pass]

variable {l : Type} [Field l] (U : System l)

/-- Applying a natural operation to an equality represented via a DA arrow. -/
lemma transform (F : DAgm k ⥤ DAgm l)
    (τ : ∀ C, Raw C (Theory k M) → U.Group M (F.obj (q C)).cell)
    (nat : ∀ {C D} (g : C ⟶ D) (x),
      U.act M (F.map ((Q k).map g)) (τ D x) = τ C (pre g x))
    (f : q A ⟶ q B) (x y)
    (h : S.pass M A x = S.act M f (S.pass M B y)) :
    τ A x = U.act M (F.map f) (τ B y) := by
  obtain ⟨C,s,g,hs,e⟩ := roof f
  have : IsIso ((Q k).map s) := (iso_Q_iff _).mpr hs
  have p : S.pass M C (pre s x) = S.pass M C (pre g y) := by
    rw [← act_pass,← act_pass,h]
    unfold act
    rw [← pull_comp_apply,e]
  obtain ⟨D,t,ht,w⟩ := (S.cl_eq_iff ..).mp p
  have : IsIso ((Q k).map t) := (iso_Q_iff _).mpr ht
  apply (U.pull_iso (F.map ((Q k).map s)) _ _).1
  rw [act, ← U.pull_comp_apply, ← F.map_comp,e]
  rw [← act, ← act, nat,nat]
  apply (U.pull_iso (F.map ((Q k).map t)) _ _).1
  rw [← act, nat,nat]
  exact congrArg (τ D) w

end System
end OAI.NumberTheory.Transcendence.MixedTate.DAK
