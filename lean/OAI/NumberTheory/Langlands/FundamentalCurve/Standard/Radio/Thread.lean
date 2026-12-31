module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Accord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lamp

/-!
# Bundle isomorphisms and intrinsic measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}
variable {S T U : Type} {P : Sheet D S} {Q : Sheet D T} {R : Sheet D U}
variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

open SheetBundle Canvas

private def twine (m : Matrix j ι ℂ) (a : Matrix Unit Unit ℂ) :=
  a () () • m

omit [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq j] [DecidableEq n] in
private theorem twine_mul (m : Matrix n j ℂ) (o : Matrix j ι ℂ) (a b) :
    twine (m*o) (a*b) = twine m a * twine o b := by
  simp [twine,Matrix.mul_apply,smul_smul]
  rw [mul_comm]

variable {A : SheetBundle P ι} {B : SheetBundle P j} {C : SheetBundle P n}
  {A' B' C' : SheetBundle P Unit}

private def thread (f : A.Hom B) (g : A'.Hom B') :
    (lamp A A').Hom (lamp B B') where
  val X := ⟨fun x s => twine (f.val X x s) (g.val X x s),
    continuous_pi fun s =>
      have h := (continuous_apply s).comp (g.val X).continuous
      (h.matrix_elem () ()).smul ((continuous_apply s).comp (f.val X).continuous)⟩
  natural r x s := by
    let h := congrArg₂ twine (f.natural r x s) (g.natural r x s)
    rw [twine_mul,twine_mul] at h
    exact h
private theorem thread_comp (f : A.Hom B) (f' : B.Hom C)
    (g : A'.Hom B') (g' : B'.Hom C') :
    (thread f' g').comp (thread f g) = thread (f'.comp f) (g'.comp g) :=
  Hom.ext (funext fun _ => ContinuousMap.ext fun _ => funext fun _ => (twine_mul ..).symm)

private theorem thread_id :
    thread (.id A) (.id A') = .id _ := by ext; simp [thread,twine]

theorem Alike.lit (h : Alike A B) (h' : Alike A' B') :
    Alike (lamp A A') (lamp B B') := by
  obtain ⟨f,g,r,s⟩ := h
  obtain ⟨a,b,t,u⟩ := h'
  exact ⟨thread f a,thread g b,by rw [thread_comp,r,t,thread_id],by rw [thread_comp,s,u,thread_id]⟩

theorem Aligned.lit {B : SheetBundle Q j} {B' : SheetBundle Q Unit} {u : Knot P Q}
    (h : Aligned u A B) (h' : Aligned u A' B') :
    Aligned u (lamp A A') (lamp B B') :=
  Alike.lit h h'
open Forms Monitor

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
variable {X : Clock k} {N : Deco.Family X.site} [Points k]

theorem read_aligned [HaveOmega k] {P : Sheet X.floor S} {Q : Sheet X.floor T}
    {A : SheetBundle P ι} {B : SheetBundle Q j} {u : Knot P Q} (h : Aligned u A B)
    {c d} (a : Sample X.deck N A.flat c d) : Sample X.deck N B.flat c d := by
  obtain ⟨f,g,r,s⟩ := h.flat
  exact a.change f g (fun _ _ => by rw [← Hom.comp_val,r,Hom.id_val])
    (fun _ _ => by rw [← Hom.comp_val,s,Hom.id_val])

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
