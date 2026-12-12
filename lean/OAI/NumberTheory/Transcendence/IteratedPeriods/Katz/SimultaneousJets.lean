module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.WidePullback
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Stalks
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.QuasiIsomorphism

/-!
# Wide pullback of the individual jets giving simultaneous dual-numbers jet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

open CDGACoeffs

variable {A B : CDGACoeffs.{0,0} S}

def relOne {D : JetData A B} (g : D.Good) : Graded B.cx g.cx where
  f _ _ _ := .inr ..
  map _ _ _ _ h := ⟨Sheets.good_zero _ _,h⟩
  commute e z n _ := Prod.ext (map_zero (((A.move e).app z).component n)) rfl

abbrev Forms (A : CDGACoeffs.{0,0} S) (ι : Type) :=
  ∀ j z, ι → ((A.obj j).stalk z).Piece 1

variable [Fintype ι] {X : ι → CDGACoeffs.{0,0} S}

structure JetData (π : A.Hom B) (w : Forms A ι) (f : ∀ i, A.Hom (X i))
    (D : ∀ i, CDGACoeffs.JetData (X i) B) : Prop where
  probe j z : Probe ((π.app j).app z) (w j z)
    (fun i => ((f i).app j).app z) (fun i => ((D i).obj j).stalk z)
  reg i : (D i).Regular

namespace JetData
variable {π : A.Hom B} {w : Forms A ι} {f : ∀ i, A.Hom (X i)}
  {D : ∀ i, CDGACoeffs.JetData (X i) B} (k : JetData π w f D)

abbrev g i := (k.reg i).good
abbrev u i := (k.g i).p

def jetComponent (j i : ι) : Graded B.cx (k.g i).cx := by
  classical
  exact if i = j then relOne (k.g i) else grade 0

lemma value [DecidableEq ι] (l i j z n y) :
    (k.jetComponent l i).f j z n y = (0,if i = l then y else 0) := by
  by_cases h : i = l
  · rw [jetComponent,ite_eq_left h,ite_eq_left h]; rfl
  · rw [jetComponent,ite_eq_right h,ite_eq_right h]; rfl

lemma eval_jetComponent (l i j z n y) :
    eval (k.u i) j z n ((k.jetComponent l i).f j z n y) = 0 := by
  classical
  rw [k.value]
  exact map_zero ((((D i).π.app j).app z).component n)

def roof : Roof ι A.cx B.cx where
  K := Wide.K k.u
  p := Wide.p k.u
  q i := (k.g i).q.comp (Wide.v k.u i)
  ab := Wide.lift k.u π.cxHom (fun i => (k.g i).unit.comp (f i).cxHom)
    (fun i j z n x => (k.probe j z).square i n x)
  rel i := Wide.liftGr k.u (grade 0) (k.jetComponent i) (k.eval_jetComponent i)

def v (i) : k.roof.K.Hom (k.g i).cx := Wide.v k.u i

lemma probed (j z) : Probed ((π.app j).app z)
    (fun i => ((f i).app j).app z)
    (g := fun i => k.g i j z)
    (point k.roof.p j z) (fun i => point (k.v i) j z)
    (point k.roof.ab j z) (fun i => (k.roof.rel i).f j z) where
  ext _ := Wide.ext k.u
  sq i := Wide.square k.u i j z
  p_ab _ _ := rfl
  v_ab _ _ _ := rfl
  p_rel _ _ _ := rfl
  v_rel i l := k.value l i j z

lemma sharp (j z) : SplitExtension (point π.cxHom j z)
    (fun i => wedge ((π.app j).app z) (w j z i))
    (point k.roof.p j z) (fun i => point (k.roof.q i) j z)
    (point k.roof.ab j z) (fun i => (k.roof.rel i).f j z) :=
  (k.probed j z).sharp (k.probe j z) (fun i => k.reg i j z)

lemma qiso : k.roof.p.Qiso := fun j z => (k.sharp j z).qiso

lemma isGE (j) (ha : (A.cx.obj j).IsGE 0) : (k.roof.K.obj j).IsGE 0 :=
  fun z => (k.sharp j z).isGE 0 (ha z)

lemma conn (i) (W : Cell J) (d x) :
    (D i).conn W d (k.roof.p.hcell W d x) = (k.roof.q i).hcell W d x := by
  have hp : (k.g i).p.comp (k.v i) = k.roof.p := Wide.square_hom k.u i
  have hq : (k.g i).q.comp (k.v i) = k.roof.q i := rfl
  rw [← hp, ← hq,Coeffs.Hom.hcell_comp,Coeffs.Hom.hcell_comp]
  exact CDGACoeffs.JetData.conn_p (k.reg i) ((k.v i).hcell W d x)

end JetData
end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
