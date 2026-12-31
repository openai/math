module

public import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageCuts
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.LeadingSubobject

/-!
# Stages

Keep coordinates flexible in the realization category when forming sums and tensors.
This is just `TFun.Frame` with objects bundled.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]

/-- A raw object and a choice of realization. -/
structure Stage (f : TFun C D) where
  raw : C
  out : D
  frame : f.Frame raw out

namespace Stage

@[instance_reducible] def single (f : TFun C D) (X : C) : Stage f :=
  ⟨_, _, .refl f X⟩

@[instance_reducible] def unit (f : TFun C D) : Stage f :=
  ⟨_, _, .unit f⟩

variable {f : TFun C D}

@[instance_reducible] def tensor (X Y : Stage f) : Stage f :=
  ⟨_, _, X.frame.tensor Y.frame⟩

structure Link (X Y : Stage f) where
  raw : IsoA X.raw Y.raw
  out : IsoA X.out Y.out
  ok : X.frame.Lifts Y.frame raw.hom out.hom

namespace Link

variable {X Y Z : Stage f}

@[instance_reducible] def refl (X : Stage f) : Link X X :=
  ⟨.refl _, .refl _, X.frame.lifts_aid⟩

@[instance_reducible] def trans (e : Link X Y) (g : Link Y Z) : Link X Z :=
  ⟨e.raw.trans g.raw, e.out.trans g.out, e.ok.seq g.ok⟩

@[instance_reducible] def symm (e : Link X Y) : Link Y X :=
  ⟨e.raw.symm, e.out.symm, e.ok.inv⟩

@[instance_reducible] def ofRaw (X Y : Stage f) (e : IsoA X.raw Y.raw) : Link X Y :=
  ⟨e, X.frame.iso.trans ((f.iso e).trans Y.frame.iso.symm), X.frame.lifts_iso ..⟩

@[instance_reducible] def tensor {T : Stage f} (e : Link X Y) (g : Link Z T) :
    Link (X.tensor Z) (Y.tensor T) :=
  ⟨e.raw.tensor g.raw, e.out.tensor g.out, e.ok.tensor g.ok⟩

end Link

variable (X Y Z : Stage f)

@[instance_reducible] def lUnit : Link ((unit f).tensor X) X :=
  ⟨tLUnit _, tLUnit _, X.frame.lifts_tLUnit⟩

@[instance_reducible] def braid : Link (X.tensor Y) (Y.tensor X) :=
  ⟨tBraid .., tBraid .., X.frame.lifts_tBraid ..⟩

@[instance_reducible] def assoc : Link ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) :=
  ⟨tAssoc .., tAssoc .., X.frame.lifts_tAssoc ..⟩

variable {I : Type} [Finite I] (S : I → Stage f)

@[instance_reducible] def sum : Stage f where
  raw := bipro fun i => (S i).raw
  out := bipro fun i => (S i).out
  frame := ⟨(bipro.iso fun i => (S i).frame.iso).trans (f.biproIso _).symm⟩

open bipro

lemma lifts_proj (i : I) :
    (sum S).frame.Lifts (S i).frame (proj _ i) (proj _ i) := by
  simp [TFun.Frame.Lifts, sum]

lemma lifts_of_proj {g : Mor X.raw (sum S).raw} {k : Mor X.out (sum S).out}
    (h : ∀ i, X.frame.Lifts (S i).frame (g ≫ₐ proj _ i) (k ≫ₐ proj _ i)) :
    X.frame.Lifts (sum S).frame g k := by
  have h' := X.frame.lifts_image (sum S).frame g
  exact (ext_in fun i => (h'.seq (lifts_proj S i)).unique (h i)) ▸ h'

@[instance_reducible] def distrib :
    Link (X.tensor (sum S)) (sum fun i => X.tensor (S i)) where
  raw := (tLeft _).biproIso _
  out := (tLeft _).biproIso _
  ok := lifts_of_proj _ _ fun i => by
    erw [AF.biproIso_hom_proj, AF.biproIso_hom_proj]
    exact X.frame.lifts_aid.tensor (lifts_proj S i)

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac
open Backstage

variable {C D M : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Abel M]
variable {f : TFun C D} {W : Backstage C M}

structure Studio (f : TFun C D) (W : Backstage C M) : Prop where
  exact : f.Exact
  good : W.Good

namespace Stage

open CategoryTheory.Langlands

/-- Present a cut of a lift. -/
def project (X : Stage f) (A : W.Lift X.raw) (U : Sb A.obj) : Sb X.out :=
  X.frame.iso.inv.push (f.sub (A.cut U))

variable (X Y : Stage f) (A : W.Lift X.raw)

lemma project_top : X.project A ⊤ = ⊤ := by
  simp [project, X.frame.iso.inv_epic.range]

lemma project_bot : X.project A ⊥ = ⊥ := by
  simp [project]

variable (h : Studio f W)
include h

lemma project_sup (U V : Sb A.obj) :
    X.project A (U ⊔ V) = X.project A U ⊔ X.project A V := by
  simp [project, Lift.cut_sup h.good, h.exact.sub_sup, Mor.push_sup]

lemma project_inf (U V : Sb A.obj) :
    X.project A (U ⊓ V) = X.project A U ⊓ X.project A V := by
  simp [project, Lift.cut_inf h.good, h.exact.sub_inf, X.frame.iso.inv_monic.push_inf]

variable {X Y A} {B : W.Lift Y.raw}
variable {g : Mor A.obj B.obj} {k : Mor X.raw Y.raw} {l : Mor X.out Y.out}

lemma project_push (hg : A.Shows B g k) (hl : X.frame.Lifts Y.frame k l) (U : Sb A.obj) :
    Y.project B (g.push U) = l.push (X.project A U) := by
  rw [project, hg.cut_push h.good, h.exact.sub_push, ← Mor.seq_push, hl.via_inv, Mor.seq_push]
  rfl

lemma project_pull (hg : A.Shows B g k) (hl : X.frame.Lifts Y.frame k l) (V : Sb B.obj) :
    X.project A (g.pull V) = l.pull (Y.project B V) := by
  apply X.frame.iso.inv_epic.pull_injective
  rw [project, X.frame.iso.inv_monic.pull_push, hg.cut_pull h.good, h.exact.sub_pull,
    ← Mor.seq_pull, ← hl.via_inv, Mor.seq_pull, project, Y.frame.iso.inv_monic.pull_push]

omit h

def present (X : Stage f) (U : Sb X.raw) : Sb X.out :=
  X.frame.iso.inv.push (f.sub U)

lemma present_range (hf : f.Exact) (hl : X.frame.Lifts Y.frame k l) :
    Y.present k.range = l.range := by
  rw [present, hf.sub_range, ← Mor.range_seq, hl.via_inv]
  simp [Mor.range_seq, X.frame.iso.inv_epic.range]

section

variable [TensorExact C] [TensorExact D]
variable (X Y)

lemma present_left (hf : f.Exact) (U : Sb Y.raw) :
    (X.tensor Y).present ((tLeft X.raw).sub U) = (tLeft X.out).sub (Y.present U) := by
  let Z := single f U.obj
  have h := Z.frame.lifts_image Y.frame U.incl
  rw [← U.range_incl, (tLeft_exact _).sub_range, present_range hf h, (tLeft_exact _).sub_range]
  exact present_range (X := X.tensor Z) hf (X.frame.lifts_aid.tensor h)

lemma present_right (hf : f.Exact) (U : Sb X.raw) :
    (X.tensor Y).present ((tRight Y.raw).sub U) = (tRight Y.out).sub (X.present U) := by
  let Z := single f U.obj
  have h := Z.frame.lifts_image X.frame U.incl
  rw [← U.range_incl, (tRight_exact _).sub_range, present_range hf h, (tRight_exact _).sub_range]
  exact present_range (X := Z.tensor Y) hf (h.tensor Y.frame.lifts_aid)

include h

lemma project_pad (B : W.Lift Y.raw) (U : Sb B.obj) :
    (X.tensor Y).project (B.pad X.raw) ((W.act.left X.raw).sub U) =
      (tLeft X.out).sub (Y.project B U) := by
  rw [project, Lift.cut_pad h.good]
  exact present_left X Y h.exact _

lemma project_pad_right (B : W.Lift Y.raw) (U : Sb X.raw) :
    (X.tensor Y).project (B.pad X.raw) ((W.act.right B.obj).sub U) =
      (tRight Y.out).sub (X.present U) := by
  rw [project, Lift.cut_pad_right h.good]
  exact present_right X Y h.exact _

end

variable {I : Type} [Finite I] (S : I → Stage f) (L : ∀ i, W.Lift (S i).raw)

open bipro

omit [Abel C] [Abel D] in
lemma lifts_incl (i : I) :
    (S i).frame.Lifts (sum S).frame (incl (fun i => (S i).raw) i)
      (incl (fun i => (S i).out) i) := by
  refine lifts_of_proj _ _ fun j => ?_
  rcases eq_or_ne i j with rfl|ne
  · rw [incl_proj, incl_proj]
    exact TFun.Frame.lifts_aid ..
  · rw [incl_proj_ne _ ne, incl_proj_ne _ ne]
    exact TFun.Frame.lifts_zero ..

include h

lemma project_prodPi (U : ∀ i, Sb (L i).obj) :
    (sum S).project (Lift.sum L) (Sb.prodPi U) = Sb.prodPi fun i => (S i).project (L i) (U i) := by
  apply le_antisymm
  · refine Sb.le_prodPi_iff.mpr fun i => ?_
    rw [← project_push h (Lift.shows_proj L i) (lifts_proj S i), Sb.push_proj_prodPi]
  · refine Sb.prodPi_le_iff.mpr fun i => ?_
    rw [← project_pull h (Lift.shows_incl L i) (lifts_incl S i), Sb.pull_incl_prodPi]

lemma project_face (s : Set I) :
    (sum S).project (Lift.sum L) (Sb.face _ s) = Sb.face _ s := by
  rw [Sb.face, project_prodPi h, Sb.face]
  congr 1; funext i
  split
  · exact project_top ..
  · exact project_bot ..

lemma project_head (o : LinearOrder I) (U : Sb (bipro fun i => (L i).obj)) (i : I) :
    (S i).project (L i) (U.head o i) =
      ((sum S).project (Lift.sum L) U).head o i := by
  rw [Sb.head, project_push h (Lift.shows_proj L i) (lifts_proj S i),
    project_inf _ _ h, project_face h]
  rfl

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
