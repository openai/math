module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram
public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison

/-!
# Termwise comparison for forms
-/

public section

namespace OAI.NumberTheory.Transcendence.DiffSh

universe u v

variable {S T : Site.{0}} {R : RingSh S} {L : RingSh.{0,u} T}
  {P : PrelogSh R} {Q : PrelogSh.{0,u,v} L}
  {D : DiffSh P} {E : DiffSh Q}
  {A B : Type*} [CommRing A] [CommRing B]
  {α : A →+* R.Sections} {β : B →+* L.Sections}
  {f : Geom T S} {a : RingSh.Map f R L}
  {φ : P.Map Q a}

lemma Over.compat_piece (h : D.Over α) (i : ℤ) :
    letI := h.constMap.scalar
    let ac : (D.cdga.cx.term i).Action R := (D.piece i).action
    ac.Compat α := by
  let := h.constMap.scalar
  exact (D.piece i).compat_action _

lemma Over.hasAction (h : D.Over α) (i : ℤ)
    (p : ModSh R → Prop) (hp : p (D.piece i)) :
    letI := h.constMap.scalar
    QC.HasAction α p (D.cdga.cx.term i) :=
  letI := h.constMap.scalar
  ⟨(D.piece i).action, h.compat_piece i, hp⟩

lemma Allows.matchPull (k : D.Allows E φ) (h : D.Over α) (h' : E.Over β)
    (bc : ∀ t, (D.stalk (f t)).OmegaBC (E.stalk t) (φ.stalk t))
    (i : ℤ) (p : ModSh R → Prop) (hp : p (D.piece i)) :
    letI := h.constMap.scalar
    letI := h'.constMap.scalar
    QC.MatchPull a α β p (k.map.cx.hom.termMap i) :=
  letI := h.constMap.scalar
  letI := h'.constMap.scalar
  ⟨(D.piece i).action, (E.piece i).action, h.compat_piece i, h'.compat_piece i, hp,
    show (k.pieceMap i).IsBC from fun t => (bc t).piece _⟩

lemma Allows.hbc (k : D.Allows E φ) (h : D.Over α) (h' : E.Over β)
    {p : ModSh R → Prop} {σ : A →+* B}
    (comp : QC.FlatComparison.{_, max u v} σ a α β p)
    (bc : ∀ t, (D.stalk (f t)).OmegaBC (E.stalk t) (φ.stalk t))
    (hb : D.cdga.cx.Bounded)
    (hp : ∀ i, p (D.piece i)) :
    letI := h.constMap.scalar
    letI := h'.constMap.scalar
    k.map.cx.rg.HBC σ :=
  letI := h.constMap.scalar
  letI := h'.constMap.scalar
  comp.terms hb (w := k.map.cx.hom) (fun i => k.matchPull h h' bc i p (hp i))

end OAI.NumberTheory.Transcendence.DiffSh
