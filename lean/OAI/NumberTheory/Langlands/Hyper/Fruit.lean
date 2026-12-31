module

public import OAI.NumberTheory.Langlands.Hyper.Exterior
public import OAI.NumberTheory.Langlands.Hyper.Fibers

/-!
# Results on arbitrary probe extensions and reduced polynomial products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k]
  {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L]

/-- On a trial satisfying extension, abundance, fibers and weight conditions,
the conclusions of Paper 3 §22. -/
structure Trial.Fruit (T : Trial k C L) (J : GrothendieckTopology C)
    (W : Submodule k L) : Prop where
  good : T.Good J
  abundant : T.Abundant J
  fibers : T.Fibers J
  solve : Nonempty (T.Solve W)
  /-- col:freeness. Every graded probe family on Q (extension maps indexed
  linearly by F in each degree), with differential rule into the base,
  admits algebra splitting, simultaneously equivariant for extra grading
  actions and valid for any linear graded lifts. Such lifts always
  exist (`Family.solver`). -/
  free {A : Type} [Ring A] [Algebra k A] {a : DGA k A}
    {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
    (P : Family k Q F L) (r : Attach a P.gr) :
    a.From 0 → P.gr.From 1 → Nonempty ((P.kernel T r W).Splitting J)
  /-- Quotient parametrizes connecting classes. -/
  zero_iff (x) : good.boundary x = 0 ↔ x ∈ W
  /-- col:polynomial. Via quotient parametrization, these embed
  as a polynomial ring with algebra retraction (`Trial.Good.poly_X`). -/
  polynomial (s : T.Solve W) :
    ∃ f : (RingH.signed J T.A.wedge).Hom (Poly.signed (scalar k) (L ⧸ W)),
      Function.LeftInverse f (good.poly s)
  mul_ne {x y} (hx : x ∉ W) (hy : y ∉ W) :
    T.A.put (good.boundary x) * T.A.put (good.boundary y) ≠ 0

lemma Trial.Good.fruit [SplitResult] {T : Trial k C L} (t : T.Good J)
    (ha : T.Abundant J) (hf : T.Fibers J) {W : Submodule k L}
    (s : T.Solve W) (h : T.Detected J W) : T.Fruit J W where
  good := t
  abundant := ha
  fibers := hf
  solve := ⟨s⟩
  free P r := P.splitting r h
  zero_iff := t.zero_iff s h
  polynomial s := t.polynomial s h
  mul_ne := t.mul_ne s h

/- Equivariance of inclusion as well. -/

namespace Labelled.Kernel.Lift

variable
  {A : Type} [Ring A] [Algebra k A]
  {Q : Type} [AddCommGroup Q] [Module k Q]
  {a : DGA k A} {g : Grade k Q} {r : Attach a g} {E : Labelled C r}
  {S : E.Kernel} (l : S.Lift)

lemma acts (m : r.Mark) (X x) :
    (E.act m).app X (l.map X x) = l.map X ((S.markK m).act x) := by
  induction x using Free.induction a.toSigned S.gr with
  | base =>
    rw [map_base,E.act_base,Attach.Mark.act_base,map_base]
  | gen =>
    rw [map_gen,E.act_gen,Attach.Mark.act_gen,map_gen,(l.degree X).mark]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | mul _ _ hx hy => simp only [map_mul,hx,hy]

lemma acts_onCoh (m : r.Mark) (x) :
    RingH.post (E.act m) (l.sec.onCoh J x) =
      l.sec.onCoh J ((S.markK m).act.onCoh x) := by
  obtain ⟨x,rfl⟩ := S.rel.dga.surj_q x
  induction x using S.rel.dga.Z.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | homog i x hx =>
    rw [DGA.Hom.onCoh_q]
    exact ((l.sec.rep_q J (S.rel.dga.homog_Z.mp hx)).post _).eq
      (l.sec.rep_q J (S.rel.dga.homog_Z.mp ((S.markK m).act.onZ.homog hx)))
      (fun X => l.acts m _ _)

end Labelled.Kernel.Lift

end OAI.NumberTheory.Langlands.Hyper
