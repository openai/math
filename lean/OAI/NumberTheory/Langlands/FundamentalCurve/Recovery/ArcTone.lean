module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.OrbBundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tone

/-!
# Readback & tone under an equivariant comparison span

At any level; no simplicity here.
Input an Arc (presentation convention). For arbitrary base-field relabel
use after positioning both sides in a reference field.
This also includes exactly the comparison from an Alignment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Arc

open CategoryTheory Sites
open Sites.Display

variable {k : Type} [Field k] {D E : Display k}


set_option backward.isDefEq.respectTransparency.types false in
theorem squares {G H : Type} [Group G] [Group H] {S : Deck D G} {T : Deck E H}
    {φ : G →* H} (a : S.Ladder T φ) (g : G) :
    Squares a.top (S.move g) (T.move (φ g)) := by
  intro X
  obtain ⟨h, hh⟩ := T.factor (φ g) (a.arr (S.shift g X)) (by rw [a.tag,S.tag_shift])
  refine ⟨h, ?_⟩
  have t := a.base (S.shift g X)
  rw [hh] at t
  simpa using t

variable {G H : Ground} {S : Deck D G.Z} {T : Deck E H.Z}

section
/-! Also for abstract motion-by-motion comparison (without coherence)
on a single span. -/

variable {C : Display k} {f : DisplayMap C D} {g : DisplayMap C E}

private theorem patches {u v} (h : Squares f u v) (U : D.Patch) :
    (U.restrict v).view f.view = (U.view f.view).restrict u := by
  refine Patch.ext fun X => ?_
  obtain ⟨a, ha⟩ := h X
  simpa [ha] using! (U.map a).symm

private theorem equations {u v} (h : Squares f u v) (I : D.Eqn) :
    (I.restrict v).view f.view = (I.view f.view).restrict u := by
  refine Eqn.ext fun X => ?_
  obtain ⟨a, ha⟩ := h X
  simpa [ha] using! (I.map a).symm

variable [IsSite D] [IsSite E] [IsSite C] [IsDense f] [IsDense g]

variable (f g) in
abbrev traces : TraceIso D E :=
  Ambient.traceComp (Ambient.overView f.view) (Ambient.overView g.view).symm


variable (f g) in
theorem traces_patch (U : D.Patch) :
    ((traces f g).patch U).view g.view = U.view f.view :=
  (Patch.viewIso g.view).apply_symm_apply _

variable (f g) in
theorem traces_eqn (I : D.Eqn) :
    ((traces f g).eqn I).view g.view = I.view f.view :=
  (Eqn.viewIso g.view).apply_symm_apply _

abbrev byMotion (φ : G.Z ≃* H.Z)
    (h : ∀ z, ∃ u, Squares f u (S.move z) ∧ Squares g u (T.move (φ z))) :
    UnaryWitness S.move T.move where
  toTraceIso := traces f g
  motion := φ
  turn_patch z U := by
    obtain ⟨u, r, s⟩ := h z
    apply (Patch.view_bijective g.view).1
    beta_reduce
    rw [traces_patch, patches r, patches s, traces_patch]
  turn_eqn z I := by
    obtain ⟨u, r, s⟩ := h z
    apply (Eqn.view_bijective g.view).1
    beta_reduce
    rw [traces_eqn, equations r, equations s, traces_eqn]
end


variable [IsSite D] [IsSite E] {φ : G.Z ≃* H.Z} (a : Arc S T φ)

abbrev witness : UnaryWitness S.move T.move :=
  letI := a.src_top; letI := a.tgt_top
  byMotion (f := a.src.top) (g := a.tgt.top) φ
    (fun z => ⟨_, squares a.src z, squares a.tgt z⟩)

theorem span (I : D.Eqn) :
    I.restrict a.src.top = (a.witness.eqn I).restrict a.tgt.top :=
  letI := a.src_top; letI := a.tgt_top
  (traces_eqn a.src.top a.tgt.top I).symm

theorem patches_match (U : D.Patch) :
    U.restrict a.src.top = (a.witness.patch U).restrict a.tgt.top :=
  letI := a.src_top; letI := a.tgt_top
  (traces_patch a.src.top a.tgt.top U).symm

theorem witness_aligned {C : Display k} [IsSite C]
    {f : DisplayMap C S.quot} [IsDense f] {g : DisplayMap C T.quot} [IsDense g]
    (b : Deck.Alignment f.view g.view) :
    (alignedArc b).witness = Recovery.witness b := rfl

variable {M : Marks G.Pt D} {N : Marks H.Pt E}
  [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
  [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]

theorem readback [HaveReadback] (m : M.Unary S.move) (n : N.Unary T.move) :
    Nonempty (Readback a.witness M N) :=
  HaveReadback.readback m n _


open Forms HeckeLFunctions HeckeLFunctions.Lift Product

variable [Points k] {o : G.Retained} {p : H.Retained}
  {V : Harmonic G.K} {W : Harmonic H.K}
  {l : (notes M o).Leaf V} {m : (notes N p).Leaf W}
  {d : Div G →ₗ[ℝ] ℝ} {e : Div H →ₗ[ℝ] ℝ}

/-- For canonical SES comparison use the Arc itself (move/label data),
Readback: Comparable by `comparable`, `comparable_symm` with `a.span`,
and `Tone.caliper` from here (thus agreement of approvals).
-/
theorem tone [Setup.HaveCalipers k] [HaveOmega k]
    (mf : M.Unary S.move) (nf : N.Unary T.move)
    (s : Solo G S l d) (t : Solo H T m e) (r : Readback a.witness M N) :
    Nonempty (Tone l m d e a.src.top a.tgt.top r) :=
  letI := a.src_top; letI := a.tgt_top
  Recovery.tone mf.toFracs nf.toFracs s t r a.span
    (fun z => ⟨_, squares a.src z, squares a.tgt z⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Arc

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

open Sites Forms Product HeckeLFunctions.Lift

/-- Credentials sufficient for Arc comparisons (also under positioning):
all inputs to `Arc.readback` and `Arc.tone` on one side of the comparison. -/
structure Permit {k : Type} [Field k] [Points k] {G : Ground} [G.Places]
    {D : Display k} (S : Deck D G.Z) (M : Marks G.Pt D)
    (V : Harmonic G.K) (o : G.Retained) (d : Product.Div G →ₗ[ℝ] ℝ) : Prop where
  read : HaveReadback
  cal : Setup.HaveCalipers k
  omega : HaveOmega k
  site : IsSite D
  [continuous : ContinuousConstSMul G.Z G.Pt]
  orbits : G.OrbitRules
  unary : M.Unary S.move
  solo : ∃ l : (notes M o).Leaf V, Solo G S l d

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
