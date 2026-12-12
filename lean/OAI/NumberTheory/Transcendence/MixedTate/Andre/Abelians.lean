module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Operations
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.FramePolar
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XDegreeOne
public import OAI.NumberTheory.Transcendence.Geo.Theta.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Betti
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.Groups.RSys.Pairing

/-!
# Generation by h¹ of a single abelian variety

To supply Tate, use any nonzero h¹ (obtained here via theta
algebraization for a CM point), and its polarization map.
-/

public section

open AlgebraicGeometry CategoryTheory Function Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups RSys

section

variable {P : Pred qbar Op}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Vectors covered by images. -/
private def Hit (P : Pred qbar Op) (M : ASys n) (v : n → ℂ) : Prop :=
  ∃ (u : FI) (A : ASys u), P A ∧ ∃ f, A.IsHom M f ∧ ∃ x, f *ᵥ x = v

private lemma of_hit (cp : P.TensorClosed) (M : ASys n) (h : ∀ v, Hit P M v) : P M := by
  let s : Set (Submodule ℂ (n → ℂ)) :=
    {V | ∃ (u : FI) (A : ASys u), P A ∧ ∃ f, A.IsHom M f ∧ V = f.mulVecLin.range}
  have ne : s.Nonempty :=
    let ⟨_,_,ha,_,hf,_⟩ := h 0
    ⟨_, _, _, ha, _, hf, rfl⟩
  obtain ⟨_, ⟨u,A,ha,f,hf,rfl⟩, max⟩ :=
    (_root_.IsNoetherian.wf inferInstance).has_min s ne
  apply cp.epi ha hf
  intro v
  obtain ⟨w,B,hb,g,hg,y,rfl⟩ := h v
  suffices eq : f.mulVecLin.range = (f.fromCols g).mulVecLin.range by
    change _ ∈ f.mulVecLin.range
    rw [eq]
    exact ⟨Sum.elim 0 y, by simp⟩
  refine eq_of_le_of_not_lt ?_ (max _ ?_)
  · rintro _ ⟨x,rfl⟩
    exact ⟨Sum.elim x 0, by simp⟩
  · exact ⟨⟨u ⊕ w⟩, _, cp.sum ha hb, _, isHom_fromCols_iff.mpr ⟨hf,hg⟩, rfl⟩

end

private lemma generated_one
    {P : Pred qbar Op} (cp : P.TensorClosed) (B : Blocks)
    (X : SP) (d : DegreeOneGenerated ℂ X.pt)
    (one : ∀ (u : FI) (r : Frame X 1 u), P (r.piece 0))
    {i} (u : FI) (r : Frame X i u) :
    P (r.piece 0) := by
  let := B.toFrameFacts
  suffices H : ∀ (i) (x : X.H ℂ i) (u : FI) (r : Frame X i u),
      Hit P (r.piece 0) (r.decode.symm x) by
    apply of_hit cp
    intro v
    simpa using H i (r.decode v) u r
  intro j x
  induction (d x) with
  | zero =>
    intro u r
    exact ⟨⟨Unit⟩, _, cp.unit, _, isHom_zero _ _, 0, by simp⟩
  | add _ _ h k =>
    intro u r
    obtain ⟨a,_,ha,_,hf,x,hx⟩ := h u r
    obtain ⟨b,_,hb,_,hg,y,hy⟩ := k u r
    exact ⟨⟨a ⊕ b⟩, _, cp.sum ha hb, _, isHom_fromCols_iff.mpr ⟨hf,hg⟩,
      Sum.elim x y, by rw [fromCols_mulVec_sumElim, hx, hy, map_add]⟩
  | const a =>
    intro u r
    exact ⟨⟨Unit⟩, _, cp.unit, _, (B.one r).1, fun _ => a,
      r.decode.injective (by rw [Frame.decode_one, LinearEquiv.apply_symm_apply])⟩
  | one =>
    intro u r
    exact ⟨u, _, one u r, _, isHom_id _, _, one_mulVec _⟩
  | @cup i j _ e _ _ _ _ h k =>
    obtain ⟨_,⟨r⟩⟩ := FrameFacts.exists_frame X i
    obtain ⟨_,⟨s⟩⟩ := FrameFacts.exists_frame X j
    obtain ⟨a,_,ha,_,hf,x,hx⟩ := h (FI.of _) r
    obtain ⟨b,_,hb,_,hg,y,hy⟩ := k (FI.of _) s
    intro u t
    refine ⟨⟨a × b⟩, _, cp.tens ha hb, _, (B.cup r s t e 0 0).comp (hf.tens hg),
      vecTensor x y, t.decode.injective ?_⟩
    rw [← mulVec_mulVec, kronecker_mulVec_vecTensor, Frame.decode_cup,
      hx, hy, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

private structure Source where
  A : AGp (Sp qbar)
  av : A.AbVar
  u : FI
  r : Frame (SP.av av) 1 u

private def principal (s : Source) := s.r.plain.Principal

set_option backward.isDefEq.respectTransparency false in
private lemma principal_of_factor (B : Blocks) (s t : Source)
    (f : t.A.alg ⟶ s.A.alg) (g : s.A.alg ⟶ t.A.alg)
    (e : g ≫ f = 𝟙 _) :
    principal s ≤ principal t := by
  refine principal_le_principal.mpr ?_
  rw [← Frame.piece_zero, ← Frame.piece_zero]
  refine ⟨.x, .of_mono (B.pull t.r s.r f 0) ?_⟩
  refine LeftInverse.injective (g := (s.r.pullMap t.r g).mulVec) ?_
  intro x
  apply s.r.decode.injective
  rw [Frame.decode_pull, Frame.decode_pull]
  erw [← pullH_comp_apply, ← SFT.comp_an, e, SFT.id_an, pullH_id]
  rfl

private def sources : Pred qbar Op := ⨆ s, principal s

private lemma mem_sources (s : Source) : sources s.r.plain :=
  (Pred.iSup_iff _ _).mpr ⟨s, GeneratedBy.refl _⟩

private lemma sources_closed [Nonempty Source] (B : Blocks) : sources.TensorClosed := by
  let := B.toFrameFacts
  apply Pred.tensorClosed_iSup_of_directed (fun _ => tensorClosed_principal _)
  intro s t
  have prod := s.av.prod t.av
  obtain ⟨_,⟨r⟩⟩ := FrameFacts.exists_frame (SP.av prod) 1
  exact ⟨⟨_, prod, .of _, r⟩,
    principal_of_factor B s _ _ _ (SFT.pair_fst (𝟙 _) (SFT.toBase _ ≫ t.A.zeroHom)),
    principal_of_factor B t _ _ _ (SFT.pair_snd (SFT.toBase _ ≫ s.A.zeroHom) (𝟙 _))⟩

private lemma tate_mem (cp : sources.TensorClosed) (pol : FramePolar)
    (s : Source) (i : s.u) : sources aTate := by
  obtain ⟨g,_,p⟩ := pol
  obtain ⟨M,h⟩ := p s.r
  rw [linePow_neg_one] at h
  have p := mem_sources s
  refine cp.dual_iff.mp (cp.epi (cp.tens p p) ((pairingRow_isHom ..).mpr h.isHom) ?_)
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr h.isUnit (Pi.single i 1)
  intro w
  refine ⟨vecTensor (fun _ => w ()) v, ?_⟩
  ext ⟨⟩
  rw [pairingRow_apply, hv, dotProduct_single, mul_one]

open AGp Exponential Siegel

private lemma exists_source [ExpTheory] [Theta.Algebraize] [CMDensity] [CMArithmetic]
    (B : Blocks) : ∃ s : Source, Nonempty s.u := by
  have d := CMDensity.density (full 1)
  rw [loc_full] at d
  obtain ⟨τ,hτ,E,_,_,_,h⟩ := closure_nonempty_iff.mp
    (Set.Nonempty.mono d (IsSiegel.exists 1))
  obtain ⟨_,m,av,_⟩ := Theta.Algebraize.exists_mark hτ
    (CMArithmetic.arithmetic E hτ h)
  obtain ⟨r,_⟩ := B.of_basis (X := SP.av av) (m.bettiAlg av ℚ)
  exact ⟨⟨_, av, .of _, r⟩, inferInstanceAs (Nonempty (Idx 1))⟩

theorem Abelians.assemblyStep [ExpTheory] [AVDegreeOneTheory]
    [Theta.Algebraize] [CMDensity] [CMArithmetic] (B : Blocks) (pol : FramePolar) :
    Abelians := by
  constructor
  · apply Pred.generate_mono
    rintro _ _ _ _ ⟨_,av,i,r,t,e⟩
    exact ⟨SP.av av,i,r,t,e⟩
  intro n _ _ M
  constructor
  · obtain ⟨s,⟨i⟩⟩ := exists_source B
    have : Nonempty Source := ⟨s⟩
    have cp := sources_closed B
    have le : AbelianMotive ≤ sources := by
      refine Pred.generate_le ?_ cp
      rintro n _ _ _ ⟨_,av,i',r,t,rfl⟩
      refine cp.tateTwist ?_ (tate_mem cp pol s i) t
      rw [← r.piece_zero]
      exact generated_one cp B _ (av.degreeOneGenerated SP.qc ℂ)
        (fun u r => by
          rw [r.piece_zero]
          exact mem_sources ⟨_, av, u, r⟩)
        (FI.of n) r
    intro h
    obtain ⟨t,ht⟩ := (Pred.iSup_iff _ _).mp (le _ _ _ _ h)
    exact ⟨_, t.av, _, t.r, ht⟩
  · rintro ⟨_,av,_,r,h⟩
    refine (Pred.tensorClosed_generate AbelianAtom).generatedBy ?_ h
    exact .of ⟨_, av, 1, r, 0, r.piece_zero.symm⟩

end OAI.NumberTheory.Transcendence.MixedTate.Andre
