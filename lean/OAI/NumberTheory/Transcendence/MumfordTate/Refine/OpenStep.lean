module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.OpenSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RHCoh
public import OAI.NumberTheory.Transcendence.Geo.Betti.MV

/-! # Open-cover descent via rh local vanishing -/

public section
open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.Cube

variable {S : Scheme.{0}} {ι : Type}

variable [Deligne.RatioBlowup]

lemma IsOpenCube.acyclic [AlgebraicGeometry.IsNoetherian S] [LinearOrder ι] [Fintype ι]
    {X : Cube ι ⥤ SFT S} (h : IsOpenCube X)
    {P : (SFT S)ᵒᵖ ⥤ Cx} (mv : Deligne.MV P) :
    ((cell X).coh P).Acyclic := by
  apply (rhLocal_acyclic mv).of_val
  intro V _ _ _ s x
  obtain ⟨i,hi⟩ := h.2.2 x.val.support
  have := h.2.1 i
  obtain ⟨u,e⟩ := (Scheme.pt.mem_range_pt_iff _ x.val).mpr hi
  refine ⟨_,leg X i,⟨u, ?_⟩,?_,Subtype.ext e⟩
  · rw [← (leg X i).pt_over,e,x.prop]
  intro Y τ ht g hg
  refine acyclic_of_iso P (IsCartesian.of_equifibered h.1 ht) i ?_
  have : Mono (leg X i) := SFT.mono_of_hom _
  have sq := ht (stop (one i))
  have : Mono (leg Y i) := sq.mono_fst_of_mono this
  have : IsSplitEpi (leg Y i) := split_pull sq g hg
  exact isIso_of_mono_of_isSplitEpi _

open Betti

theorem BettiOpen.assemblyStep.{v,u} [BettiExcision] [PunchIso.{v,0,u,1,0}] :
    BettiOpen.{v,u} where
  qiso {_} _ s _ _ _ _ _ F A h T _ n := PunchIso.bijective F A _ n fun _ k _ =>
    (h _).acyclic (mv_an s T) k

end OAI.NumberTheory.Transcendence.Cube
