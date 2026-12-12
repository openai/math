module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.DisjointUnions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.HolderEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DisjointUnion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.DegreeAddition
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.CoverRealization
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric

/-!
# Allowing unions and permutations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

/-- Input from MetricMesh/WeakCalculus, a mesh component inclusion for the same
metric is holomorphic. -/
def ComponentHol : Prop :=
  ∀ {ι κ S T : Type} [Finite ι] [Finite κ]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {f : ι → κ} {M : Mesh ι} {N : Mesh κ}
    {p : ι → ℂ → S} {q : κ → ℂ → T} {g : Cloth κ} {G : S → T},
  M.Component N f → M.Realizes (g ∘ f) p → N.Realizes g q →
  Mesh.Threads f p q G → Hol G

theorem Weld.of_prerequisites [MeshGluing.Principle.{u}] [ConformalMeshes] [FieldRecovery.Course.{u}] [Satin.{u}]
    (c : ComponentHol) : Weld.{u} where
  comp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ p _ h k
    obtain @⟨_,_,_,_,M,g,r,hr,en,F,_,hf,hF⟩ := h
    have eq : MeshGluing.charge (g ∘ k) (p.comp k).f = MeshGluing.charge g p.f :=
      k.tsum_eq (fun i => energy (g i) (p.f i) patch)
    rw [← eq]
    exact .mk (p := p.comp k) ((M.component_reindex k).realizes k.surjective hr)
      (congrArg (fun n => n ∘ k) en) F (fun i => hf (k i)) (fun i => hF (k i))
  plus := by
    intro X _ _ _ _ _ _ _ ι κ _ _ p q _ _ a b
    obtain @⟨S,_,_,_,M,g,i,hi,n,F,L,hf,hF⟩ := a
    obtain @⟨T,_,_,_,N,l,j,hj,m,G,R,hd,hG⟩ := b
    let r := p.plus q
    let w : Cloth (ι ⊕ κ) := Sum.elim g l
    have smooth : Cloth.Smooth w := by
      constructor
      · rintro (_|_)
        · exact hi.smooth.contDiff _
        · exact hj.smooth.contDiff _
      · rintro (_|_)
        · exact hi.smooth.pos _
        · exact hj.smooth.pos _
    obtain ⟨U,_,_,_,k,hk⟩ := ConformalMeshes.realize (hi.closed.sum hj.closed) smooth
    have lip : FaceLip (max L R) r.f := by
      rintro (_|_)
      · exact (hf _).weaken (le_max_left _ _)
      · exact (hd _).weaken (le_max_right _ _)
    have fits : (M.sum N).Fits r.f :=
      ((hi.fits.comp F).congr hF).sum ((hj.fits.comp G).congr hG)
    obtain ⟨H,hH⟩ := hk.toPresents.desc fits
    have holds := Satin.hold hk H (lip.congr (fun i => (hH i).symm))
    have := hi.toPresents.compact
    have := hj.toPresents.compact
    have := hk.toPresents.compact
    obtain ⟨A,hA⟩ := (M.component_inl N).toLink.map hi.toPresents hk.toPresents
    obtain ⟨B,hB⟩ := (M.component_inr N).toLink.map hj.toPresents hk.toPresents
    have cost := FieldRecovery.two
      (c (M.component_inl N) (g := w) hi hk hA)
      (c (M.component_inr N) (g := w) hj hk hB)
      (Mesh.Threads.bijective_inl_inr hi.toPresents hj.toPresents hk.toPresents hA hB) holds
    have left : H ∘ A = F := by
      funext x
      obtain ⟨t,z,hz,rfl⟩ := hi.surj x
      exact (congrArg H (hA t hz)).trans ((hH (.inl t) hz).trans (hF t hz).symm)
    have right : H ∘ B = G := by
      funext x
      obtain ⟨t,z,hz,rfl⟩ := hj.surj x
      exact (congrArg H (hB t hz)).trans ((hH (.inr t) hz).trans (hG t hz).symm)
    rw [left,right] at cost
    have eq : MeshGluing.charge w r.f = MeshGluing.charge g p.f + MeshGluing.charge l q.f := by
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite κ
      unfold MeshGluing.charge
      rw [tsum_fintype,tsum_fintype,tsum_fintype,Fintype.sum_sum_type]
      rfl
    have nf := (MeshGluing.Principle.law hi hi hf hF hF).finite
    have ng := (MeshGluing.Principle.law hj hj hd hG hG).finite
    have both : r.Owes ((SurfaceEnergy.cost H).toReal - MeshGluing.charge w r.f) :=
      .mk (p := r) hk (congrArg₂ Sum.elim n m) H lip hH
    rwa [cost,ENNReal.toReal_add nf ng,eq,add_sub_add_comm] at both

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
