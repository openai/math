module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RecipeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.AG.Cup.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StageBill
import OAI.NumberTheory.Langlands.Steam
import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space MeasureTheory

section
-- Also used privately in Reading.RootProof.
variable {R : Roster} [ChartDimAPI R.k] {S : Shape R} {X : Space R.k}

private lemma orchSingleton [S.BedAPI]
    {l : ℕ} [NeZero l] {f : X ⟶ S.atlas l}
    (st : S.Stand f) (hi : IrreducibleSpace X.Pt)
    {b : Badge S (baseAlg R.k)} {u : X (baseAlg R.k)}
    (e : f.app u = b.low l) :
    Orchard.Cover (fun _ : Unit => b) f := by
  have h := st.eye hi
  have eq : b.canopy l = closure (Set.range (ptMap f)) := by
    rw [Badge.canopy,beneath]
    apply (S.bed _).minimal h ((S.gd l).isClosed_hull _) ((S.gd l).stable_hull _)
    · exact GD.hull_min (Set.singleton_subset_iff.mpr
        (subset_closure ⟨_,by rw [ptMap_ratPt,e]⟩)) h.closed h.stable
    · exact ⟨_,(S.gd l).mem_hull_singleton _⟩
  rw [← eq] at h
  refine ⟨⟨fun _ _ ne => (ne (Subsingleton.elim ..)).elim,
    fun _ => h.irred,fun _ => h.dim⟩,?_⟩
  rw [Set.iUnion_const,eq]
  exact subset_closure

end

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S} {X : Space R.k}
  [ChartDimAPI R.k] [Cup.API R.k] [NeZero O.level] [S.BedAPI] [S.Canvas]

public lemma point
    {f : X ⟶ O.sp} {C : Cadastre S} {r : Reading D O} {ν μ}
    (hv : C.Valid) (hr : r.Rated ν μ)
    {H : GD X} (hs : Present (S.overhead O.level) H f)
    {t : Display f} (ht : t.Visible C r)
    {b : Badge S (baseAlg R.k)} {x : t.A (baseAlg R.k)}
    (hb : b.low O.level = t.raw.app x)
    {c} (hc : C t.raw b c)
    {z} {q : ℚ} (he : ECy.push t.proj z = q • ECy.pull t.toRaw c) :
    μ.cup.app H f [] z = q * ν.amount (t.event r b) / R.Haar.real b.stabilizer := by
  have hb' := ht.rooted hb
  have st := Shape.Stand.raw ht.thinA
  have orch := orchSingleton st ht.irredA hb.symm
  have wg : (S.wingNumber t.raw c x : ℝ) = 1 := by
    have h := (hv ht.thinA ht.irredA b x hb).2 c hc
    rw [Shape.Canvas.mass ht.thinA orch, Fintype.sum_unique, hb,
        Shape.gather_mono t.closedRaw.mono] at h
    exact (div_left_inj' hb'.vol.ne').mp h
  have eq : r.wingSample b t.sp (ECy.pull t.toRaw c) =
      LocallyConstant.charFn ℝ hb'.event := by
    ext d
    rw [Reading.sample]
    by_cases h : d ∈ t.event r b
    · simp only [LocallyConstant.coe_charFn, h, Set.indicator_of_mem]
      obtain ⟨y,hy⟩ := h
      have := t.closedRaw.mono
      have ey : t.toRaw.app y = x := by
        apply (app_injective t.raw)
        rw [← comp_app,← t.sq,comp_app,hy,Reading.spBase_lands,hb]
      rw [← hy, Shape.gather_mono t.closedSp.mono, t.sq,
        (S.whirLaw _).pull st.whir ht.thinB.charted ht.etale, ey, wg]
      rfl
    · rw [Shape.gather_miss h]
      simp [LocallyConstant.coe_charFn,h]
  have cover := (orch.pre t.toRaw).sub
  rw [← t.sq] at cover
  rw [hr.valid.laws.nil hr.valid hs.toStage hs.dim ht.thinB _ t.fac, he, map_smul,
    hr.orchard orch.toOrchard ht.thinB cover, Fintype.sum_unique,eq,Rat.smul_def,
    ν.amount_eq hb'.event,mul_div_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
