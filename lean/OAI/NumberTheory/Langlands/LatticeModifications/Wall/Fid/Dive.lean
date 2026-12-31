module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StageBill
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG _root_.CategoryTheory Space MeasureTheory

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


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [ECyAPI R.k] [Cup.API R.k]

private lemma resolves {O : Space R.k} {G : GD O} {d : ℤ} {μ : Cup.Degree G d}
    (h : μ.Valid) : Resolves μ := by
  intro _ _ _ _ _ t z w
  exact ⟨fun a => a.cup_eq h, fun e => e ▸ h.tally t z⟩

variable [Good (pt R.k)]

omit [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] in
private lemma cal (d : Diviner S) {l : ℕ} [NeZero l] {f : X ⟶ S.atlas l}
    (st : S.Stand f) (hi : IrreducibleSpace X.Pt) : Calibration S f := by
  obtain ⟨_,_,c⟩ := st.cart
  obtain ⟨P,e,_⟩ := S.action_cart c
  exact d st.charted st.dim hi P e

public lemma soundings_of [RiseAPI R] [R.Valid]
    [S.RateAPI] [S.Canvas] [S.OrbitLaw] [S.BedAPI]
    (d : Diviner S) : Soundings S := by
  refine ⟨?_,d,?_,?_⟩
  · intro b
    have hs := Shape.OrbitLaw.stabilizer b
    exact ⟨hs, ENNReal.toReal_pos
      (hs.2.measure_pos _ ⟨_,b.stabilizer.one_mem⟩).ne' hs.1.measure_lt_top.ne⟩
  · intro l _
    refine ⟨resolves (S.weight _).valid, ?_⟩
    intro X H f hx hd hi
    have st := Shape.Stand.stage hx hd
    refine ⟨cal d st hi, ?_⟩
    intro b x e z
    rw [Shape.raw_nil hx hd (orchSingleton st hi e.symm), Fintype.sum_unique]
    rfl
  · intro D O _ r ν ho hν
    have hr := Shape.RateAPI.rated r ho hν
    refine ⟨resolves hr.valid, ?_⟩
    intro X H f hx hd hi
    have st := Shape.Stand.screen_stage hx hd
    refine ⟨cal d st hi, RatFin.of_comp st.whir.fin, ?_⟩
    intro b x e z
    rw [hr.screen_nil ho hx hd (orchSingleton st hi e.symm), Fintype.sum_unique]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
