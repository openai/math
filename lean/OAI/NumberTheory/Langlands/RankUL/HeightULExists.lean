module

public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.RawPP.Height.Lsc
import OAI.NumberTheory.Langlands.HeightULBasic
import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.RankUL.ULOps
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Variational ultralimit height

On a rank ultraproduct via a countably incomplete ultrafilter, the
ultralimit relation of *attainable* height values is closed in the product of the
rank metric topology and the compact extended reals, by a diagonal argument.
This gives a lower semicontinuous minimum height in each fiber. The axioms for
height on a PP still hold, including additivity on direct sums (use grading
inequality for the lower bound).
-/

public section

namespace OAI.NumberTheory.Langlands.RankUL
open Filter Topology
open scoped ENNReal

variable {C : Ac} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  (Q : RankPP.UL U S T) {X : C}

/-- Closedness of the graph of attainable values of an arbitrary observable. -/
theorem attainable_closed [U.CI] {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] (v : ∀ i, (S i).pred X → Y) :
    IsClosed {z : T.pred X × Y | ∃ p, Q.cls p = z.1 ∧
      Tendsto (fun i => v i (p i)) U.f (𝓝 z.2)} := by
  rw [isClosed_iff_frequently]
  intro z hz
  obtain ⟨r,hr⟩ := Q.surj z.1
  obtain ⟨s,hs,b⟩ := (nhds_basis_opens ((0:ℝ), z.2)).exists_antitone_subbasis

  have c (n) : ∀ᶠ i in U.f, ∃ p, ∀ k < n, ((S i).len.dist p (r i), v i p) ∈ s k := by
    have t : Tendsto (fun w => (dist w.1 z.1, w.2)) (𝓝 z) (𝓝 (0, z.2)) := by
      rw [← dist_self z.1]
      exact (continuous_fst.continuousAt.dist tendsto_const_nhds).prodMk_nhds
        continuous_snd.continuousAt
    obtain ⟨w,⟨p,hp,h⟩,hw⟩ :=
      (hz.and_eventually (t.eventually ((hs n).2.mem_nhds (hs n).1))).exists
    change (dist w.1 z.1, w.2) ∈ s n at hw
    rw [← hp, ← hr, T.dist_eq] at hw
    exact (((Q.tendsto_dist p r).prodMk_nhds h).eventually
      ((hs n).2.mem_nhds hw)).mono fun i hi => ⟨p i, fun k hk => b.antitone hk.le hi⟩
  obtain ⟨p,hp⟩ := U.saturation_nat c
  have t : Tendsto (fun i => ((S i).len.dist (p i) (r i), v i (p i))) U.f (𝓝 (0, z.2)) :=
    b.toHasBasis.tendsto_right_iff.mpr fun n _ => hp n
  rw [nhds_prod_eq] at t
  exact ⟨p, (Q.eq_iff.mpr t.fst).trans hr, t.snd⟩


variable (h : ∀ i, (S i).Height)

theorem IsHeightUL.lsc [U.CI] {Q : RankPP.UL U S T} {h : ∀ i, (S i).Height} {k : T.Height}
    (a : Q.IsHeightUL h k) : k.Lsc := by
  intro X x c hx
  have closed := isClosedMap_fst_of_compactSpace _
    ((Q.attainable_closed fun i (p : (S i).pred X) => h i p).inter
      (isClosed_Iic (a := c) |>.preimage continuous_snd))
  have nbhd := closed.isOpen_compl.mem_nhds (x := x) (by
    rintro ⟨⟨x',d⟩,⟨⟨p,hp,t⟩,hd⟩,e⟩
    have l := (a.le p t).trans (show d ≤ c from hd)
    exact hx.not_ge (by rw [← e, ← hp]; exact l))
  filter_upwards [nbhd] with y hy
  by_contra! l
  exact hy ⟨(y,k y), ⟨a.recover y, l⟩, rfl⟩


theorem exists_height [U.CI] : ∃ k, Q.IsHeightUL h k := by
  have m (X : C) (x : T.pred X) :
      ∃ c, IsLeast {d | ∃ p, Q.cls p = x ∧ Tendsto (fun i => h i (p i)) U.f (𝓝 d)} c := by
    have closed := (Q.attainable_closed fun i p => h i p).preimage
      (continuous_const (y := x) |>.prodMk continuous_id)
    obtain ⟨p,hp⟩ := Q.surj x
    exact closed.isCompact.exists_isLeast
      ⟨_, p, hp, U.tendsto_compact_limUnder (fun i => h i (p i))⟩
  choose v hv using m
  have le {X} (p : ∀ i, (S i).pred X) {d} (t : Tendsto (fun i => h i (p i)) U.f (𝓝 d)) :
      v X (Q.cls p) ≤ d :=
    (hv ..).2 ⟨p,rfl,t⟩
  -- Variant for two summands
  have pair {X Y} (p : ∀ i, (S i).pred X) (q : ∀ i, (S i).pred Y)
      {f : I → ℝ≥0∞} {c} (t : Tendsto f U.f (𝓝 c))
      (l : ∀ i, h i (p i) + h i (q i) ≤ f i) :
      v X (Q.cls p) + v Y (Q.cls q) ≤ c := by
    have tp := U.tendsto_compact_limUnder (fun i => h i (p i))
    have tq := U.tendsto_compact_limUnder (fun i => h i (q i))
    exact (add_le_add (le p tp) (le q tq)).trans
      (le_of_tendsto_of_tendsto (tp.add tq) t (.of_forall l))

  refine ⟨{ val := v _
            bot := ?_
            top := ?_
            graph := ?_
            add := ?_
            submod := ?_ }, ⟨fun p => le p, fun x => (hv _ x).1⟩⟩
  · intro X; rw [← Q.cls_bot]; exact nonpos_iff_eq_zero.mp (le _ (by simp))
  · intro X; rw [← Q.cls_top]; exact nonpos_iff_eq_zero.mp (le _ (by simp))
  · intro X Y f; rw [← Q.cls_graph]; exact nonpos_iff_eq_zero.mp (le _ (by simp))
  · intro X Y x y
    apply le_antisymm
    · obtain ⟨p,rfl,tp⟩ := (hv _ x).1
      obtain ⟨q,rfl,tq⟩ := (hv _ y).1
      rw [← Q.cls_prod]
      exact le _ (by simpa using tp.add tq)
    · obtain ⟨r,hr,t⟩ := (hv _ (T.prod x y)).1
      have l := pair _ _ t (fun i => (h i).grade_dom (r i))
      have dom : T.dom (T.prod x y) = x := by simp [pp_chase]; exact fun _ _ => ⟨0, by simp⟩
      have mul : T.mulVal (T.prod x y) = y := by simp [pp_chase]
      simpa [hr, dom, mul] using l
  · intro X x y
    obtain ⟨p,rfl,tp⟩ := (hv _ x).1
    obtain ⟨q,rfl,tq⟩ := (hv _ y).1
    rw [← Q.cls_sup, ← Q.cls_inf]
    exact pair _ _ (tp.add tq) (fun i => (h i).submod ..)

end OAI.NumberTheory.Langlands.RankUL
