module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runoff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack

/-!
Rain goes down Trim.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Filter
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartDimAPI R.k] [CourtyardAPI R.k] [S.Tidy] [S.River]

class Hall : Prop where
  hall_PQP (m : ℕ) : PerfectQP (S.trim m)
export Hall (hall_PQP)

variable [S.Hall] {t : ℕ} [NeZero t]
variable {v : Set (S.atlas t).Pt} (hv : IsClosed v) (sv : (S.gd t).Stable v)

include hv sv

lemma rain_trim {a : ℤ} (d : bound v (S.overhead t + a))
    {m l : ℕ} (g : (t : ℕ∞) ≤ m) (h : S.Fits m l) :
    ∃ u, IsClosed u ∧ (S.street m).Stable u ∧
      bound u (R.jetDimens m + a) ∧
      ptMap (S.forget (g.trans h.le)) ⁻¹' v = ptMap (S.bridge h) ⁻¹' u := by
  have : NeZero l := ⟨by exact_mod_cast (h.pos.trans_le h.le).ne'⟩
  let f := S.forget (g.trans h.le)
  have e : S.forget h.le ≫ S.forget g = f := Space.hom_ext (fun _ x => forget_forget x h.le g)
  have ok : (S.curb h).Stable (ptMap f ⁻¹' v) := by
    rw [← e]
    exact sv.preimage ((S.key h).trans (S.forgetMap g))
  have b := River.bridge h
  obtain ⟨u,hc,hs,w⟩ := b.closed_rain (hv.preimage (continuous_ptMap _)) ok
  refine ⟨u,hc,hs,((b.bound_preimage (hall_PQP (S:=S) _).charted (m:=S.overhead l + a)
    (by omega))).mp ?_,w⟩
  rw [← w]
  exact ((River.forget _).bound_preimage (S.atlas_pqp _).charted (by omega)).mpr d

variable [OrbitLow R.p R.k R.n R.E] [SceneAPI R.k]

lemma rain_lower (ne : v.Nonempty) : ¬ bound v (S.overhead t - 1) := by
  intro d
  obtain ⟨m,L,g⟩ := (S.wellVisited_eventually.and (eventually_ge_atTop t)).exists
  obtain ⟨l,h⟩ : ∃ l : ℕ, S.Fits m l := by
    exact ⟨m + S.buffer, by exact_mod_cast (NeZero.pos t).trans_le g, by simp [throttle]⟩
  have : NeZero l := ⟨by exact_mod_cast (h.pos.trans_le h.le).ne'⟩
  have e : (t : ℕ∞) ≤ m := by exact_mod_cast g
  obtain ⟨u,hc,hs,du,w⟩ := S.rain_trim hv sv (a := -1) d e h
  have un : u.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,rfl⟩ := (River.forget (S:=S) (e.trans h.le)).surj x
    have : y ∈ _ := (Set.ext_iff.mp w y).mp hx
    exact ⟨_, this⟩
  have hp := hall_PQP (S:=S) m
  have := Showroom.scene hp
  obtain ⟨x,hx⟩ := AG.SceneAPI.enough (AG.Scene.of_closed hc) un
  have r := (S.ticket_lower L hp hc hs x hx).trans (du.dimSet_le hp.charted)
  generalize R.jetDimens m = n at r
  cases n with
  | zero => rw [dimBound_neg (by simp)] at r; simp at r
  | succ k =>
    rw [show (k.succ : ℤ) + -1 = k by omega,dimBound_natCast,Nat.cast_le] at r
    omega

omit [OrbitLow R.p R.k R.n R.E] in
lemma rain_gap (d : bound v (S.overhead t + 1))
    {m l : ℕ} (L : S.wellVisited m) (g : (t : ℕ∞) ≤ m) (h : S.Fits m l)
    (y : (S.atlas l).BasePts)
    (hy : ptMap (S.forget (g.trans h.le)) (ratPt y) ∈ v) (i : R.I) :
    ratPt (((S.bridge h).app y).val.1.1 i) ∈ uAtlas.basic R.p R.k R.σ (S.profile i).word m := by
  obtain ⟨u,hc,hs,du,w⟩ := S.rain_trim hv sv d g h
  have hp := hall_PQP (S:=S) m
  refine S.ticket_gap L hp hc hs ((S.bridge h).app y) ?_ ?_ i
  · rw [← ptMap_ratPt]
    exact (Set.ext_iff.mp w _).mp hy
  · rw [← dimBound_natCast]
    simpa using du.dimSet_le hp.charted

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
