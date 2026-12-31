module
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Breakwater
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.RaceAPI

/-!
# Annual league for a winter camp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

lemma head (d : Gap r n) (k) : ∀ᶠ i in H.st.U.f,
    Box H.st.F (H.st.K i) (step r n) ((g.port n).diff (g.midport d k) i) := by
  have b : Inside H.st ((g.port n).diff (g.midport d k)) g.Z := Port.diff_Z
  filter_upwards [b,(g.lo d k).width,g.patch.1.valid,g.patch.1.fits] with i j w v f
  refine ⟨j.trans v,f.mono j,?_,?_,?_⟩
  · rw [w]; exact (g.midport d k).supports.sub (g.port n).supports
  · rw [w]; exact sub_nonneg.mpr (z_min d)
  · intro c
    rw [Tokens.widthR,w]
    apply Rat.cast_le.mpr
    have e : r.center (n+1) - r.center n = fun _ => step r n := by
      ext i; exact sub_eq_iff_eq_add'.mpr (r.center_gap _ _ _).symm
    apply le_trans (sub_le_sub_right (z_max d c) _)
    change (A.extend (r.center _) - A.extend (r.center _)) c ≤ _
    rw [← map_sub,e,Face.extend_apply]
    split
    · exact le_rfl
    · exact (step_pos _ _).le

/-- Tip when at the n-th port, before any trial. -/
def SetOff (n) (x : Post M) :=
  ∃ h, Cargo H.st x h (g.port n).debt 0 ∧ Inside H.st h (cup g.G (g.T n))

variable {μ : Stamp M}

lemma eligible (f : μ.Final H.st) {x} (a : g.SetOff n x) :
    ∃ M : ℝ, ∀ R, M ≤ R → ∀ d : Gap r n, ∀ k,
      ∀ᶠ i in H.st.U.f, weight _ x i ≤ R ∧
        ∀ j, (g.buoy μ d k i).Eligible H.st.F (H.st.K i) R ((x i).term j).g := by
  obtain ⟨h,a,b⟩ := a
  obtain ⟨A,u⟩ := a.boxes
  obtain ⟨B,y⟩ := a.wt
  refine ⟨max B (A + step r n),fun R r d k => ?_⟩
  let p := g.port n
  let w := g.midport d k
  have t := a.patch.pair (g.patch.mono (Port.diff_Z (p:=p) (w:=w)))
  have h₁ : Apart H.st (cup g.G (g.T n)) (p.diff w) := Port.apart (p:=p)
  have h₂ : Apart H.st (cup g.G w.P) (g.tailpiece d k) := Port.apart
  filter_upwards [u,y,b,h₁,h₂,f.2 _ t.1 t.2,g.head d k,
    (g.lo d k).degree,(g.draw d k).ok] with i u y b s t o hd eq tr
  obtain ⟨rb,ra⟩ := max_le_iff.mp r
  refine ⟨y.trans rb,fun j => ?_⟩
  obtain ⟨Y,y,e,a⟩ := u j
  have dj := s.mono_left (y.trans b)
  have sm : Y ∪ p.diff w i ⊆ cup g.G w.P i := Finset.union_subset
    ((y.trans b).trans (Finset.union_subset_union le_rfl tr.bot))
    (Finset.sdiff_subset.trans Finset.subset_union_right)
  refine ⟨_,(a.union hd dj).mono ra,Finset.disjoint_union_right.mpr
    ⟨t.mono_left sm,o.disjoint.mono_left (Finset.union_subset_union y le_rfl)⟩,
    tr.before.mono sm le_rfl,?_⟩
  change _ + (-w.debt i) = _
  rw [← e,← eq,deg_union dj]
  abel

structure Terminal (H : Hedge M) where
  stamp : Stamp M
  final : stamp.Final H.st
  even : Even H.st stamp

variable (t : Terminal H) (l : g.Later)

/-- Index: Tick endpoint, or trial (bank size, position) within tick. -/
abbrev Stops (r : Run A q) :=
  Σ n, Option (Gap r n × (Σ k, Fin k))

abbrev seat (n) := (g.port (n+1)).land t.final t.even

def pier : Stops r → g.Port
  | ⟨n,none⟩ => g.port (n+1)
  | ⟨_,some (d,⟨k,_⟩)⟩ => g.midport d k

def showUp : ∀ i, (g.pier i).Visit
  | ⟨n,none⟩ => g.seat t n
  | ⟨_,some (d,⟨_,j⟩)⟩ => g.pass d j l

variable (a : Album H.st.U v)

def Tickets : Prop := ∀ i, a.Staked (g.showUp t l i).query

variable {g t l a}

lemma cell_neg (d : Gap r n) {k : ℕ} (j : Fin k) (i : I) :
    slot M (g.chip d j) i =
      Pkt.atom (-(-deg ((g.chip d j).w i))) (tUnit _) := by
  rw [neg_neg]
  rfl

lemma Tickets.slip (h : g.Tickets t l a) (d : Gap r n) {k} (j : Fin k) :
    a.Staked (g.pass d j l).query :=
  h ⟨n,some (d,⟨k,j⟩)⟩

lemma Tickets.seat (h : g.Tickets t l a) (n) :
    a.Staked (g.seat t n).query :=
  h ⟨n,none⟩

lemma Tickets.free (h : g.Tickets t l a) {x} (e : g.Cell n x) :
    a.Free (slot M x) := by
  obtain ⟨d,k,j,rfl⟩ := e
  exact (h.slip d j).funded.mono fun i f => ⟨_,f (),cell_neg d j i⟩

open Matches

/-- League guarantee. -/
lemma Tickets.league [Console.RaceLaw] (h : g.Tickets t l a) (b : Bright H.st v)
    {stock tips : Post M → Prop}
    (start : ∀ x, tips x → g.SetOff n x)
    (can : ∀ x, g.Cell n x → stock (slot M x)) :
    League H.st.U (a.base (g.seat t n).query) (a.reps stock) (a.reps tips) := by
  apply Console.Racetrack.league (F:=H.st.F) (K:=H.st.K) (s:=H.st.s) (m:=t.stamp.mark)
    (z:=(g.seat t n).bill) (σ:=t.stamp.aux)
  refine ⟨g.face,.of_forall (fun i => ⟨b.live i,(b.bal i).spread,(b.bal i).supply⟩),
    b.positive,(h.seat n).funded.mono (fun i f => ⟨f (),t.even i⟩),?_⟩
  intro D e
  choose x tipsX hx using fun X : D => e X X.property
  choose m hm using fun X => g.eligible t.final (start (x X) (tipsX X))
  obtain ⟨R,c⟩ := Set.finite_range m |>.bddAbove
  refine ⟨R,fun α ha => ?_⟩
  obtain ⟨d,y⟩ := gap r n ha
  refine ⟨d.val,by exact_mod_cast d.property.1,fun k _ =>
    ⟨_,g.goodBuoy _ d k l t.final t.even y,?_,?_,?_⟩⟩
  · intro X e
    let i : D := ⟨X,e⟩
    filter_upwards [hm i R (c ⟨i,rfl⟩) d k] with j u
    exact ⟨_,congrFun (hx i) j,u⟩
  · intro j
    refine ⟨_,can _ ⟨d,k,j,rfl⟩,funext fun i => ?_⟩
    exact congrArg (a.s i).j (cell_neg d j i)
  · intro j
    exact ⟨_,h.slip d j,.of_forall (g.pass d j l).even⟩

end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
