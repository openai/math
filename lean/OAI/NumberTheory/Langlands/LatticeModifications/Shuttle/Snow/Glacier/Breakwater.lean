module
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Slipway

/-!
# Intervals between winter ports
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

namespace Port

variable {g}

def diff (p w : g.Port) (i : I) := w.P i \ p.P i

def LE (p w : g.Port) :=
  Inside H.st p.P w.P

variable {p w : g.Port}

lemma diff_Z : Inside H.st (p.diff w) g.Z :=
  Inside.trans (.of_forall fun _ => Finset.sdiff_subset) w.incl

lemma LE.width (e : p.LE w) :
    ∀ᶠ i in H.st.U.f, (p.diff w i).width = w.span - p.span := by
  filter_upwards [e,p.width,w.width] with i h x y
  exact (Tokens.width_sdiff h).trans (congrArg₂ (·-·) y x)

lemma apart : Apart H.st (cup g.G p.P) (p.diff w) :=
  .pair (Apart.weaken (g.sched.before.mono fun _ h => h.disjoint) diff_Z)
    (.of_forall fun _ => Finset.disjoint_sdiff)

lemma LE.degree (e : p.LE w) :
    ∀ᶠ i in H.st.U.f, w.debt i + deg (p.diff w i) = p.debt i := by
  filter_upwards [e,w.incl] with i h f
  have a := strip f
  have b := strip (h.trans f)
  rw [← strip h, ← add_assoc] at a
  exact add_right_cancel (a.trans b.symm)

end Port

variable (μ : Stamp M) (d : Gap r n) (k : ℕ)

lemma lo : (g.port n).LE (g.midport d k) :=
  (g.draw d k).ok.mono fun _ p => p.bot

lemma hi : (g.midport d k).LE (g.port (n+1)) :=
  (g.draw d k).ok.mono fun _ p => p.top

abbrev tailpiece := (g.midport d k).diff (g.port (n+1))

/-- Trial at the final seat (port n+1). -/
def buoy (i : I) : Console.Trial k where
  C := g.tailpiece d k i ∪ μ.text i
  template := (g.draw d k).template i
  t := -(g.midport d k).debt i
  v j := -deg ((g.chip d j).w i)

lemma behind (h : g.Later) :
    ∀ᶠ i in H.st.U.f, ∀ j : Fin k, (g.buoy μ d k i).t + deg ((g.buoy μ d k i).bank.word j)
      = (g.buoy μ d k i).v j :=
  eventually_all.mpr fun j => (g.pass d j h).total.mono fun i p => by
    change - (g.midport d k).debt i + dues (g.pass d j h).stamp.text i = (g.pass d j h).bill i
    rw [← p,Pi.add_apply, neg_add_cancel_left]

lemma tiny {a : ℝ} (e : (d.val : ℝ) ≤ a) :
    ∀ᶠ i in H.st.U.f, Box H.st.F (H.st.K i) a (g.tailpiece d k i) := by
  have b : Inside H.st (g.tailpiece d k) g.Z := Port.diff_Z
  filter_upwards [b, (g.hi d k).width,g.patch.1.valid,g.patch.1.fits] with i j w v f
  refine ⟨j.trans v,f.mono j,?_,?_,?_⟩
  · rw [w]; exact (g.port (n+1)).supports.sub (g.midport d k).supports
  · rw [w]; exact sub_nonneg.mpr (z_max d)
  · intro c
    rw [Tokens.widthR,w]
    exact (Rat.cast_le.mpr (z_gap_le d c)).trans e

lemma goodBuoy (h : g.Later) (f : μ.Final H.st) (even : Even H.st μ)
    {a : ℝ} (e : (d.val : ℝ) ≤ a) :
    ∀ᶠ i in H.st.U.f,
      (g.buoy μ d k i).Good H.st.F (H.st.K i) (μ.mark i)
        (((g.port (n+1)).land f even).bill i) a d.val := by
  have l := g.patch.mono (show Inside H.st (g.tailpiece d k) g.Z from Port.diff_Z)
  filter_upwards [g.behind μ d k h,f.2 _ l.1 l.2,g.tiny d k e,(g.draw d k).ok,
    f.1.mark,f.1.allowed.valid,(g.hi d k).width,(g.hi d k).degree] with
    i be b t p m v w q
  have bank : (g.bank d k i).union ⊆ g.tailpiece d k i :=
    fun _ j => Finset.mem_sdiff.mpr ⟨p.bank j,fun x =>
      Finset.disjoint_right.mp p.before.disjoint j (Finset.subset_union_right x)⟩
  refine ⟨Young.test t le_rfl m.1 v b,p.plain.union (Marker.plain _),
    margin d g.sub g.slots ?_,⟨p.stamp.1.trans (g.slots.trans m.1.1.symm),
      bank.trans Finset.subset_union_left,b.mono bank le_rfl⟩,?_,be⟩
  · exact (Tokens.width_union b.disjoint).trans (by rw [Stamp.text,Marker.width,add_zero]; exact w)
  · change -(g.midport d k).debt i + deg (g.tailpiece d k i ∪ μ.text i)
      = deg (μ.text i) - (g.port (n+1)).debt i
    rw [deg_union b.disjoint, ← q]
    abel

end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
