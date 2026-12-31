module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Menu

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
Extra rate for an arbitrary specified horizontal price aperture.
-/

namespace Wall.Ordnance

open Lab Filter Plaques
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {y : σ → ℝ} {t : RateTag} {r : ℝ}

def Meter.CapAt {q : Counter S σ} (u : Meter q)
    (y : σ → ℝ) (t : RateTag) (r N : ℝ) :=
  ∀ s, q.dir.Cheap s t r (q.dir.old.vec y) → ‖u.eval s‖ ≤ N

lemma Leaf.report_le_at {l : A.Leaf σ} (u : l.book.Unique)
    (cheap : l.val.q.dir.Cheap l.script t r (l.val.q.dir.old.vec y))
    {C} (s : b.Spot) (i : l.Home b s.active) (h : s.meter.CapAt y t r C) :
    ‖l.report s‖ ≤ C := by
  rw [report_eq u s i]
  apply h
  have e := cheap.pass_old i.leg.pass
  have k : rx (Chord.refl A σ).width y = y := Counter.Map.wd_id (P := l.val.q) y
  simp [k] at e
  exact e

namespace Offer

def Credit {b : A.ChartBook σ} (y) (t) (r K : ℝ) (L : Ticket b) :=
  Buffer (fun s => s.meter.CapAt y t r) K L

variable {w : A.Offer σ} (v : w.Valid b) (g : b.Scaffold)
include v g

lemma Valid.credit (h : AfterFine A.D w.CanTest) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y t r}, w.q.dir.Cheap w.script t r (w.q.dir.old.vec y) →
      Credit y t r K (w.fare b) := by
  have := h.valid
  obtain ⟨K,k,u⟩ := part_receipt b.season R.Haar v.co v.patrol v.coloring (stretch h)
  obtain ⟨L,p,j⟩ := u _ (v.part_add g)
  refine ⟨K*w.sectors.card, by positivity, ?_⟩
  intro y t r cheap
  have bd : A.D.plaques.PartBound w.U w.O b.season
      (fun s N => ∃ C, s.meter.CapAt y t r C ∧ N = w.sectors.card * C) w.pad := by
    intro c hc
    have e : ∀ᶠ s in b.season, ∀ δ ∈ w.sectors, Nonempty ((w.leaf δ c).Home b s.active) :=
      (eventually_all_finset ..).mpr fun δ _ =>
        (ChartBook.high.eventually (v.docks g δ hc)).mono fun s i => i s.active
    filter_upwards [e] with s i
    rintro _ ⟨C,a,rfl⟩
    simpa [pad] using (norm_sum_le_of_le _ (fun δ hδ =>
      Leaf.report_le_at (v.unique δ hc) cheap s (i δ hδ).some a))
  rw [Prints.fare_eq h p]
  intro s hs e
  filter_upwards [j _ bd s hs e] with i f
  obtain ⟨m,n,d⟩ := f
  exact ⟨m,fun _ a => by rw [mul_assoc]; exact n _ ⟨_,a,rfl⟩,d⟩

lemma Credit.menu {K} (e : AfterFine A.D w.CanTest)
    (h : Credit y t r K (w.fare b)) {P s k}
    (m : w.Menu P s k) (c) :
    ∀ᶠ X : A.Rig in atTop, ∀ ⦃a : b.shelf.Active X⦄ (u : w.House P s k b a)
      (j : Meter (b.q X)) (M), j.CapAt y t r M →
        ‖plate u c j.eval‖ ≤ K*M*‖P.step c‖ := by
  filter_upwards [(ChartBook.in_season _).mp
    (Buffer.bound h _ (m.printed_germ v g e c))] with X hi
  intro a u j M q
  rw [← m.see v u]
  exact hi a j M q

end Offer
end Wall.Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications
