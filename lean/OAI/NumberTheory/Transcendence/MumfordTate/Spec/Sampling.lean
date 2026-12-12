module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanFixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.General
import OAI.NumberTheory.Transcendence.Curves.Integrals.PathDeriv

/-!
# Getting tracking from samples of routes

Either dense endpoints (all routes there), or a single route over
a very general point, suffice to make Hodge vectors persistent with
finite loop orbit.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix Filter Topology

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}


private lemma pure_zero (s : PureFor X 0 B) (b : Route a) {v} (hv : IsRationalPoint ℚ v) :
    Holds X b v ↔ v ∈ X.F (.hod _ b.2) 0 := by
  rw [holds_iff, and_iff_right hv]
  exact (s.still b.2).fixed hv


variable {S : Set (DOpen f)}

/-- Routes ending in a specified set. -/
def atEnd (a : DOpen f) (S : Set (DOpen f)) : Set (Route a) :=
  {b | b.1 ∈ S}

private lemma PureFor.dense (s : PureFor X w B) (hd : Dense S) (ha : a ∈ S) :
    Covers X (atEnd a S) := by
  intro v hv
  by_cases hz : v = 0
  · exact hz.symm ▸ Tracks.zero X
  have hh := hv (rootRoute a) ha
  cases hh.weight s hz
  have hr := (holds_iff.mp hh).1
  apply s.tracks
  rintro ⟨x, γ⟩
  rw [pure_zero s _ hr]
  apply ((s.still γ).mem_F_iff 0 v).mpr
  intro u hu

  have := (dOpen (f := f)).locallyPathConnectedSpace
  obtain ⟨F,U,hU,hF,hq⟩ := s.horizontal x γ
  have hc : Continues (fun _ q => (frame X q).F id) γ (fun y => F y.val) :=
    ⟨U,hU, fun _ _ hz => hq _ _ (Set.range_subset_iff.mpr hz)⟩
  rw [← hc.self] at hu
  obtain ⟨g,hg,rfl,-⟩ := hF.lift _ _ hu
  have ct : ContinuousAt (fun y : DOpen f => g y.val ⬝ᵥ B *ᵥ v) x :=
    (show Continuous (fun u => u ⬝ᵥ B *ᵥ v) by fun_prop).continuousAt.comp
      (hg.hol.continuousAt.comp continuous_subtype_val.continuousAt)
  by_contra hn
  obtain ⟨y, ⟨⟨ne, hy⟩, δ, hδ⟩, hyS⟩ := mem_closure_iff_nhds.mp (hd x) _
    (((ct.eventually_ne hn).and (continuous_subtype_val.continuousAt.eventually hg.mem)).and
      hc.exists_eventually)
  have m := (pure_zero s ⟨_, γ.trans δ⟩ hr).mp (hv _ hyS)
  exact ne (((s.still _).mem_F_iff 0 v).mp m _ (hδ.self ▸ hy))

lemma Mosaic.dense (s : Mosaic X) (hd : Dense S) (ha : a ∈ S) :
    Covers X (atEnd a S) := by
  induction s with
  | pure h => exact h.elim (fun _ h => h.dense hd ha)
  | sum _ _ h k => exact h.sum k
  | empty => exact .empty
  | iso _ g h => exact h.iso g


variable (c : GlobalCDK) (hV : LoopLaw V)
include c hV


private lemma PureFor.single (s : PureFor X w B) :
    Most (fun z => ∀ b : Route a, b.1.val = z → Covers X {b}) := by
  by_cases h : w = 0
  swap
  · refine Most.of_all fun _ b _ v hv => ?_
    rw [show v = 0 from by_contra fun hn => h ((hv b rfl).weight s hn)]
    exact Tracks.zero X
  subst w
  obtain ⟨Z,hZ⟩ := s.obs hV
  obtain ⟨p,hp,h⟩ := c f Z
  refine (Most.all fun i => Most.eval_ne (hp i)).mono ?_
  rintro _ he b rfl v hv
  have hh := hv b rfl
  have hr := (holds_iff.mp hh).1
  have k := h b.1 he b.2 v hh.coords (by rw [hZ]; exact (pure_zero s b hr).mp hh)
  exact s.tracks fun d => (pure_zero s d hr).mpr (by simpa [hZ] using k d.1 d.2)


lemma Mosaic.single (s : Mosaic X) :
    Most (fun z => ∀ b : Route a, b.1.val = z → Covers X {b}) := by
  induction s with
  | pure h => exact h.elim (fun _ h => h.single c hV)
  | sum _ _ h k => exact (h.and k).mono fun _ h b hb => (h.1 b hb).sum (h.2 b hb)
  | empty => exact Most.of_all fun _ _ _ => .empty
  | iso _ g h => exact h.mono fun _ h b hb => (h b hb).iso g

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
