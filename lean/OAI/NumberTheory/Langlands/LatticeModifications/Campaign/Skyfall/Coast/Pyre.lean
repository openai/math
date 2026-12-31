module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall.DeepPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Kindle

/-!
# A flame after escape

The diagonal probe in DeepPlate burns a tracer on a fixed spirit.
Here time no longer costs an intercept: a dispatch can extrapolate
at any slope a bit more generous than promised. Passages to
positive-price zones, on the other hand, demand an intercept.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots} {L : Lens C}
  {β : I → ℝ} {ω : Arrays S a.slots} {H : ℝ} {s : Skyfall r U a ω β H}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Skyfall.Coast

variable {b} (z : s.Coast w hv L b)

def flux : Flux w.scene C where
  rep i := (w.scene i).rep C
  u := z.u
  trace := {x | C.morale x = C.morale z.x}

def label (i : I) : (l.setting B).D := w.label hv i (z.site i)

lemma following :
    ∃ α : (l.setting B).plaques.Stone, Following (ordinary l B).Bounded U.ultra z.label α :=
  (ordinaryLateral C).following z.label (l.setting B).plaques z.m <|
    (z.sample 0 1 one_pos).mono fun _ p => ⟨trivial,fun j => (p.allows.tier (hv.index j)).label⟩

lemma stings [MatchAPI] {A c₀} (α : (l.setting B).plaques.Stone)
    (big : 0 < A) (room : z.K + 2 < A)
    (t : Trained r a U P w hv L) (steady : L.Steady c₀)
    (conn : CurvePath (R := l.roster B) l.field) :
    z.flux.Stings U L (fun _ _ => A) (fun _ _ => 0) α 1 where
  close := t.close_rep
  ripples := by
    obtain ⟨K,hK⟩ := steady.bounded
    refine ⟨-K,ripple_of_print t.harbor t.close (tracer_morale conn ..) ?_ ?_⟩
    · exact fun n ε he => (z.sample n ε he).mono fun _ h => h.prints
    · intro n
      filter_upwards [z.sample n 1 one_pos] with i h x hx y hy eq
      have le := h.floor y hy (eq.trans hx)
      unfold bill at le
      change -K ≤ z.u i y
      linarith only [le,abs_le.mp (hK ((w.scene i).rep C y))]
  floor x hx ε he := by
    obtain ⟨n,bdd⟩ := (Stock.bounded_cross w x one_pos).exists
    refine ⟨1,?_⟩
    filter_upwards [z.sample n 1 one_pos] with i h y hy
    rw [max_self]
    exact add_nonneg
      (h.floor y (bdd i y hy) (((CrossNear.morale hy one_pos).symm).trans hx)) he.le
  low := by
    obtain ⟨q,qp,le,vg⟩ := small_vg l 1 one_pos
    refine ⟨z.x,rfl,q,qp,vg,2,one_lt_two,?_⟩
    filter_upwards [z.sample 0 1 one_pos] with i h
    obtain ⟨y,hy,low⟩ := h.low
    exact ⟨y, CrossNear.mono hy (Shape.Depths.const_mono le), big,
      low.trans_lt (lt_sub_iff_add_lt.mpr room)⟩

variable {m : Bill C.Strings (l.setting B).D (Poster l B)}
  {M : Layout l y a.slots} {R d g : ℝ} {k : (l.roster B).JAll}

/-- The outer response clause of `Dispatch.beam`, here purely as
an upper price exhibited at variable depth. -/
def Smoke (x : C.Strings) (g : ℝ) :=
  ∃ H T, ∀ᶠ i in U.f, ∀ y ∈ C.crossBall (w.scene i) x H, ∀ r ≥ H,
    ∃ v ∈ (w.scene i).ball y r, z.u i v < T + g*r

lemma margin (h : g * R < d - b) : ∃ q < d, ∃ ε > 0, b + ε + g*R < q := by
  obtain ⟨q,hq,lt⟩ := exists_between (show b + g*R < d by linarith)
  obtain ⟨ε,hε,l⟩ := exists_between (show 0 < q - (b + g*R) by linarith)
  exact ⟨q,lt,ε,hε,by linarith⟩

lemma skyhigh (hw : Tendsto β U.f atTop) {q ε} (h : b + ε + g*R < q) (T C K : ℝ) :
    ∀ᶠ i in U.f, β i * (b+ε) + ((T + g*(β i * R + C)) + K) < β i * q := by
  have pos := sub_pos.mpr h
  filter_upwards [(hw.atTop_mul_const pos).eventually (eventually_gt_atTop (T + g*C + K))]
    with i hi
  change _ < β i * _ at hi
  linarith

lemma blocks (hw : Tendsto β U.f atTop)
    (t : Trained r a U P w hv L) {c₀} (steady : L.Steady c₀)
    (rp : 0 < R)
    (hon : (ordinary l B).Honest m.toPacket)
    (ready : ∀ᶠ i in U.f, M.Ready (r.v i))
    (pay : s.High (w.cashZone hv M m β R) d)
    {γ} (walk : Passage U.ultra z.label m k γ)
    (slope : g * R < d - b) :
    ¬ z.Smoke (k • m.x) g := by
  obtain ⟨x,cross,stamp⟩ := receipt (ordinaryLateral C) (softView t.sees)
    t.close ready hon rp pay (Eventually.of_forall fun _ => trivial) walk
  obtain ⟨K,hK⟩ := steady.bounded
  obtain ⟨q,qd,ε,he,hq⟩ := margin slope
  rintro ⟨H,T,fog⟩
  obtain ⟨n,bdd⟩ := (Stock.bounded_cross w (k • m.x) one_pos).exists
  have hi : ∀ᶠ i in U.f, max H 1 ≤ β i * R + M.gap := by
    filter_upwards [(hw.atTop_mul_const rp).eventually
      (eventually_ge_atTop (max H 1 - M.gap))] with i h
    exact sub_le_iff_le_add.mp h
  refine eventually_const.mp (?_ : ∀ᶠ _ in U.f, False)
  filter_upwards [fog,hi,cross H,cross 1,z.sample n ε he,t.complete,stamp q qd,
    skyhigh hw hq T M.gap K] with i h high cH c1 a complete stamp up
  obtain ⟨y,hy,low⟩ := h _ cH _ ((le_max_left ..).trans high)
  have near : (w.scene i).Near _ _ _ := hy
  have cy := c1.trans (near.crossNear.mono
    (Shape.Depths.const_mono ((le_max_right ..).trans high)))
  have bill := a.price y (bdd i y cy)
  have v : β i * q ≤ s.rain i (w.put hv (z.site i) y) := by
    apply stamp
    · simpa only [Venue.Pose.Inside, Watcher.put, Viewlet.Sees.offset_repose] using a.allows.inside
    · rw [w.label_put]
      rfl
    · rw [w.strings_put hv complete]
      exact near
  exact up.not_ge <| v.trans <| bill.trans <| by
    exact add_le_add (le_refl _) (add_le_add low.le
      ((le_abs_self _).trans (hK _)))

end Skyfall.Coast
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
