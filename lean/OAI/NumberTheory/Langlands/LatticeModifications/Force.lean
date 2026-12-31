module

public import OAI.NumberTheory.Langlands.LatticeModifications.Torque
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Typhoon
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Standing
import OAI.NumberTheory.Langlands.Tiling

/-!
# Torque from finite-width ingredients

This file proves the ordinary CM forcing criterion, given whirl
(geometric escape), sweep, contact, and invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {n : l.Nest}

def Outpost.Tropic (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y}
    (r : Station I l y) {A : Badges}, r.Valid U A →
    let c := r.capsule (fun _ => o.vox) B.gears ⊤ A
    r.Gales U A ⊤ c ∧ r.Gentle U A c ∧
      ∀ᶠ i in U.f, ∀ b j, c.cut i (b.remark j) = c.cut i b

namespace Mission.Run

variable {U : UFrame I} {r : Run T o l (fun _ => n.shape)}

lemma stemCut_eq (h : n.Ready) (t : Terrain l (fun _ => n.shape)) z (A : Badges) s (u : r.Log) :
    r.stemCut h (fun i => A.withZoom (z i)) s u =
      (r.cap t z A).cut u (n.cm h _ A.slots (s u.1)) := by
  unfold stemCut
  rw [Badges.forget_withZoom]
  rfl

end Mission.Run

omit [GenericKit] [VelocityKit] in
private lemma admiss {z} {A : Badges} {o : Badge → Offset S.n F}
    (h : ∀ f ∈ A, o f ∈ S.chart.cube (f.chip.side ((Terrain.lens z).micro f))) :
    (A.withZoom z).Admissible S o := by
  rintro ⟨i,j⟩ e
  obtain ⟨hi,rfl⟩ := Badges.mem_withZoom.mp e
  exact h i hi

omit [GenericKit] [VelocityKit] in
private lemma cubes {U : UFrame I} {A : Badges} {z} (e : Terrain.On U A.face A z)
    (ok : S.OkLie) :
    ∀ᶠ i in U.f, ∀ f ∈ A,
      IsCompact (S.chart.cube (f.chip.side ((Terrain.lens (z i)).micro f))) := by
  refine (eventually_all_finset _).mpr fun f hf => ?_
  exact (tendsto_nhds_of_tendsto_nhdsWithin
    ((e.flight.big f hf).side_small f.chip)).eventually ok.chart_ok.toLocal.compact_cube

set_option maxHeartbeats 600000 in
lemma Outpost.Tropic.torque [HaveLocale] (ready : o.Tropic l) (ok : S.OkLie)
    (esc : l.Whirling) : o.Torque l := by
  intro I T n h U r t A z j cl e slots halo late P dep q read
  apply (r.holds_iff U t z A q).mpr
  intro a ε he
  by_contra bad
  rw [← Ultrafilter.eventually_not] at bad
  let α : ℝ := min (ε / 2) (1/4)
  have ha : α ∈ Set.Ioc 0 (1/4) := ⟨by unfold α; positivity,min_le_right ..⟩
  have le : 2 * α ≤ ε := (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (min_le_left ..)
  let c := r.cap t z A
  let rr := r.land t z
  have fail : ∀ᶠ u in (r.during U).f, ∃ b, rr.Allows A a u b ∧
      2 * α * c.mass u < gap (c.cut u b) (q u) := by
    filter_upwards [bad] with u bad
    unfold Ordinary.Pass at bad
    push Not at bad
    obtain ⟨_,⟨b,hb,rfl⟩,g⟩ := bad
    exact ⟨b,hb,lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (c.mass_pos u).le) g⟩
  have valid : rr.Valid (r.during U) A := cl.valid ⟨e.face,e.flight.reindex (r.down U)⟩
  let k : A.slots := ⟨j,by simp [slots]⟩
  have solo : ∀ i : A.slots, i = k := by
    rintro ⟨i,hi⟩
    have : i = j := by simpa [slots] using hi
    subst i; rfl
  obtain ⟨climate,gentle,inv⟩ := ready rr valid
  have whirl := esc _ h _ (valid.legal _ k.property).openQuake halo (rr.votes A ⊤) k solo a (1/16)
    (by constructor <;> norm_num)
  have tags : ∀ᶠ i in U.f, ∀ d, ∀ᶠ v in (r i).U.f,
      TagSynch d (t.venue.tag k) ((rr.v ⟨i,v⟩).tag k) := by
    refine late.mono fun i hi d => Eventually.mono ?_ (fun v h' => TagSynch.symm h')
    exact eventually_all.mpr fun _ => hi k k.property _ d
  obtain ⟨K,L,hK,hL,s,hi,low⟩ := Station.typhoon h
    (U := U) (V := fun i => (r i).U) (lens := fun i => Terrain.lens (z i)) (c := c)
    (r := rr) (fun _ => rfl) (cubes e ok) dep gentle climate inv solo tags q whirl ha fail
  obtain ⟨u,low,le⟩ := (low.and (read K L hK hL s
    (hi.mono fun i g => ⟨g.1,admiss g.2.2,g.2.1⟩) (α / 9) (by have := ha.1; positivity))).exists
  rw [Mission.Run.stemCut_eq h t] at le
  have mx : α/9 * c.mass u < α/8 * c.mass u :=
    mul_lt_mul_of_pos_right (by linarith only [ha.1]) (c.mass_pos _)
  apply (mx.trans_le low).not_ge
  exact le.trans_eq (congrArg (α / 9 * ·) (Terrain.prize_mass o r.site t (r.zoom z) A u).symm)

end OAI.NumberTheory.Langlands.LatticeModifications
