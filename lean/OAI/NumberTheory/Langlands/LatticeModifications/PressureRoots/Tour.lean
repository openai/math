module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Relatively compact parameters for positive words

`Run.Tour`: microscopic parameters such that in every cluster
we can form a positive limit word (colors still in strict chambers;
tags still distinct in exchanges).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {w : Word l}

structure Shift (w : Word l) where
  s : Schedule S.clock
  v : Venue l w.shape
  strict : s.Strict p (fun z => (w.shape z).order) w.a
  gallery : ∀ z ∈ w.a.slots, Gallery (v.quake z)

def Shift.word (d : Shift w) : Word l := {
  w with
  s := d.s
  v := d.v
  strict := d.strict
  gallery := d.gallery
}

namespace Run

variable (r : Run I w)

def atShift (d : Shift w) : Run I d.word := ⟨r.m, r.s, r.v⟩

def Tour (q : Filter I) : Prop :=
  ∀ U : UFrame I, U.f ≤ q → ∃ d, (r.atShift d).Valid U.f

/-- Wage expression at the current index. -/
def rate (i) :=
  (r.s i).sigma w.a *
    ∏ j ∈ w.a.slots,
      S.clock.lenRR 0 (∑ b ∈ w.a.atSlot j,
        (w.x b).width • S.clock.len ((r.s i).color b.col))

variable {r} {q : Filter I}

lemma Valid.tour (h : r.Valid q) : r.Tour q := fun _ le =>
  ⟨⟨w.s,w.v,w.strict,w.gallery⟩,h.mono le⟩

lemma Valid.sigma (h : r.Valid q) :
    Tendsto (fun i => (r.s i).sigma w.a) q (𝓝 (w.s.sigma w.a)) := by
  refine (tendsto_finsetSum _ h.score).neg.rexp.div ?_ (w.s.vol_pos w.a).ne'
  refine tendsto_finsetProd _ fun j hj => tendsto_finsetProd _ fun k _ => ?_
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  exact (tendsto_pi_nhds.mp (h.reference b hb) k).rexp.pow _

lemma Valid.rate (h : r.Valid q) :
    Tendsto r.rate q (𝓝 w.volume) := by
  simp only [Word.volume, Word.pigment, map_sum, map_smul, ClockData.bleed_ink]
  have cont : Continuous (S.clock.lenRR 0 (R := ℝ)) :=
    S.clock.continuous_lenRR continuous_const continuous_id
  refine h.sigma.mul (tendsto_finsetProd _ fun j _ => (cont.tendsto _).comp ?_)
  refine tendsto_finsetSum _ fun b hb => Tendsto.const_smul ?_ _
  refine tendsto_pi_nhds.mpr fun k => ?_
  exact (tendsto_pi_nhds.mp (h.color b (Badges.mem_atSlot.mp hb).1) k).rexp

private lemma cohort {X : Type} [Nonempty X] [TopologicalSpace X] [T2Space X]
    {x : I → X} {U : UFrame I} (le : U.f ≤ q) {K}
    (ck : IsCompact K) (ev : ∀ᶠ i in q, x i ∈ K) :
    limUnder U.f x ∈ K ∧ Tendsto x U.f (𝓝 (limUnder U.f x)) := by
  obtain ⟨z,m,t⟩ := ck.ultrafilter_le_nhds (U.ultra.map x)
    (le_principal_iff.mpr (show ∀ᶠ i in U.f, x i ∈ K from le ev))
  rw [(show Tendsto x U.f (𝓝 z) from t).limUnder_eq]
  exact ⟨m,t⟩

/-- Fixed shape/order, tags converging, schedules in compact ranges. -/
lemma tour_of_compact
    (flight : ∀ U : UFrame I, U.f ≤ q → Flight U w.a w.x r.m)
    (depth : ∀ z ∈ w.a.slots, ∀ j d, ∀ᶠ i in q,
      ((r.v i).tag z j).α - (w.v.tag z j).α ∈ Tags.integralDepth p _ d)
    (side : ∀ b ∈ w.a, ∀ᶠ i in q, (r.s i).side b.col = w.s.side b.col)
    (clock : ∀ b ∈ w.a, ∃ K, IsCompact K ∧ (∀ᶠ i in q, (r.s i).color b.col ∈ K) ∧
      ∀ t ∈ K, S.clock.Strict ((w.shape b.slot).order (w.s.side b.col)) t ∧
        S.clock.Spread (Real.log p.val) t)
    (reference : ∀ b ∈ w.a, ∃ K, IsCompact K ∧
      ∀ᶠ i in q, (r.s i).reference b.slot ∈ K)
    (score : ∀ b ∈ w.a, ∃ K, IsCompact K ∧ ∀ᶠ i in q, (r.s i).score b ∈ K) :
    r.Tour q := by
  intro U le
  let d : Shift w := {
    s := {
      side := w.s.side
      color k := limUnder U.f (fun i => (r.s i).color k)
      reference k := limUnder U.f (fun i => (r.s i).reference k)
      score k := limUnder U.f (fun i => (r.s i).score k) }
    v := w.v
    strict := by
      intro b hb
      obtain ⟨_,c,e,h⟩ := clock b hb
      exact h _ (cohort le c e).1
    gallery := w.gallery }
  refine ⟨d, fun _ t => flight _ (t.trans le),
    fun z hz j g => (depth z hz j g).filter_mono le,
    fun b hb => (side b hb).filter_mono le,
    fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨_,c,e,-⟩ := clock b hb
    exact (cohort le c e).2
  · obtain ⟨_,c,e⟩ := reference b hb
    exact (cohort le c e).2
  · obtain ⟨_,c,e⟩ := score b hb
    exact (cohort le c e).2

lemma tier (r : Run I w) (d : Shift w) (b : Bank) :
    b.tier (r.atShift d).station d.word.a = b.tier r.station w.a := by
  ext n x
  exact ⟨fun z => ⟨⟨z.1.tier,z.1.inside⟩,z.2⟩,fun z => ⟨⟨z.1.tier,z.1.inside⟩,z.2⟩⟩

end Run
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
