module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Company
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Charts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame

/-! Tracking pitch addresses on aperture scenes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

lemma ok_pitch {e : Station P} (h : e.Large) {B} (hb : e.Mid B) {t} (ht : t ∈ B.band.region)
    {p : Nat.Primes} (hp : logPrime p ≤ e.M) {l} (hl : e.reach l) :
    Packet.ok e.m (Packet.shift t p l) := by
  have hll : |(l : ℝ)| ≤ e.M ^ 72 := by unfold Scale.M; exact_mod_cast hl
  have ht' : |t| ≤ 2 * e.M ^ 70 := abs_le.mpr
    ⟨hb.left.trans ht.1.le, ht.2.trans (hb.right.trans (by linarith [h.big 65, h.big 70]))⟩
  change |t + (l : ℝ) * _| ≤ e.M ^ 79
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos (logPrime_pos _)]
  calc
    _ ≤ 2 * e.M ^ 70 + e.M ^ 72 * e.M :=
      add_le_add ht' (mul_le_mul hll hp (logPrime_pos _).le (even_two_mul 36 |>.pow_nonneg _))
    _ ≤ _ := by linarith [h.grows 70 79, h.grows 73 79, h.big 79]

lemma track {e : Station P} (h : e.Large) (g : e.Fit) {B} (hb : e.Mid B)
    {p} (hp : p ∈ P.sig.good) (hp' : logPrime p ≤ e.M) {τ : Ray e.g}
    (hc : TrueAt p B.band τ) :
    ∃ (t : ℝ) (β φ : P.G e.m), IsConj (P.step e.m p) φ ∧
      ∀ l : ℤ, e.reach l →
        Packet.mesh e.m (Packet.shift t p l) (e.stamp (τ l)) ∧ e.code (τ l) = β * φ^l := by
  obtain ⟨z,k,hz,hs⟩ := hc
  have hz' : Packet.ok e.m z.1.toAdd := by
    simpa [Packet.shift] using ok_pitch h hb hz hp' (l := 0) (by
      unfold reach
      rw [abs_zero]
      positivity)
  obtain ⟨φ,hφ,hm⟩ := g.code hp z k hz'
  refine ⟨z.1.toAdd,e.code (e.g.C.tag z),φ,hφ,fun l hl => ?_⟩
  have hw : Packet.shift z.1.toAdd p l = (step e.g.K p k z l).1.toAdd := (time_step ..).symm
  have hu := hw ▸ ok_pitch h hb hz hp' hl
  rw [hw, ←hs l]
  exact ⟨⟨hu,g.stamp _ hu⟩,hm l hu⟩

end Station

namespace Farm

lemma eventually_d (f : Farm P U) (a : Arc) : ∀ᶠ i in U.f, (f i).d ≤ a.len := by
  filter_upwards [f.large,f.s.small a.len_pos] with i h g
  apply le_trans _ g
  rw [Scale.d, neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le h.pos h.M_le_exp

lemma physical_medium {f : Farm P U} {j} (hj : f.s.Center j) (B : Box) :
    f.Medium (fun i => physical (j i) B) :=
  ⟨hj.mid B, by simpa using eventually_d f B.band⟩

lemma depth_medium (f : Farm P U) (p a l) :
    f.Medium (fun i => (f i).depth p a l) :=
  ⟨f.s.mid_depth .., by simpa using eventually_d f a⟩

lemma Fit.good {f : Farm P U} (h : f.Fit) {p} (hp : p ∈ P.sig.good) :
    ∀ᶠ i in U.f, (f i).g.K.good p :=
  h.often.mono fun _ hi => hi.good _ hp

variable {f : Farm P U} {y : f.State} {k : f.Sky} {j : I → ℕ}

def route (y : f.State) (k : f.Sky) (j : I → ℕ) (w : Window) (B : Box) (l : ℤ) :
    (wet y k j w B).Route :=
  ⟨fun i => (focusBox k j w B i).rays l⟩

namespace Clear

open ArithmeticIntersections

variable (hc : Clear y k) (hf : f.Fit) {w : Window} (hp : w.p ∈ P.sig.good)
include hc hf hp

lemma window : ∀ᶠ i in U.f, ∀ B, (k i w B).Sound w.p := by
  filter_upwards [hc.sound,hf.good hp] with i hi g using hi _ g

lemma wet_good (j B) : (wet y k j w B).Good :=
  (hc.window hf hp).mono fun _ h => ⟨(h _).sound,(h _).rank⟩

lemma tracks (hj : f.s.Center j) (B l) : (route y k j w B l).Tracks w.p := by
  let A := B.shift (-(l * logPrime w.p))
  filter_upwards [f.large,hf.often,hc.window hf hp,hj.mid A,f.s.eventually_M_ge (logPrime w.p)]
    with i hi fi wi bi pi
  intro a
  apply Station.track hi fi bi hp pi
  apply (wi _).trueAt _ a
  dsimp only [A]
  rw [physical_shift,Box.shift_band,pitched,← FBand.shift_add,neg_add_cancel]
  simp

end Clear
end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
