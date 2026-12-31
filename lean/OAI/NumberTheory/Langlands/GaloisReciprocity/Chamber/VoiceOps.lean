module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Hum
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Gain and sum rule

Endpoint velocity is additive on pairs with no metric gain and with
Gaussian sum, as follows from gain against the sum. Use also against
opposites to get no-gain by sandwich.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter ProbabilityTheory
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  {b : Rig U R ι} {D E F : b.End} {c d v w : ℝ} {s : I → ℝ}

namespace Rig

lemma Gauss.nonneg (h : b.Gauss D v) : 0 ≤ v := by
  obtain ⟨_, hs, h⟩ := h
  exact ge_of_tendsto hs (h.mono fun _ hi => hi.1)

lemma gauss_of (hs : Tendsto s U.f (𝓝 v)) (h0 : ∀ i, 0 ≤ s i)
    (h : ∀ i j, Hum (D i j) (s i)) : b.Gauss D v :=
  ⟨s, hs, .of_forall fun i => ⟨h0 i, fun j => (h i j).law⟩⟩

lemma gauss_of_panes (hs : Tendsto s U.f (𝓝 v)) (hp : ∀ᶠ i in U.f, Nonempty (b i).Pane)
    (h : ∀ᶠ i in U.f, ∀ j, Hum (D i j) (s i)) : b.Gauss D v := by
  refine ⟨s, hs, ?_⟩
  filter_upwards [hp, h] with i hip hi
  exact ⟨(hi hip.some).nonneg, fun j => (hi j).law⟩

lemma gauss_zero (b : Rig U R ι) : b.Gauss 0 0 :=
  gauss_of tendsto_const_nhds (fun _ => le_rfl) fun _ _ => Hum.zero (by simp)

lemma Gauss.congr (h : b.Gauss D v) (e : ∀ᶠ i in U.f, D i = E i) : b.Gauss E v := by
  obtain ⟨_, hs, h⟩ := h
  refine ⟨_, hs, ?_⟩
  filter_upwards [h, e] with i hi he using he ▸ hi

lemma Gauss.move (h : b.Gauss D v) (g : b.Auto) : b.Gauss (b.move g D) v := by
  simpa only [Gauss, Rig.move, Bank.move, Rack.law_run] using h

lemma Gauss.scale (h : b.Gauss D v) {a : ℝ} (ha : 0 ≤ a) :
    b.Gauss (fun i j => (D i j).scale a) (a^2 * v) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨_, hs.const_mul _, ?_⟩
  filter_upwards [h] with i hi
  refine ⟨mul_nonneg (sq_nonneg _) hi.1, fun j => ?_⟩
  exact ((show Hum _ _ from ⟨hi.1, hi.2 j⟩).scale ha).law

lemma pairLower_of (hs : Tendsto s U.f (𝓝 c))
    (h : ∀ᶠ i in U.f, ∀ j, s i ≤ (D i j).pair (E i j)) :
    b.PairLower D E c := by
  intro d hd
  filter_upwards [h, hs.eventually (lt_mem_nhds hd)] with i hi hdi
  exact fun _ => hdi.le.trans (hi _)

lemma Gauss.pairLower (h : b.Gauss D v) : b.PairLower D D v := by
  obtain ⟨s, hs, h⟩ := h
  exact pairLower_of hs (h.mono fun _ hi j =>
    ((show Hum _ _ from ⟨hi.1, hi.2 j⟩).pair_self).ge)

/-- Variance of sum determines pairing. -/
lemma pairLower_of_add (hf : b.Gauss D v) (hg : b.Gauss E w)
    (h : b.Gauss (D+E) (v + w + 2*c)) : b.PairLower D E c := by
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  obtain ⟨u, hu, h⟩ := h
  have htend : Tendsto (fun i => (u i - (s i + t i))/2) U.f (𝓝 c) := by
    convert (hu.sub (hs.add ht)).div_const 2 using 2
    ring
  apply pairLower_of htend
  filter_upwards [hf, hg, h] with i hif hig hi
  intro j
  refine (Hum.pair_of_add ⟨hif.1, hif.2 j⟩ ⟨hig.1, hig.2 j⟩ ?_).ge
  rw [show s i + t i + 2 * ((u i - (s i + t i))/2) = u i by ring]
  exact ⟨hi.1, hi.2 j⟩

lemma PairLower.symm (h : b.PairLower D E c) : b.PairLower E D c :=
  fun d hd => (h d hd).mono fun _ hi j => (hi j).trans_eq (Score.pair_comm ..)

lemma PairLower.move (h : b.PairLower D E c) (g : b.Auto) :
    b.PairLower (b.move g D) (b.move g E) c := by
  simpa only [PairLower, Rig.move, Bank.move, Rack.pair_run] using h

lemma PairLower.add (h : b.PairLower D F c) (k : b.PairLower E F d) :
    b.PairLower (D+E) F (c+d) := by
  intro e he
  obtain ⟨r, hre, hrc⟩ := exists_between (sub_lt_iff_lt_add.mpr he)
  filter_upwards [h r hrc, k (e-r) (by linarith)] with i hi ki
  intro j
  conv_lhs => rw [← add_sub_cancel r e]
  exact (add_le_add (hi j) (ki j)).trans
    (Score.pair_add_le (D i j).l2 (E i j).l2 (F i j).l2)

lemma PairLower.scale (h : b.PairLower D E c) {a : ℝ} (ha : 0 ≤ a) :
    b.PairLower (fun i j => (D i j).scale a) E (a * c) := by
  intro d hd
  simp only [Score2.toScore_scale, Score.scale_pair _ _ ha]
  rcases ha.eq_or_lt with rfl|ha
  · exact .of_forall fun i j => by simpa using hd.le
  filter_upwards [h (d/a) ((div_lt_iff₀' ha).mpr hd)] with _ hi
  exact fun j => (div_le_iff₀' ha).mp (hi j)

end Rig

namespace Voice

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (V : Voice b L)

lemma hum (o : V.ok D) (h : b.Gauss D v) : Hum (V.out D) v :=
  ⟨h.nonneg, V.law o h⟩

lemma ok_zero : V.ok 0 := V.ok_const (fun _ _ _ => rfl)

lemma ok_marker (D : b.Marker) : V.ok (b.marker D) := V.ok_const (fun _ _ _ => rfl)

@[simp] lemma out_zero : V.out 0 = 0 := (V.hum V.ok_zero b.gauss_zero).eq_zero

include V in
lemma panes : ∀ᶠ i in U.f, Nonempty (b i).Pane := by
  by_contra h
  have hg := V.gain (c:=1) V.ok_zero V.ok_zero b.gauss_zero b.gauss_zero
    (fun _ _ => (Ultrafilter.eventually_not.mpr h).mono fun _ hi j => (hi ⟨j⟩).elim)
  rw [V.out_zero, Score2.toScore_zero, Score.zero_pair] at hg
  exact zero_lt_one.not_ge hg

lemma act_out (g : b.Auto) (o : V.ok D) (h : b.Gauss D v) :
    (V.act g).mapScore (V.out D) = (V.out (b.move g D)).toScore :=
  Score.ext (funext (V.act_ge g o h))

lemma out_congr (o : V.ok D) (p : V.ok E) (h : b.Gauss D v)
    (e : ∀ᶠ i in U.f, D i = E i) : V.out D = V.out E := by
  have k := h.congr e
  apply eq_of_pair_ge (V.hum o h).pair_self (V.hum p k).pair_self
  apply V.gain o p h k
  intro d hd
  filter_upwards [h.pairLower d hd, e] with i hi he
  rw [← he]; exact hi

lemma out_scale (o : V.ok D) (h : b.Gauss D v) {a : ℝ} (ha : 0 ≤ a) :
    V.out (fun i j => (D i j).scale a) = (V.out D).scale a := by
  have p := V.ok_scale _ ha o h
  apply eq_of_pair_ge (V.hum p (h.scale ha)).pair_self ((V.hum o h).scale ha).pair_self
  rw [Score2.toScore_scale, Score.pair_scale _ _ ha, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (V.gain p o (h.scale ha) h (h.pairLower.scale ha)) ha

lemma out_add (o : V.ok D) (p : V.ok E) (h : b.Gauss D v) (k : b.Gauss E w)
    (hp : (V.out D).pair (V.out E) = c)
    (hs : b.Gauss (D+E) (v + w + 2*c)) :
    V.out (D+E) = V.out D + V.out E := by
  have low := Rig.pairLower_of_add h k hs
  have ok := V.ok_add o p h k low hp hs
  symm
  refine eq_of_pair_ge ?_ (V.hum ok hs).pair_self ?_
  · rw [Score2.toScore_add, Score.add_pair_self (V.out D).l2 (V.out E).l2,
      (V.hum o h).pair_self, (V.hum p k).pair_self, hp]
  · rw [show v + w + 2*c = (v+c)+(c+w) by ring]
    exact (add_le_add
      (V.gain o ok h hs (h.pairLower.add low.symm).symm)
      (V.gain p ok k hs (low.add k.pairLower).symm)).trans
        (Score.pair_add_le (V.out D).l2 (V.out E).l2 (V.out _).l2)

/-- A backed Gaussian endpoint. -/
structure Sings (D : b.End) (v : ℝ) : Prop where
  ok : V.ok D
  gauss : b.Gauss D v

variable {V}
namespace Sings

lemma hum (h : V.Sings D v) : Hum (V.out D) v := V.hum h.ok h.gauss

lemma move (h : V.Sings D v) (g : b.Auto) : V.Sings (b.move g D) v :=
  ⟨V.ok_move g h.ok, h.gauss.move g⟩

lemma act (h : V.Sings D v) (g : b.Auto) :
    (V.act g).mapScore (V.out D) = (V.out (b.move g D)).toScore :=
  V.act_out g h.ok h.gauss

lemma scale (h : V.Sings D v) {a : ℝ} (ha : 0 ≤ a) :
    V.Sings (fun i j => (D i j).scale a) (a^2 * v) :=
  ⟨V.ok_scale a ha h.ok h.gauss, h.gauss.scale ha⟩

lemma gain (h : V.Sings D v) (k : V.Sings E w) (p : b.PairLower D E c) :
    c ≤ (V.out D).pair (V.out E) :=
  V.gain h.ok k.ok h.gauss k.gauss p

lemma sandwich {u} (h : V.Sings D v) (k : V.Sings E w) (l : V.Sings F u)
    (o : V.out D + V.out E = 0)
    (p : b.PairLower D F c) (q : b.PairLower E F (-c)) :
    (V.out D).pair (V.out F) = c ∧ (V.out E).pair (V.out F) = -c := by
  constructor <;> linarith only [pair_sum_nonpos o (V.out F), h.gain l p, k.gain l q]

lemma add (h : V.Sings D v) (k : V.Sings E w) (p : (V.out D).pair (V.out E) = c)
    (hs : b.Gauss (D+E) (v + w + 2*c)) :
    V.Sings (D+E) (v + w + 2*c) ∧ V.out (D+E) = V.out D + V.out E :=
  ⟨⟨V.ok_add h.ok k.ok h.gauss k.gauss (Rig.pairLower_of_add h.gauss k.gauss hs) p hs, hs⟩,
    V.out_add h.ok k.ok h.gauss k.gauss p hs⟩

lemma add_of_opp (h : V.Sings D v) (k : V.Sings E v) (l : V.Sings F w)
    (o : V.out D + V.out E = 0)
    (hs : b.Gauss (D+F) (v + w + 2*c)) (q : b.PairLower E F (-c)) :
    V.Sings (D+F) (v + w + 2*c) ∧ V.out (D+F) = V.out D + V.out F :=
  h.add l (h.sandwich k l o (Rig.pairLower_of_add h.gauss l.gauss hs) q).1 hs

end Sings
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
