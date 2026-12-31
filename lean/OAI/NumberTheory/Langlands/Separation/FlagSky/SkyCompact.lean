module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Family.SkyCov
public import OAI.NumberTheory.Langlands.Separation.Beacon
import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyLaw
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Two passages between samples and families, tracking payoff

A ready album of samples produces a family via weak passage. Its
payoff approximates from above (second moments may go down).
Conversely strong representatives of a family form a ready album,
with payoff converging.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

variable {A : ℕ → Stage} {X : Obj A} {H : ℝ}

structure Album (X : Obj A) where
  f : ∀ n, WSeq X n
  bounded : ∀ n i, (f n i).Bounded

def Album.sample (R : Album X) (i : ℕ) : Sample (A i) :=
  ⟨_,fun n => R.f n i, fun n => R.bounded n i⟩

theorem asAlbum {x : ∀ i, Sample (A i)} (h : Ready x H) :
    ∃ X, ∃ R : Album X, x = R.sample := by
  let X : Obj A := ⟨fun i => (x i).E, (h 0 1 one_pos).mono fun _ hi => hi.1⟩
  exact ⟨X, ⟨fun n i => (x i).F n, fun n i => (x i).bounded n⟩, rfl⟩

theorem Pass.lower_cost {f : SeqScore X} {F : Score X.Lat} (h : Pass f F)
    {r : ℝ} (hr : r < F.pair F) :
    ∀ᶠ i in U.f, r < (f i).nd2 0 ^ 2 := by
  rcases lt_or_ge r 0 with hn|hn
  · exact .of_forall fun _ => hn.trans_le (sq_nonneg _)
  rw [← Score.d2_zero_sq] at hr
  have hl : √r < F.d2 0 :=
    (Real.sqrt_lt (by assumption) (Score.d2_nonneg ..)).mpr hr
  filter_upwards [h.lower_d2 (strong_zero X).pass hl] with i hi
  exact (Real.sqrt_lt hn (Score.nd2_nonneg ..)).mp hi

def Family.mass (P : Family X) := (P.flag 1).d1 0

def Sample.beacon {a : Stage} (x : Sample a) := Beacon.value fun n => (x.F n).nlaw
def Family.beacon (P : Family X) := Beacon.value fun n => (P.flag n).law

def Sample.pay {a : Stage} (x : Sample a) := x.mass - (x.F 1).nd2 0 ^ 2 + x.beacon
def Family.pay (P : Family X) := P.mass - P.var 1 + P.beacon

variable {P : Family X} {R : Album X}

theorem Album.beacon (p : ∀ n, Pass (R.f n) (P.flag n)) :
    Tendsto (fun i => (R.sample i).beacon) U.f (𝓝 P.beacon) := by
  refine Beacon.tends _ ?_ fun n t => (p n).char t
  filter_upwards [X.pos] with i hi n
  apply Score.isProbabilityMeasure_nlaw
  simp
  rw [copies.len_eq]
  exact mul_pos (by exact_mod_cast Nat.card_pos) hi

private theorem family_pass (h : Ready R.sample H) :
    ∃ P : Family X, (∀ n, Pass (R.f n) (P.flag n)) ∧
      Tendsto (fun i => (R.sample i).mass) U.f (𝓝 P.mass) := by
  have norm (n : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in U.f, (R.f n i).nd2 0 ^ 2 ≤ n*H + ε :=
    (h n _ he).mono fun _ hi => (hi.2.1 n le_rfl).1
  choose F p d using fun n =>
    pass_some (X:=X.slot n) (f:=R.f n) (fun i => (R.bounded n i).l2) _ (norm n 1 one_pos)
  refine ⟨⟨F, fun n => (p n).tgt, ⟨H,fun n => ?_⟩, ?_, ?_⟩, p, d 1⟩
  · by_contra! he
    obtain ⟨r,hr,hr'⟩ := exists_between he
    obtain ⟨_,lt,le⟩ := (((p n).lower_cost hr').and (norm n _ (sub_pos.mpr hr))).exists
    exact lt.not_ge (le.trans (by linarith))
  · intro n g req
    symm
    refine (p n).eq ((p n).gates g) fun ε he => ?_
    filter_upwards [h n ε he, req] with i hi r using (hi.2.1 n le_rfl).2 _ r
  · intro n m
    refine (((p n).up_slots _).add ((p m).up_slots _)).eq (p _) fun ε he => ?_
    filter_upwards [h _ ε he] with i hi
    have a := hi.2.2 n m le_rfl
    rw [front_eq, back_eq] at a
    exact a

theorem extract {x : ∀ i, Sample (A i)} (h : Ready x H) :
    ∃ X : Obj A, ∃ P : Family X, Tendsto (fun i => (x i).mass) U.f (𝓝 P.mass) ∧
      ∀ ε > 0, ∀ᶠ i in U.f, (x i).pay ≤ P.pay + ε := by
  obtain ⟨X,R,rfl⟩ := asAlbum h
  obtain ⟨P,p,t⟩ := family_pass h
  refine ⟨X,P,t,fun ε he => ?_⟩
  have high := (t.add (Album.beacon p)).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  have low : ∀ᶠ i in U.f, P.var 1 - ε/2 < ((R.sample i).F 1).nd2 0 ^ 2 :=
    (p 1).lower_cost (sub_lt_self _ (half_pos he))
  filter_upwards [high, low] with i hi lo
  change (R.sample i).mass + _ ≤ _ at hi
  unfold Sample.pay Family.pay
  linarith

theorem Strong.motion {n : ℕ} {F : Flag X n} {f : WSeq X n} (p : Strong f F)
    (fixed : ∀ g : ∀ i, Gate (A i).L n,
      (∀ᶠ i in U.f, (A i).Request (g i)) → act g F = F)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ g, (A i).Request g → (f i).moved2 g ≤ ε := by
  refine U.eventually_forall.mpr fun g => ?_
  by_cases r : ∀ᶠ i in U.f, (A i).Request (g i)
  · have t := p.d2 (p.gates g)
    rw [fixed g r, Score.d2_self] at t
    exact (t.eventually (ge_mem_nhds he)).mono fun _ hi _ => hi
  · exact (Ultrafilter.eventually_not.mpr r).mono fun _ h r => (h r).elim

namespace Album

def Realizes (R : Album X) (P : Family X) : Prop := ∀ n, Strong (R.f n) (P.flag n)

theorem realizing (P : Family X) : ∃ R, Realizes R P := by
  choose f p b using fun n => strong_some (P.lp n)
  exact ⟨⟨f,b⟩,p⟩

namespace Realizes

variable (p : R.Realizes P)
include p

theorem left (n m : ℕ) :
    Strong (fun i => front (R.sample i).F n m) (P.left n m) := by
  simp_rw [front_eq]
  exact (p n).up_slots _

theorem right (n m : ℕ) :
    Strong (fun i => back (R.sample i).F n m) (P.right n m) := by
  simp_rw [back_eq]
  exact (p m).up_slots _

theorem add (n m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, (front (R.sample i).F n m + back (R.sample i).F n m).nd2
      ((R.sample i).F (n+m)) ≤ ε := by
  have t := ((p.left n m).add (p.right n m)).d2 (p _)
  rw [P.plus, Score.d2_self] at t
  exact t.eventually (ge_mem_nhds he)

theorem cost (n : ℕ) :
    Tendsto (fun i => ((R.sample i).F n).nd2 0 ^ 2) U.f (𝓝 (P.var n)) := by
  rw [Family.var, ← Score.d2_zero_sq]
  exact ((p n).d2 (strong_zero _)).pow _

theorem pay : Tendsto (fun i => (R.sample i).pay) U.f (𝓝 P.pay) :=
  (((p 1).d1 (strong_zero _)).sub (p.cost 1)).add (Album.beacon fun n => (p n).pass)

theorem ready (h : P.var 1 ≤ H) : Ready R.sample H := by
  intro N ε he
  refine X.pos.and (?_ : ∀ᶠ i in U.f, _)
  apply Eventually.and
  · refine (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ =>
      ((p.cost n).eventually (ge_mem_nhds ?_)).and ((p n).motion (P.fixed n) he)
    rw [P.variance]
    exact lt_add_of_le_of_pos (by gcongr) he
  · have b : ∀ᶠ i in U.f, ∀ n ≤ N, ∀ m ≤ N,
        (front (R.sample i).F n m + back (R.sample i).F n m).nd2
        ((R.sample i).F (n+m)) ≤ ε :=
      (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ =>
        (eventually_all_finite (Set.finite_Iic N)).mpr fun m _ => p.add n m he
    exact b.mono fun _ hi n m _ => hi n (by omega) m (by omega)

end Realizes
end Album

end OAI.NumberTheory.Langlands.Separation.FlagSky
