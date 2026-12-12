module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropFit

/-!
# One-sided tails (for UL set stability compare Schanuel.Microstates.Convexity)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Tailing

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open AmbientSpace (embed)

variable [DigitBand.CropFacts]

lemma tails_low_mono {x : StateSpace A t ι} {a : Bond} {j k : ℤ} (h : x.Tails a .low j) (g : k ≤ j) :
    x.Tails a .low k := by
  exact fun B i hi => DigitBand.splitsLow_weaken (h B i hi) (fun _ => sub_le_sub g le_rfl)

lemma tails_high_mono {x : StateSpace A t ι} {a : Bond} {j k : ℤ} (h : x.Tails a .high j) (g : j ≤ k) :
    x.Tails a .high k := by
  exact fun B i hi => DigitBand.splitsHigh_weaken (h B i hi) (fun _ => add_le_add g le_rfl)

lemma splits_exact {B L H : DigitBand ι} (p : B.Parts L H) (s : Tail) (x : A (Labels B))
    {d : ℝ} (h : ∀ ε > 0, p.Splits t s x (d+ε)) :
    p.Splits t s x d := by
  have b := DigitBand.body_splits (A := A) (t := t) p s le_rfl
  have g := b.geoconvex.projects b.closed.isComplete b.nonempty x
  apply DigitBand.Parts.Splits.error g.mem
  refine le_of_forall_pos_le_add fun ε he => ?_
  cases s
  · obtain ⟨y,k⟩ := h ε he
    exact (g.dist_le ⟨y,(dist_self _).le⟩).trans k
  · obtain ⟨y,k⟩ := h ε he
    exact (g.dist_le ⟨y,(dist_self _).le⟩).trans k

variable [AmbientSpace.AmbientFacts] [CoreLaw]

lemma split_limsup {x : StateSpace A t ι} {s : Tail} {j : ℤ} {d : ℝ}
      (h : ∀ B : DigitBand ι, ∀ ε > 0, ∃ C, B ≤ C ∧
        ∃ y : A (Labels C), dist x.val (AmbientSpace.embed t y) ≤ ε ∧ C.Split t s j y (d + ε)) :
    ∀ B : DigitBand ι, B.Split t s j (x.restrict B) d := by
  intro B
  apply splits_exact
  intro ε he
  obtain ⟨C,k,y,u,v⟩ := h B (ε/2) (half_pos he)
  have dist := (AmbientSpace.dist_restrict B (lives x) (AmbientSpace.embed_lives y)).trans u
  rw [AmbientSpace.restrict_le_embed k] at dist
  exact (DigitBand.Parts.Splits.transfer (DigitBand.split_crop k v) dist).enlarge (by linarith)

section
omit [DigitBand.CropFacts]

/-- Center shifted symmetric tails certificate. -/
lemma close_tails_aux {x : StateSpace A t ι} {a : Bond} {S : ℝ} (hx : x.Close a S)
    (j : ℕ) (hj : ∀ i, a.delay ≤ i → a.Ready S (j+i)) :
    x.Tails a .low (-(j : ℤ)) ∧ x.Tails a .high j := by
  have k B i (hi : a.delay ≤ i) : ∃ y : A (box ι (j+i)),
      dist (x.restrict B) ((embed t y).restrict B) ≤ a.fee i := by
    obtain ⟨y,_,d⟩ := hx _ (hj i hi)
    exact ⟨_, (AmbientSpace.dist_restrict _ (lives x) (AmbientSpace.embed_lives y)).trans
      (d.trans (a.fee_anti (Nat.le_add_left ..)))⟩
  constructor <;> intro B i hi <;> obtain ⟨y,g⟩ := k B i hi
  · refine DigitBand.Parts.Splits.error (AmbientSpace.splitsLow_embed y (fun _ => ?_) _).toSplits g
    change -(j : ℤ) - i ≤ -((j+i : ℕ):ℤ)
    omega
  · refine DigitBand.Parts.Splits.error (AmbientSpace.splitsHigh_embed y (fun _ => ?_) _).toSplits g
    exact (Int.natCast_add ..).le

lemma close_tails {x : StateSpace A t ι} {a : Bond} {S : ℝ} (hx : x.Close a S)
      {j : ℕ} (hj : a.Ready S j) :
    x.Tails a .low (-(j : ℤ)) ∧ x.Tails a .high j := by
  exact close_tails_aux hx j (fun i _ => hj.later (Nat.le_add_right ..))

lemma close_tails_zero {x : StateSpace A t ι} {a : Bond} (hx : x.Close a 1) :
    x.Tails a .low 0 ∧ x.Tails a .high 0 := by
  simpa using close_tails_aux hx 0 (by simp)

end

lemma disk_split {d : ℝ} (hd : 0 ≤ d) (s : Tail) (j : ℤ) :
    DiskClosed {x : StateSpace A t ι | ∀ B, DigitBand.Split B t s j (x.restrict B) d} := by
  let S n := {y : A (box ι n) | (radial n).Split t s j y d}
  have b n : StateHull (S n) := DigitBand.body_splits _ _ hd
  have g := Eventually.of_forall (f := AmbientSpace.filt) (fun n => (b n).geoconvex)
  let Z : Set (AmbientSpace A t ι) := UL.limSet S
  have hz : DiskClosed Z :=
    ⟨UL.isClosed_limSet _, UL.geoconvex_limSet g,
      UL.wClosed_limSet g (.of_forall fun n => (b n).wClosed)⟩
  have e (x : StateSpace A t ι) :
      (∀ B, DigitBand.Split B t s j (x.restrict B) d) ↔ x.val ∈ Z := by
    constructor
    · exact fun h => ⟨_, AmbientSpace.lim_rho (lives x), .of_forall fun _ => h _⟩
    · rintro ⟨f,p,q⟩
      refine split_limsup fun B ε he => ?_
      have k := (AmbientSpace.holds_iff (lives x)).mp p
      obtain ⟨n,g,h,u⟩ := ((B.eventually_radial.filter_mono AmbientSpace.filt_le).and
        (q.and (Metric.tendsto_nhds.mp k _ he))).exists
      exact ⟨_,g,f n,(dist_comm ..).trans_le u.le,
        DigitBand.Parts.Splits.enlarge h (by linarith)⟩
  simp_rw [e]
  exact hz.preimage isometry_val wMap_val

lemma disk_tails (a : Bond) (s : Tail) (j : ℤ) :
    DiskClosed {x : StateSpace A t ι | x.Tails a s j} := by
  have e (x : StateSpace A t ι) :
      x.Tails a s j ↔
        ∀ i, a.delay ≤ i → ∀ B, DigitBand.Split B t s (s.cut j i) (x.restrict B) (a.fee i) :=
    ⟨fun h i hi B => h B i hi, fun h B i hi => h i hi B⟩
  simp_rw [e]
  exact DiskClosed.all fun i => DiskClosed.all fun _ => disk_split (a.fee_nonneg _) ..

lemma isClosed_tails (a : Bond) (s : Tail) (j : ℤ) : IsClosed {x : StateSpace A t ι | x.Tails a s j} := by
  exact (disk_tails a s j).closed

lemma geoconvex_tails (a : Bond) (s : Tail) (j : ℤ) :
    Geoconvex {x : StateSpace A t ι | x.Tails a s j} := by
  exact (disk_tails a s j).geoconvex

lemma wClosed_tails (a : Bond) (s : Tail) (j : ℤ) :
    WClosed {x : StateSpace A t ι | x.Tails a s j} := by
  exact (disk_tails a s j).wClosed

end Tailing

theorem TailLaw.of_prerequisites [DigitBand.CropFacts] [AmbientSpace.AmbientFacts] [CoreLaw] : TailLaw where
  isClosed_tails := Tailing.isClosed_tails
  geoconvex_tails := Tailing.geoconvex_tails
  wClosed_tails := Tailing.wClosed_tails
  split_limsup := Tailing.split_limsup
  close_tails := Tailing.close_tails
  close_tails_zero := Tailing.close_tails_zero
  tails_low_mono := Tailing.tails_low_mono
  tails_high_mono := Tailing.tails_high_mono

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
