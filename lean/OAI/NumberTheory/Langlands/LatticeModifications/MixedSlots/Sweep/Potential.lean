module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Session.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Station

/-!
# Potential from the woven ingredients

Tuck the block weaves together, budgets paid by combined quote.
Provides potential plus all synchronized sweep specs.
Along the trial with running scalar singers, produce `Potable`
(free pole and error settings). This closes the arithmetic side of
the sweeps for force:tail (mixed slots) up to kit/API assumptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open CategoryTheory.Langlands

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Crop ArithmeticIntersections.Reel BLine FB

variable {a : Trial w} {i : a.I} {L : Lineup a i}
  {D : L.Decks} {H : ℝ} {C : w.B → ℝ}

private lemma combine_aux {ι : Type} [Fintype ι] (Q : ι → Quote) :
    Quote.combine Finset.univ (fun b : (Finset.univ : Finset ι) => Q b) =
      Quote.combine Finset.univ Q := by
  ext <;> simp [Quote.combine]

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {A : Ac.{0}} [Abel A] [TauDepth A] [Measured A] [LengthComplete A]
  [LocalCore A] [SemTensor A] [TailTensor A]

variable [VelocityKit.{0}] [Digit.ShellAPI] [KnifeAPI] [StuntAPI] [PrepAPI]

open Lab
open scoped Ac

variable (q : Singer R p A) {W α δ : ℝ}

def Presented (L : Lineup a i) (v : Vox R p A) :=
  ∀ b, ∃ P : Parts (a.partLab R i b) (fun j => (L.jobs b j).lab R),
    ∀ y, Rates.strum v _ P (L.routes y b) = a.partCut v i y b

variable (run : q.vocal.Runs q.choir)
  (sched : L.Scheduled C W α δ)
  (air : ∀ b, Air (L.jobs b) q.vox)
  (lab : Presented L q.vox)

include run sched air lab

/-- Collect by block. `tuck` is `weave` over the subtype, so the only
reindexing concerns quotes and summing corrections. -/
lemma joint (r : Session L D H C) :
    Woven (r.season q) W (q.row (a.lab R i)) (L.quoteAll C)
      (L.corr D) (a.cut q.vox i) := by
  obtain ⟨b₀⟩ := w.nonempty
  have hw : 0 < W := one_pos.trans_le (sched.block b₀).width
  have hc : (system A).Convolution := running q run
  have h := q.collect (v := r.season q) hw hc
    (Parts.pack (branch (a.partLab R i) Finset.univ))
    (fun b => L.rate C b)
    (fun b s => (D b).correction (s b))
    (fun b y => a.partCut q.vox i y b)
    (fun b => r.woven q hc _ (sched.block _) (air _) (lab _))
  convert! h using 1
  · exact (combine_aux _).symm
  · funext s
    simp [Lineup.corr, Finset.sum_apply]

variable [SnapshotAPI]

lemma certified (hp : 0 < H)
    (v : Vox R p A) (hv : q.vox = v) :
    L.Single H C δ α ∧
    ∀ T : Sb (win H (v.wire (a.lab R i))), ∀ D : L.Decks, ∃ u, L.Cert D H C δ
      (fun y => Rates.scan H α (fun s => gap (genTail H s (a.cut v i y)) T / L.mass)) u := by
  subst v
  constructor
  · intro b
    obtain ⟨P, _⟩ := lab b
    exact ⟨_, q.swept run (sched.block b) (air b) _ P H H hp le_rfl ⊥⟩
  intro T D
  by_cases g : ∃ s, L.Good D H C s
  swap
  · exact ⟨0, {
      hit h := (g ⟨_, _, h⟩).elim
      same h := (g ⟨_, h⟩).elim
      tiny h := (g ⟨_, h⟩).elim
      affine _ h := (g ⟨_, _, h 0 span_zero⟩).elim
      motion _ _ _ _ _ _ _ := wpshOn_const (-0)
    }⟩
  let r : Session L D H C := ⟨hp, g⟩
  obtain ⟨u, h⟩ := (joint q run sched air lab r).sweep sched.combined hp (fun _ => rfl) T
  refine ⟨u, r.cert q run h _ (fun y => ?_)⟩
  apply congrArg (Rates.scan H α)
  ext s
  rw [fee, q.dim, div_one]

omit run sched air lab

/-- Along trial: running singers supply. For wide-window requests in the
assay use the pole-width test by pullback. -/
theorem Manifest.potable [FeedbackKit] {f : Fleet R p} (hr : f.Rigorous)
    (run : f.Runs) {x : Audition a f} (m : Manifest x) : Potable x := by
  refine ⟨m, fun H hp C hc δ hd α ha => ?_⟩
  obtain ⟨_, hs⟩ := m.scheduled ha hd C hc
  filter_upwards [hs, a.grows.eventually (eventually_ge_atTop H),
    eventually_all.mpr fun b => broadcast hr (m.fast b)] with i sched hw air
  obtain ⟨v, hv, h, run⟩ := run (x.has i)
  let q : Singer R p (x.C i) := ⟨v, h⟩
  change q.vox = x.vox i at hv
  obtain ⟨one, all⟩ := certified q run sched
    (fun b => by rw [hv]; exact air b (x.has i))
    (by rw [hv]; exact m.lab i)
    hp _ hv
  refine ⟨one, fun T => ⟨fun y => x.capsule.scan_mem hp.le hw ha.1, ?_⟩⟩
  intro D
  convert all ((up _ hw).pull T) D using 3
  funext y
  apply Rates.ScanCost.scan_congr
  intro s hs
  change _ = gap (genTail H s (x.capsule.cut i y)) ((up _ hw).pull T) / (m.crew i).mass
  rw [m.mass_eq, ← Mor.gap_gc, genTail_up hs.2]
  rfl


/-- Mixed crew supply. -/
theorem potable [FeedbackKit] [HaveTrajectory] {f : Fleet R p}
    (hr : f.Rigorous) (run : f.Runs) (x : Audition a f) : Potable x := by
  choose I fin jobs tour fast bound votes mass lab using fun b =>
    Chisel.manifest (e := fun N i => allowed a i N b) (fun _ _ _ => Or.inl)
      (D := x.vox) (a.valid_r b) ⊤ (f.gears ((w.key b).setup S).chassis)
  apply Manifest.potable hr run
  refine
    { crew := fun i =>
        { Index := fun b => I b i
          fin := fun b => fin b i
          jobs := fun b => jobs b i
          tour := fun b => tour b i }
      fast := fast
      bounds := bound
      votes := votes
      mass := fun i b => mass b i
      lab := fun i b => ?_ }
  obtain ⟨P, h⟩ := lab b i
  exact ⟨P, fun y => h (y b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
