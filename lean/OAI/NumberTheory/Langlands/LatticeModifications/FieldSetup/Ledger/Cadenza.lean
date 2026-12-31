module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Song
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wood
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Reel
import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-!
Analytic geometry of ledger plays, one varying rotor.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori Cyc Filter Scope

variable {p : Nat.Primes} {Z : Type}

private def Pitch (r : Subring (Z → FrameC p)) (x : Z → StringTag p) : Prop :=
  (fun z => (x z).z.val) ∈ r ∧
  ∃ d > 0, ∀ z, (x z).α - p.val ∈ Cyc.ideal p d

variable {r : Subring (Z → FrameC p)}

private lemma Pitch.constant (h : UniformRing r) (x : StringTag p) :
    Pitch r (fun _ => x) := by
  obtain ⟨d,hd,k⟩ := x.deep
  exact ⟨h.const _, d, hd, fun _ => k⟩

private lemma Pitch.oct (h : UniformRing r) {x : Z → StringTag p}
    (hx : Pitch r x) (k : ℤ) :
    Pitch r (fun z => octave k (x z)) := by
  constructor
  · simp only [octave_z, FF_ft]
    exact h.turn hx.1 k
  · obtain ⟨s,hs,d⟩ := hx.2
    have hp : 0 < (p.val:ℝ) := Cyc.ppos _
    refine ⟨(p.val : ℝ)^k*s, by positivity, fun z => ?_⟩
    change (octave k (x z)).α - p.val ∈ Tags.integralDepth _ _ _
    simp only [octave]
    unfold Tags.integralDepth
    rw [mul_div_assoc, ←map_natCast (Witt.frob ^ k), ←map_sub, Witt.frob_zpow_mem_bracket]
    exact d z

private lemma Pitch.note_of {x : Z → Pt p} {d} (hd : 0 < d) (he : ∀ z, d ≤ v (x z).val)
    (hr : (fun z => algebraMap _ (FrameC p) (Cyc.B (x z).val)) ∈ r) :
    Pitch r (fun z => note (x z).val) := by
  have e z := note_eq (x z).property.disk
  constructor
  · simpa only [Tag.z_val, e]
  refine ⟨d,hd,fun z => ?_⟩
  rw [e]
  exact (x z).property.tall_iff.mpr (he z)

open _root_.Topology in
private lemma Pitch.ev {x : Z → StringTag p} (hx : Pitch r x) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ z, pale e (x z).z := by
  obtain ⟨d,hd,h⟩ := hx.2
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (div_pos hd (Digit.logP_pos p)))] with e he z
  exact trim_antitone he (pale_tag (h z))

private lemma Pitch.inv {x : Z → StringTag p} (hx : Pitch r x) (hr : UniformRing r) :
    (fun z => ((x z).z⁻¹).val) ∈ r := by
  obtain ⟨d,hd,h⟩ := hx.2
  apply hr.inv_near_const _ hx.1 pu hd
  intro z
  exact trim_iff.mp (pale_tag (h z)).symm

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {J : Type} [DecidableEq J] {L : S.Ledger J} {T : l.Stop J}
variable [DiagLaw] [DiagApprox] [ReflexLaws]
variable {B : Finset Nat.Primes} {P : PlaceTower} {a b : S.Dial}

omit [DecidableEq J] [DiagLaw] [DiagApprox] [ReflexLaws] in
private lemma song_lat (j : ℝ) (v v' : J → Cyc.K p) :
    (L.song T a b j v).Λ = (L.song T a b j v').Λ := by
  simp only [song, Traj.shift, track]

/-- Analytic arias for ledger plays. -/
theorem On.arioso [Fr.API p] [Digit.ShellAPI]
    (h : L.On T a b B P) (o : Orchestra l) (fam : FamilyLaw l)
    (j : ℝ) (y : J) (u : J → Pt p) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Arioso ((L.song T a b j ∘ _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arguments) ∘ Function.update u y) := by
  apply _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arioso_of_wood
  intro x r d hd hx hr hB
  let A z := Function.update u y (x z)
  let args z := _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arguments (A z)
  have pitch_note (q : J) : Pitch r (fun z => note (args z q)) := by
    by_cases hqy : q = y
    · simp only [args,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arguments,A,hqy,Function.update_self]
      exact Pitch.note_of hd hx hB
    · simp only [args,_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.arguments,A,Function.update_of_ne hqy]
      exact Pitch.constant hr _
  have pitch i : Pitch r (fun z => L.dynamic T (args z) i) := by
    unfold dynamic
    apply Pitch.oct hr
    unfold assign
    cases L.packet i with
    | none => exact Pitch.constant hr _
    | some q => exact pitch_note q
  obtain ⟨e,he,pe⟩ := (eventually_mem_nhdsWithin.and
    (eventually_all.mpr fun i => (pitch i).ev)).exists
  have he : 0 < e := he
  obtain ⟨st,rg⟩ := track_regular hr T (fun z => L.voice T (args z))
    he (fun s i => pe i s) (fun i => (pitch i).1) (fun i => (pitch i).inv hr)
    h.ok o.refracts fam h.at_ j
  exact ⟨fun _ _ => song_lat j _ _, st, fun u _ => rg u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
