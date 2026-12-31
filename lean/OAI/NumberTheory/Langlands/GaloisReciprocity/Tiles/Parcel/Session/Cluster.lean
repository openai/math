module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Scene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Pan

/-!
# A narrow but substantial cluster of candidate shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real

namespace Session

open Analysis.Langlands ArithmeticGeometry.Langlands


variable [Scope] [Clock] [Scene]
open Scene

lemma mass_R : ¬Pan.Null R := by
  change ¬Negligible fuel (glim (Pack.mass R))
  pace [mass,hk,flush,kb.trans (between.trans credit)]

/-- Cluster center and survivors. -/
class Site where
  G [Tick] : ℝ
  cohort [Tick] : Finset Nat.Primes
  center : Often (T ≤ G ∧ G ≤ T+1)
  sub : Often (cohort ⊆ R)
  narrow : Often (∀ p ∈ cohort, |G - log p.val| ≤ (grep fuel)⁻¹)
  thick : ¬Pan.Null cohort

open Finset

private lemma bins [Tick] (q : ℕ) (hq : 0 < q)
    (s : R ⊆ Pack.band T (T+1/100)) :
    R ⊆ univ.biUnion (fun i : Fin q =>
      R.filter (fun p => |T + i.val/q - log p.val| ≤ (q:ℝ)⁻¹)) := by
  intro p hp
  have g : log p.val ∈ Set.Icc T (T+1/100) := Pack.mem_band.mp (s hp)
  have h : 0 ≤ (log p.val - T) * q := mul_nonneg (sub_nonneg.mpr g.1) (by positivity)
  have qpos : (0:ℝ) < q := by positivity
  have n := (Nat.floor_lt h).mpr (show _ < (q:ℝ) from
    mul_lt_of_lt_one_left qpos (by linarith [g.2]))
  refine mem_biUnion.mpr ⟨⟨_,n⟩,mem_univ _,mem_filter.mpr ⟨hp,?_⟩⟩
  rw [abs_le]
  dsimp only
  have l := Nat.lt_floor_add_one ((log p.val - T) * q)
  have r := Nat.floor_le h
  generalize ⌊(log p.val - T) * q⌋₊ = j at *
  constructor <;> field_simp <;> linarith

lemma site : Nonempty Site := by
  let q : ∀ [Tick], ℕ := ⌈grep fuel⌉₊ + 1
  let b : ∀ [Tick], Fin q → ℝ := fun i => T + i.val/q
  let w : ∀ [Tick], Fin q → Finset Nat.Primes := fun i =>
    R.filter (fun p => |b i - log p.val| ≤ (q:ℝ)⁻¹)
  have h : ∃ i : ∀ [Tick], Fin q, ¬Pan.Null (w i) := by
    by_contra! all
    have m : Moderate fuel (glim ↑(Fintype.card (Fin q))) := by
      simp only [Fintype.card_fin]; pace [flush]
    exact mass_R <| (Pan.null_biUnion (f := w) m all).sub <|
      trial.imp fun h => bins _ (Nat.succ_pos _) h.slot
  obtain ⟨i,g⟩ := h
  refine ⟨⟨b i,w i,?_,.pure (fun h => (mem_filter.mp h).1),?_,g⟩⟩
  · refine .pure ?_
    exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
      (div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (by positivity))⟩
  · have h : Often ((q:ℝ)⁻¹ ≤ (grep fuel)⁻¹) := by pace [flush]
    exact h.imp fun h p hp => (mem_filter.mp hp).2.trans h

variable [Site]
open Site

section
variable [Tick]

abbrev phaseLag := exp (-exp (4*T))
abbrev θcap := exp (exp (10*T))
def tone (p : Nat.Primes) (θ : ℝ) : UnitAddCircle :=
  (θ * (M.value M.d p 1 * u) : ℝ)

/-- Data accompanying a candidate station. -/
structure Sound (p : Nat.Primes) (θ : ℝ) (bad : Finset Nat.Primes) : Prop where
  letters : ε*T ≤ log (ℓ p).val ∧ log (ℓ p).val ≤ H
  cap : |θ| ≤ θcap
  hit : dist (tone p θ) (↑(((ℓ p).val:ℝ)⁻¹)) ≤ phaseLag
  miss (q : Nat.Primes) : zone G q → q ∉ bad → dist (tone q θ) 0 ≤ phaseLag
  mass : Pan.mass bad ≤ exp (-ε*T)
  catches (q : Nat.Primes) : q ∈ cohort → ℓ q = ℓ p → q ∈ bad

def tuning (p : Nat.Primes) :=
  Classical.epsilon fun a : ℝ × Finset Nat.Primes => Sound p a.1 a.2

def theta (p : Nat.Primes) := (tuning p).1
def sep (p : Nat.Primes) := (tuning p).2

end

lemma sounds : Often (∀ p ∈ cohort, Sound p (theta p) (sep p)) := by
  pulse [trial,Site.sub,Site.center] with h s c
  intro p hp
  refine Classical.epsilon_spec (p := fun a : ℝ × Finset Nat.Primes => Sound p a.1 a.2) ?_
  obtain ⟨θ,bad,g,hit,m,k,f⟩ := h.probe p (s hp)
  refine ⟨⟨θ,bad⟩,⟨h.long p (s hp),h.upper p (s hp)⟩,g,hit,?_,m,
    fun q hq => k q (s hq)⟩
  intro q hq
  refine f q (Pack.mem_band.mpr ?_)
  change T-10 ≤ log q.val ∧ log q.val ≤ T+10
  constructor <;> linarith [(abs_le.mp hq).1,(abs_le.mp hq).2]

variable {p : ∀ [Tick], Nat.Primes}

def Station (p : ∀ [Tick], Nat.Primes) := Often (p ∈ cohort)

lemma Station.sound (h : Station p) : Often (Sound p (theta p) (sep p)) :=
  (sounds.and h).imp fun ⟨g,h⟩ => g _ h

lemma Station.zone (h : Station p) : Often (zone G p) := by
  have g : Often ((grep fuel)⁻¹ ≤ 2) := by pace [flush]
  exact ((narrow.and h).and g).imp fun ⟨⟨f,h⟩,g⟩ =>
    (abs_sub_comm ..).trans_le ((f p h).trans g)

lemma Station.light (h : Station p) : Pan.Null (sep p) := by
  have g : Often (0 ≤ Pan.mass (sep p) ∧ Pan.mass (sep p) ≤ exp (-ε*T)) :=
    h.sound.imp fun g => ⟨Pan.mass_nonneg _,g.mass⟩
  unfold Pan.Null
  pace [g,pos,ft]

lemma Station.active (h : Station p) : Often (L.K.frob p ∈ L.D.H) := by
  have g : Often (log (ℓ p).val ≤ H ∧ 2 ≤ ((ℓ p).val:ℝ)) :=
    h.sound.imp fun g => ⟨g.letters.2, by exact_mod_cast (ℓ p).property.two_le⟩
  have f : Often (phaseLag < ((ℓ p).val:ℝ)⁻¹) := by pace [kt,g,hH]
  pulse [g,f,h.sound,world.valid] with g f s w
  rw [← pow_one (L.K.frob p)]
  apply w.plus (d := M.d) (by decide)
  intro zero
  have x : (((ℓ p).val:ℝ)⁻¹) ≤ |(1:ℝ)| / 2 := by
    rw [abs_one,← one_div]; exact one_div_le_one_div_of_le (by norm_num) g.2
  have ht := s.hit
  rw [tone,zero,zero_mul,mul_zero,AddCircle.coe_zero,dist_zero_left,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr,
    abs_of_nonneg (by positivity)] at ht
  · exact f.not_ge ht
  · rwa [abs_of_nonneg (by positivity)]

lemma pick_station {bad : ∀ [Tick], Finset Nat.Primes} (h : Pan.Null bad) :
    ∃ p : ∀ [Tick], Nat.Primes, Station p ∧ Often (p ∉ bad) := by
  obtain ⟨p,g⟩ := Pan.pick (h.diff thick)
  exact ⟨p,g.imp fun h => (mem_sdiff.mp h).1,g.imp fun h => (mem_sdiff.mp h).2⟩

lemma many_stations {bad : ∀ [Tick], Finset Nat.Primes} (h : Pan.Null bad)
    {c : ∀ [Tick], ℕ} (m : Moderate fuel (glim ↑c)) :
    ∃ Q : ∀ [Tick], Fin c → Nat.Primes, Often
      ((∀ i, Q i ∈ cohort ∧ Q i ∉ bad) ∧ Function.Injective (ℓ ∘ Q)) := by
  have z : Often (c * exp (-ε*T) < Pan.mass (cohort \ bad)) := by
    have g : Often (0 ≤ Pan.mass (cohort \ bad)) := .pure (Pan.mass_nonneg _)
    have t := h.diff thick
    unfold Pan.Null at t
    pace [g,t,m,pos,ft]
  suffices g : Often (∃ Q : Fin c → Nat.Primes,
      (∀ i, Q i ∈ cohort ∧ Q i ∉ bad) ∧ Function.Injective (ℓ ∘ Q)) from g.choose
  pulse [z,sounds] with z s
  let I := (cohort \ bad).image ℓ
  choose q hq eqt using show ∀ i : I, ∃ q ∈ cohort \ bad, ℓ q = i from
    fun i => mem_image.mp i.property
  have good i := mem_sdiff.mp (hq i)
  have sound i := s _ (good i).1
  have sub : cohort \ bad ⊆ univ.biUnion (fun i => sep (q i)) := by
    intro p hp
    let i : I := ⟨ℓ p,mem_image_of_mem _ hp⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _, (sound i).catches p (mem_sdiff.mp hp).1 (eqt i).symm⟩
  have lt : c * exp (-ε*T) < Fintype.card I * exp (-ε*T) :=
    z.trans_le <| (Pan.mass_mono sub).trans <| (Pan.mass_biUnion ..).trans <| by
      simpa [nsmul_eq_mul] using sum_le_sum (fun i (_ : i ∈ univ) => (sound i).mass)
  obtain ⟨e⟩ : Nonempty (Fin c ↪ I) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact_mod_cast ((mul_lt_mul_iff_left₀ (exp_pos _)).mp lt).le)
  refine ⟨q ∘ e,fun i => good (e i), fun i j g => e.injective (Subtype.ext ?_)⟩
  exact (eqt _).symm.trans (g.trans (eqt _))

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
