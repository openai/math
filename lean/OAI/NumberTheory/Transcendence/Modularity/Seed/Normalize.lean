module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Splice
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Art
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite

/-!
# Reduction of WeakLift to normalized candidates with spliced modular seed

Quadratic untwisting at a scalar-type inertia place q≠p. The quadratic
character extends to ℤq-units; we twist in parallel on the two sides,
via the q-adic cyclotomic character and via the corresponding idèle
character.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology
open Nat (Primes)

variable {p q : Primes}

variable {x : GR GQ ℤ_[p]} {a : Primes → ℤ}

class NormalLift : Prop where
  lift {p : Primes} {x : GR GQ ℤ_[p]} {a : Primes → ℤ} (hx : Normal x a)
    {s : GR GQ (OBar p)} {f : NF 0} (hs : Splice x s f) : WeaklyModular a

lemma weaklyModular_iff : WeaklyModular a ↔
    ∃ f : NF 0, ∀ᶠ q in cofinite, f.T q = a q ∧ f.S q = 1 := by
  simp only [MixedTate.Modular.Weight.Newform.S, pow_zero, one_mul]
  exact MixedTate.Modular.Weight.two.symm.exists_congr_left

lemma good_twist {r : Res p} (h : r.Good)
    {χ : GQ →* (ZMod p)ˣ} (hc : Continuous χ) (hs : ∀ g, χ g ^ 2 = 1) :
    Res.Good (r.twist χ) := by
  have hd : (r.twist χ).det = cycMod p :=
    MonoidHom.ext fun g ↦ by rw [GR.det_twist, hs, one_mul, h.det_cyc]
  refine ⟨GR.continuous_twist h.continuous hc, hd, h.absIrr.twist χ, ?_, h.small,
    h.strong.twist (χ.comp _)⟩
  intro he
  have hneg : (-1 : ZMod p) = 1 := by
    change (-1 : (ZMod p)ˣ).val = 1
    rw [← cycMod_conjQ, ← hd, GR.det_apply, he, Units.val_one, Matrix.det_one]
  have hone : χ conjQ = 1 := by
    apply Units.ext
    rcases sq_eq_one_iff.mp (show (χ conjQ).val ^ 2 = 1 from
        congrArg Units.val (hs conjQ)) with e|e
    · exact e
    · exact e.trans hneg
  rw [GR.twist_apply, hone, map_one, one_mul] at he
  exact h.conj_ne_one he

namespace Shift

variable (θ : ℤ_[q]ˣ →* ℤˣ)

def gal : GQ →* ℤˣ := θ.comp (cycQ q)

def padic (p : Primes) : GQ →* ℤ_[p]ˣ :=
  (Units.map (Int.castRingHom _).toMonoidHom).comp (gal θ)

lemma sq_val (g) : (gal θ g).val ^ 2 = 1 := by
  rcases Int.units_eq_one_or (gal θ g) with e|e <;> simp [e]

lemma padic_val (g) : (padic θ p g).val = (gal θ g).val := rfl

lemma padic_sq (g) : padic θ p g ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, padic_val, ← Int.cast_pow, sq_val, Int.cast_one, Units.val_one]

lemma inertia_ne {l : Primes} (hne : l ≠ q) {g : GQp l} (hg : g ∈ inertia l) :
    padic θ p (loc l g) = 1 := by
  have : cycQ q (loc l g) = 1 := cycQ_inertia _ hg (fun e ↦ hne (Subtype.ext e))
  simp [padic, gal, this]

def seq (a : Primes → ℤ) (l : Primes) : ℤ :=
  (gal θ (FrobQ l)).val * a l

lemma seq_seq : seq θ (seq θ a) = a := by
  funext l
  rw [seq, seq, ← mul_assoc, ← sq, sq_val, one_mul]

lemma candidate (hc : Continuous θ) (hx : x.Candidate a) :
    (x.twist (padic θ p)).Candidate (seq θ a) := by
  have hp : Continuous (padic θ p) :=
    (continuous_of_discreteTopology
      (f := Units.map (Int.castRingHom ℤ_[p]).toMonoidHom)).comp (hc.comp (continuous_cycQ _))
  refine ⟨GR.continuous_twist hx.continuous hp, ?_, ?_, ?_, ?_, ?_⟩
  · exact MonoidHom.ext fun g ↦ by rw [GR.det_twist, padic_sq, one_mul, hx.det_cyc]
  · filter_upwards [hx.unram, eventually_cofinite_ne q] with l hu ne
    rw [GR.loc_twist]
    exact hu.twist fun _ hg ↦ inertia_ne θ ne hg
  · filter_upwards [hx.tr_frob] with l he
    rw [GR.tr_twist, padic_val, he, seq, Int.cast_mul]
  · filter_upwards [hx.hasse] with l hh
    rw [seq, mul_pow, sq_val, one_mul]
    exact hh
  · rw [GR.reduce, GR.map_twist]
    refine good_twist hx.good ((Units.continuous_map continuous_toZMod).comp hp) (fun g ↦ ?_)
    rw [MonoidHom.comp_apply, ← map_pow, padic_sq, map_one]

lemma weaklyModular [Packets] (hc : Continuous θ) (ha : WeaklyModular a) :
    WeaklyModular (seq θ a) := by
  -- form idèle character using inverse unit part
  let τ : Ifd →* ℤˣ := (θ.comp ((Ifd.coord q).comp Ifd.unit))⁻¹
  have hτ : Continuous τ :=
    (hc.comp ((Ifd.continuous_coord _).comp Ifd.continuous_unit)).inv
  let χ := ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp τ
  have hχ : IsLocallyConstant χ := fun S ↦
    (isOpen_discrete ((fun z : ℤˣ ↦ (z.val : ℂ)) ⁻¹' S)).preimage hτ
  have hr (y : ℚˣ) (hy : 0 < y.val) : χ (Ifd.rat y) = 1 := by simp [χ, τ, Ifd.unit_rat hy]
  obtain ⟨f,hf⟩ := weaklyModular_iff.mp ha
  obtain ⟨f', -, -, hf'⟩ := f.exists_twist χ hχ hr
  refine weaklyModular_iff.mpr ⟨f', ?_⟩
  filter_upwards [hf, hf', eventually_cofinite_ne q] with l he he' ne
  have e : χ (Ifd.single l (GLq.πq l)) = (gal θ (FrobQ l)).val := by
    have eu :
        Ifd.coord q (Ifd.unit (Ifd.single l (GLq.πq l)))⁻¹ = cycQ q (FrobQ l) := by
      apply Units.ext
      rw [Ifd.val_coord, Ifd.unit_prime_inv l ne.symm, cycQ_FrobQ ne]
    rw [gal, MonoidHom.comp_apply θ, ← eu, map_inv, map_inv]
    rfl
  rw [he'.1, he'.2, he.1, he.2, e, ← Int.cast_pow, sq_val,
    seq, Int.cast_mul, Int.cast_one, mul_one]
  exact ⟨rfl,rfl⟩

lemma neighbors [Packets] (hc : Continuous θ) (hn : x.HasNeighbors) :
    (x.twist (padic θ p)).HasNeighbors := by
  intro S hS n
  obtain ⟨y,b,hy,hm,er,en⟩ := hn S hS n
  refine ⟨_,_,candidate θ hc hy, weaklyModular θ hc hm, ?_, fun l hl g ↦ ?_⟩
  · unfold GR.reduce at er
    simp only [GR.reduce, GR.map_twist, er]
  · rw [GR.loc_twist, GR.loc_twist, GR.tr_twist, GR.tr_twist,
      map_mul, map_mul, en _ hl]

lemma clear_ne {l : Primes} (ne : l ≠ q) (hc : Clear (x.loc l)) :
    Clear ((x.twist (padic θ p)).loc l) := by
  have e {g} (hg : g ∈ inertia l) :
      ((x.twist (padic θ p)).loc l).tr g = (x.loc l).tr g := by
    rw [GR.tr_loc, GR.tr_twist, inertia_ne θ ne hg, Units.val_one, one_mul, GR.tr_loc]
  exact fun hl g hg ↦ (e hg).trans (hc (fun g hg ↦ by rw [← e hg, hl g hg]) g hg)

end Shift

lemma exists_shift [LocalKW] (hx : Base (x.loc q)) (hn : ¬Clear (x.loc q)) :
    ∃ θ : ℤ_[q]ˣ →* ℤˣ, Continuous θ ∧ Clear ((x.twist (Shift.padic θ p)).loc q) := by
  have hl : Light (x.loc q) := of_not_not fun h ↦ hn (fun l ↦ (h l).elim)
  obtain ⟨ψ,hc,he,ht⟩ := hx.light_character hl
  obtain ⟨θ,hθ,e⟩ := exists_cyc_inertia_char' ψ hc (fun s g g' h ↦ by
    rw [show g' = MulAut.conjNormal s g from Subtype.ext h, he])
  refine ⟨θ,hθ,fun _ g hg ↦ ?_⟩
  have eg : ψ ⟨g,hg⟩ = Shift.gal θ (loc q g) := by
    rw [e, Shift.gal, MonoidHom.comp_apply, cycQ_loc]
  rw [GR.tr_loc, GR.tr_twist, ← GR.tr_loc, Shift.padic_val, ← ht ⟨g,hg⟩, eg]
  rw [mul_comm _ (2 * _), mul_assoc, ← sq, ← Int.cast_pow, Shift.sq_val, Int.cast_one, mul_one]

lemma lift_normalize [LocalKW] [Packets] [NormalLift] [Splicing]
    (hx : x.Candidate a) (hn : p.val ≠ 2 → x.HasNeighbors)
    (S : Finset Primes) (hS : ∀ q ∉ S, q ≠ p → Clear (x.loc q)) : WeaklyModular a := by
  classical
  induction S using Finset.induction_on generalizing x a with
  | empty =>
    have hc : Normal x a := ⟨hx, by simpa using hS⟩
    obtain ⟨s,f,hs⟩ := Splicing.build hc hn
    exact NormalLift.lift hc hs
  | @insert q S _ ih =>
    by_cases he : q ≠ p → Clear (x.loc q)
    · refine ih hx hn fun l hl ↦ ?_
      obtain rfl|ne := eq_or_ne l q
      · exact he
      exact hS l (by simp [ne,hl])
    push Not at he
    obtain ⟨θ,hθ,hc⟩ := exists_shift (base_of_candidate hx he.1) he.2
    rw [← Shift.seq_seq θ (a := a)]
    refine Shift.weaklyModular θ hθ (ih (Shift.candidate θ hθ hx)
      (fun hp ↦ Shift.neighbors θ hθ (hn hp)) fun l hl hne ↦ ?_)
    obtain rfl|ne := eq_or_ne l q
    · exact hc
    exact Shift.clear_ne θ ne (hS l (by simp [ne,hl]) hne)

theorem assemblyStepLift [LocalKW] [Packets] [NormalLift] [Splicing] : WeakLift := by
  intro p x a hx hn
  have hf : {q | ¬(x.loc q).Unram}.Finite := hx.unram
  refine lift_normalize hx hn hf.toFinset fun q hq _ ↦ (light_of_unram ?_).2
  simpa using hq

end OAI.NumberTheory.Transcendence.Modularity.Seed
