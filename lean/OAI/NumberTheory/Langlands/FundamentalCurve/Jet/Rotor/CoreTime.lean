module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.OneBeat.ReturnBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-!
# Time spacing and restoration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {e : P.Eval p} {w x y : ℝ} {z z' : TimeGroup G}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "T" => t.T w
local notation:max "J" f:arg => jet l m port w f C Y
local notation:max "D" f:arg => port.D l w f C
local notation:max "S" => port.S t w
local notation:max "sp" => P.sp p x y (C.tensor (port.S t w))

variable (hp : p ∈ t.uses)
include hp

omit h hp [Ambient R] in
private theorem unique {u : t.Label Unit} (ht : t.Valid) (hu : u.Valid)
    (hp : p ∈ t.uses) :
    u.ValidAt p (fun _ => ()) := by
  have empty (B w x y) : u.spCell p B w x y ∅ = ⊥ := by
    unfold Tape.Label.spCell
    rw [hu.cell_empty,ht.places.sp_bot hp]
  have top (B w x y) : u.spCell p B w x y Set.univ = ⊤ := by
    unfold Tape.Label.spCell
    rw [hu.cell_univ,ht.places.sp_top hp]
  have cases (a : Set Unit) : a = ∅ ∨ a = Set.univ := by
    by_cases h : () ∈ a
    · exact Or.inr (Set.eq_univ_of_forall fun _ => h)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ => h)
  refine ⟨ht,hu,hp,⟨?_,?_⟩⟩
  · intro _ _ _ _ a _ _
    rcases cases a with rfl|rfl <;> simp [empty]
  · intro _ _ _ _ _ _ a _ _ _
    rcases cases a with rfl|rfl <;> simp [empty, top]

variable [EvalRank] [TangentAPI]

theorem short_time (hz : CoreStab m p e z) (short : |z.1.toAdd| < logPrime p) :
    z.1 = 1 := by
  let φ : G →ₜ* Unit := 1
  have surj : Function.Surjective φ := fun _ => ⟨1,rfl⟩
  have eq : ((z.1,()) : TimeGroup Unit) = 1 := by
    apply OneBeat.short e (unique h.setup.tape (h.setup.label.post φ surj) hp) short
    intro f
    rw [h.setup.label.kernel_post h.setup.tape φ surj,h.setup.label.kernel_post h.setup.tape φ surj]
    exact h.kernel hz (logPrime_pos p).le (f.pull φ)
  exact congrArg Prod.fst eq

theorem time (hz : CoreStab m p e z) : ∃ j : ℤ, z.1.toAdd = j * logPrime p := by
  obtain ⟨g,hg⟩ := h.pitch_exists hp e
  obtain ⟨j,lo,hi⟩ := pitch_reduce (p := p) z g
  have k : z / pitch p g ^ j ∈ h.stab hp e :=
    (h.stab hp e).div_mem hz ((h.stab hp e).zpow_mem hg j)
  have q := congrArg Multiplicative.toAdd
    (h.short_time hp k (by rwa [abs_of_nonneg lo]))
  exact ⟨j,by simpa [pitch,zsmul_eq_mul,sub_eq_zero] using q⟩

theorem spaced (visible : CoreVisible m p e) : Spaced p (h.stab hp e) := by
  rintro ⟨u,g⟩ hz short
  have eq : u = 1 := h.short_time hp hz short
  subst u
  exact Prod.ext rfl (visible g hz)

theorem restore (visible : ∀ e, CoreVisible m p e) :
    ∃ g, Continuous g ∧ l.LocalAt p g := by
  obtain ⟨g,rule,cont,_⟩ := h.recov.extract p hp (h.stab hp) (fun _ _ _ hit => h.of_match hit)
    (fun e => h.spaced hp (visible e))
  exact ⟨g,cont,rule⟩

theorem local_iff [T2Space G] {g} (rule : l.LocalAt p g) :
    CoreStab m p e z ↔ z ∈ Subgroup.zpowers (pitch p (g e)) := by
  have spaced : Spaced p (h.stab hp e) :=
    fun _ hz short => OneBeat.short e ⟨h.setup.tape,h.setup.label,hp,rule⟩ short
      (h.kernel hz (logPrime_pos p).le)
  rw [← spaced.eq_zpowers (h.local_pitch hp rule)]
  rfl

end Rotor

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
