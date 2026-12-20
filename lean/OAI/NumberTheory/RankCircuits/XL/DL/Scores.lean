module
public import OAI.NumberTheory.RankCircuits.XL.DL.Deck
public import OAI.NumberTheory.RankCircuits.XL.Sys.Tide
public import OAI.NumberTheory.RankCircuits.XL.Sys.Torsion

/-!
# Painted chords, reading the spectra and modulating
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North


variable {p q : Primes} {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
local notation "K" => QL p
local notation "ι" => algebraMap ℤ_[p] (QL p)

theorem over_tuned (c : G q → ℤ_[p]) (x : Tide p X) :
    x ∈ Wave.over K (tuned X c) ↔ x ∈ tuned _ (fun g => ι (c g)) := by
  simp_rw [Wave.mem_over,mem_tuned]
  rw [forall_comm]
  refine forall_congr' fun g => ?_
  rw [Wave.ink_smul]
  simp [bite,DFunLike.ext_iff]


namespace Harp

variable (A : Harp)

/-- Hypotheses for modulating between labels here. -/
structure Live (p : Primes) (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X] : Prop where
  away : p ∉ A.slots
  pure' : A.Pure ℤ_[p] X
  spills : Spills (A.space ℤ_[p] X)
  torsion : ∀ x ∈ A.space ℤ_[p] X, Floats p x
  split : SplitDeck A.kernel (A.deck ℤ_[p] X)

abbrev StringsAll := ∀ q : A.slots, Strings q

/-- The score submodule with specified points. -/
abbrev score (X : Type) [AddCommGroup X] [Module ℤ_[p] X]
    [DistribMulAction GA X] [SMulCommClass GA ℤ_[p] X]
    (S : A.StringsAll) (t : A.slots → ℤ_[p]) :=
  A.chordSpace X fun q => (S q).paint (QL p) (t q)

/-- A tuple of points admissible for projection to the score space. -/
def Heard (S : A.StringsAll) (t : A.slots → ℤ_[p]) : Prop :=
  ∀ q, (S q).Realized (ι (t q))

variable {A}
variable {S : A.StringsAll} {t u : A.slots → ℤ_[p]}

theorem Live.unit (h : A.Live p X) (q : A.slots) : IsUnit (q.val.val : ℤ_[p]) :=
  padic_isUnit_prime (ne_of_mem_of_not_mem q.prop h.away).symm


theorem Live.carries [AdSmooth X] (h : A.Live p X) (ht : A.Heard S t) :
    Spills (A.score X S t) := by
  have inj : Function.Injective (ι) := by
    rw [IsScalarTower.algebraMap_eq _ ℚ_[p]]
    exact (algebraMap ℚ_[p] K).injective.comp Subtype.val_injective
  simpa only [Spills,Nat.cast_smul_eq_nsmul] using A.chord_divides h.pure' h.split h.unit
    (fun q => (ht q).echo_descend inj)
    p.val (fun _ hx => h.spills.by_nonzero (NeZero.ne _) hx)

theorem score_congr (S : A.StringsAll) (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    {x : X} (z : p.val • x = 0) :
    x ∈ A.score X S t ↔ x ∈ A.score X S u := by
  by_cases m : x ∈ A.space ℤ_[p] X
  · let y : A.space ℤ_[p] X := ⟨x,m⟩
    rw [A.mem_chord_iff (x := y),A.mem_chord_iff (x := y)]
    exact forall_congr' fun q => (S q).choir_congr _ (con q)
      (by rw [Nat.cast_smul_eq_nsmul]; exact Subtype.ext z)
  · rw [mem_chord,mem_chord]
    simp [m]


/-- Transfer a quadratic relation between scores. -/
theorem Live.modulates [AdSmooth X] (h : A.Live p X)
    (ht : A.Heard S t) (hu : A.Heard S u) (con : ∀ q, (p.val : ℤ_[p]) ∣ t q - u q)
    (z : End ℤ_[p] X)
    (comm : ∀ (g : GA) x, z (g • x) = g • z x)
    (cubic : ∀ x ∈ A.score X S t, z (z (z x)) = p.val • z x)
    (quad : ∀ x ∈ A.score X S u, z (z x) = p.val • x) :
    ∀ x ∈ A.score X S t, z (z x) = p.val • x := by
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at cubic quad ⊢
  have nz : (p.val : ℤ_[p]) ≠ 0 := NeZero.ne _
  exact modulate (fun x hx => by
      obtain ⟨n,e⟩ := h.torsion x (A.chord_le _ hx)
      exact ⟨n,by rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,e]⟩)
    (fun _ => (h.carries ht).by_nonzero nz)
    (fun _ => (h.carries hu).by_nonzero nz)
    (fun _ => A.chord_map _ comm)
    (fun _ => A.chord_map _ comm)
    (fun _ e => score_congr S con (by rwa [Nat.cast_smul_eq_nsmul] at e))
    cubic quad


/-- A spectral component, with principal finite actions compatible
with the specified point vector. -/
structure Plays (A : Harp) (S : A.StringsAll) (B : Submodule K (Tide p X))
    (r : A.slots → K) : Prop where
  over : B ≤ Wave.over K (A.space ℤ_[p] X)
  principal (q : A.slots) : Principal q B
  accord (q : A.slots) : (S q).Accord (principal q).rep (r q)

namespace Plays

variable {B : Submodule (QL p) (Tide p X)} {r : A.slots → (QL p)}

theorem score_iff (b : A.Plays S B r) {x : B} :
    x.val ∈ Wave.over K (A.score X S t) ↔
      ∀ q, x ∈ choir (b.principal q).rep ((S q).paint K (ι (t q))) := by
  simp_rw [Wave.mem_over,score,mem_chord, and_iff_right (Wave.mem_over.mp (b.over x.prop) _)]
  rw [forall_comm]
  refine forall_congr' fun q => ?_
  rw [← Wave.mem_over,over_tuned]
  simp_rw [Strings.map_paint]
  exact (b.principal q).tuned_iff x

/-- Presence in a score with admissible labels forces point agreement. -/
theorem read_score (b : A.Plays S B r) (ht : A.Heard S t)
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) (w : x ∈ Wave.over K (A.score X S t)) (q) :
    r q = ι (t q) :=
  (b.accord q).point_of_choir (ht q)
    (x := ⟨x,hx⟩) (fun e => nx (congrArg Subtype.val e))
    (b.score_iff.mp w q)


theorem detects (b : A.Plays S B r) (h : A.Live p X)
    (q : A.slots) (x : B) (f : Flat (b.principal q).rep x) : x = 0 := by
  ext z
  have mem := Wave.mem_over.mp (b.over x.prop) z
  have ff := ((b.principal q).flat x).mp f
  have e := h.pure' q ⟨_,mem⟩ (((A.stage _ _ q).flat _).mpr (fun k hk =>
    DFunLike.congr_fun (ff k hk) z))
  exact congrArg Subtype.val e

theorem realizes (b : A.Plays S B r) (h : A.Live p X)
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) (q) :
    (S q).Realized (r q) :=
  (b.accord q).realized (x := ⟨x,hx⟩)
    (fun f => nx (congrArg Subtype.val (b.detects h _ _ f)))

/-- At matching points this component persists inside the score. -/
theorem sounds (b : A.Plays S B r) (h : A.Live p X) (e : ∀ q, r q = ι (t q))
    {x : Tide p X} (hx : x ∈ B) (nx : x ≠ 0) :
    ∃ y ∈ B, y ≠ 0 ∧ y ∈ Wave.over K (A.score X S t) := by
  have : Nontrivial B := ⟨⟨x,hx⟩,0,fun w => nx (congrArg Subtype.val w)⟩
  obtain ⟨y,ne,w⟩ := Strings.joint_paints b.accord
    (fun i j d => Principal.pair _ _ (fun h => d (Subtype.ext h))) (b.detects h)
  exact ⟨y.val,y.prop,fun k => ne (Subtype.ext k),b.score_iff.mpr (fun q => by rw [← e]; exact w q)⟩

end Plays

end Harp
end OAI.NumberTheory.RankCircuits.XL.DL
