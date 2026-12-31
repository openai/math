module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fountain

/-!
# Invariance of sale rates on orbits

The basin depth can be held **unchanged** upon transporting the center
and plaque together. Thanks to stabilizer Haar conjugation,
this applies to the exact census rank as well. Thus we may fix a sale
rate at one center per orbit and propagate it.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall

section Frame

open MulOpposite
variable {R : Roster} {S : Shape R}

private lemma ttm (y : S.Coast) (i j) : (y.traj j).traj i = y.traj (i*j) :=
  funext fun _ => (Ground.traj_mul ..).symm

private lemma tt1 (y : S.Coast) : y.traj 1 = y :=
  funext fun _ => Ground.traj_one ..

private lemma conj (y : S.Coast) (j k) :
    k ∈ (y.traj j).stab ↔ j⁻¹*k*j ∈ y.stab := by
  rw [Shape.Coast.mem_stab,Shape.Coast.mem_stab,ttm,mul_assoc]
  constructor
  · intro h
    rw [← ttm,h,ttm,inv_mul_cancel,tt1]
  · intro h
    have hh := congrArg (fun z => z.traj j) h
    simpa only [ttm,mul_inv_cancel_left] using hh

private lemma conjReal [J.HaveValid] (y : S.Coast) (j) :
    R.Haar.real ((y.traj j).stab : Set _) = R.Haar.real (y.stab : Set _) := by
  have e : ((y.traj j).stab : Set _) =
      (j⁻¹ * ·) ⁻¹' ((· * j) ⁻¹' (y.stab : Set _)) := Set.ext (conj y j)
  rw [e]
  rw [MeasureTheory.Measure.real,MeasureTheory.Measure.real,
      MeasureTheory.measure_preimage_mul,MeasureTheory.measure_preimage_mul_right]

variable {D : Setting R}

private def roll (b : Basin D S) (j : R.JAll) : Basin D S :=
  { b with y := b.y.traj j, U := (op j • ·) ⁻¹' b.U }

private lemma valid {b : Basin D S} (h : b.Valid) (j) : (roll b j).Valid :=
  { h with
    large := D.plaques.trans h.large j
    fixed := by
      intro k hk
      have h' := h.fixed _ ((conj b.y j k).1 hk)
      ext d
      change op j • op k • d ∈ b.U ↔ op j • d ∈ b.U
      have e := Set.ext_iff.1 h' (op j • d)
      rw [Set.mem_preimage,← mul_smul,← op_mul,← mul_assoc, mul_inv_cancel_left] at e
      rwa [← mul_smul,← op_mul] }

private lemma rank [J.HaveValid] {b : Basin D S} (h : b.Valid) (j) :
    (roll b j).censusRank = b.censusRank := by
  ext
  simp only [Basin.censusRank,Basin.rank,Basin.mass,roll,D.plaques.invariant h.large,conjReal]

variable {F : FieldOver R.toGround} {C C' : Scene S F}

private lemma cross {x : C.Strings} {y : C'.Strings} {s}
    (h : Scene.CrossNear s x y) (j : R.JAll) : Scene.CrossNear s (j • x) (j • y) :=
  ⟨fun i k => (h.lat i k).smul (.refl ..), h.aux⟩

private lemma hit (b : Basin D S) (j) (x : C.Strings) (d s) :
    (roll b j).Hit x d s ↔ b.Hit x d s := by
  simp only [Basin.Hit, roll, Set.mem_preimage, Shape.Coast.radio_traj,← mul_smul,
    ← op_mul]
  constructor
  · rintro ⟨k,hk,hx⟩
    exact ⟨k*j,hk,by simpa [mul_smul] using cross hx j⁻¹⟩
  · rintro ⟨k,hk,hx⟩
    exact ⟨k*j⁻¹,by simpa using hk,by simpa [mul_smul] using cross hx j⟩

private lemma height (b : Basin D S) (j) (x : C.Strings) (d) :
    (roll b j).height x d = b.height x d := by
  simp only [Basin.height,hit]
  rfl

private def stalk (y : S.Coast) : S.Coast :=
  (Set.range_nonempty y.traj).some

private lemma hasStalk (y : S.Coast) : stalk y ∈ Set.range y.traj :=
  (Set.range_nonempty y.traj).some_mem

private lemma stalk_eq (y : S.Coast) (j) : stalk (y.traj j) = stalk y := by
  have h : Set.range (y.traj j).traj = Set.range y.traj :=
    Set.Subset.antisymm
      (by rintro _ ⟨k,rfl⟩; exact ⟨_,(ttm ..).symm⟩)
      (by rintro _ ⟨k,rfl⟩; exact ⟨k*j⁻¹,by simp [ttm]⟩)
  unfold stalk
  congr

end Frame

@[expose] public section

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

structure Rise.Jet (g : Rise l Unit) (c : Census) where
  rate : (g.shape g.base).Coast → Set S.clock.Color → ℝ
  pos : ∀ y K, 0 < rate y K
  sell : ∀ {D : Diadem g} {k : Crown D}, c.accept k → (∃ z, D.Fits z) →
    ∀ {b : Basin D.A.D (g.shape g.base)}, b.Valid → b.Mild (D.A.depth/4) →
      ∀ {τ}, 0 < τ → (∀ i j, τ ≤ b.w i j) →
        ∃ (e : k.province.O.Fee), ∃ Z,
          GeoBond k.province.O Z b.cap (fun _ => b.censusRank) e ∧
          (∀ {K}, g.DyeRadius K → ∀ t ∈ K, ∀ i, ∀ y ∈ Set.Icc 0 (rate b.y K * τ),
            Z (S.clock.ink i t) y) ∧
          (∀ {z}, D.Fits z → ∀ x : (g.solo z).Pair, e (k.province.site _ x) =
            b.height (C := g.scene g.base z)
              (Rise.strings g.base (fun _ => x)) (Rise.label (fun _ => x)))

lemma Census.Fountain.smooth [J.HaveValid] {c : Census}
    (fc : c.Fountain) (g : Rise l Unit) (o : g.Ordinary) :
    ∃ r : g.Jet c, ∀ y j K, r.rate (Shape.Coast.traj y j) K = r.rate y K := by
  obtain ⟨rate,pos,sell⟩ := fc g o
  refine ⟨⟨fun y => rate (stalk y), fun _ => pos _, ?_⟩,
    fun y j => by change ∀ _, rate (stalk (y.traj j)) _ = _; rw [stalk_eq]; intro; rfl⟩
  intro D k ok dry b hb mild τ ht hw
  obtain ⟨j,hj⟩ := hasStalk b.y
  obtain ⟨e,Z,geo,h,fee⟩ := sell ok dry (valid hb j) mild ht hw
  rw [rank hb j] at geo
  rw [← hj]
  refine ⟨e,Z,geo,h,?_⟩
  intro z hz x
  exact (fee hz x).trans (height ..)

/-- Uniform rates even across orbits. -/
def Census.Geyser (c : Census) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} (g : Rise l Unit), g.Ordinary →
      ∃ r : g.Jet c, ∀ y z K, r.rate y K = r.rate z K

end

end OAI.NumberTheory.Langlands.LatticeModifications
