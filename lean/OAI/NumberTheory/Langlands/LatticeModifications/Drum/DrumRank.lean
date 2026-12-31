module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumStaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Rank costs of extras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum


open Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

variable (d : Drum S I) (r : Station I l y) (P : Reserve)
    (A : Badges) (t : d.Tape A) (i : I) {U : UFrame I}

lemma thread_prod (f : Micro → ℝ → ℝ) :
    ∏ u, f (d.atMicro r P A t i u) (d.pitch r P A t i u) =
    f (d.micro r i) 0 ^ t.length * ∏ b : A, ∏ j ∈ (P.bits b).leaves (r.micro i b),
      f (r.micro i b) ((r.micro i b).fee ((r.s i).score b) j) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl (fun b _ => ?_))
  · change ∏ _ : Fin t.length, f (d.micro r i) 0 = _
    simp
  · exact Finset.prod_attach _ (fun j => f (r.micro i b) ((r.micro i b).fee ((r.s i).score b) j))

def quota : ℝ := d.stretch r i (r.quota P A i) t.length

def lot : ℝ := (d.micro r i).leafTail 0 ^ t.length * r.lot P A i

lemma quota_eq : d.quota r P A t i =
    ∏ u, (d.atMicro r P A t i u).tail * exp (-d.pitch r P A t i u) := by
  rw [thread_prod d r P A t i (fun m s => m.tail * exp (-s))]
  rw [neg_zero, exp_zero, mul_one, quota, stretch_eq, Station.quota]
  simp_rw [TrimBits.quota_eq]

lemma lot_eq : d.lot r P A t i =
    ∏ u, (d.atMicro r P A t i u).leafTail (d.pitch r P A t i u) :=
  (d.thread_prod r P A t i Micro.leafTail).symm

lemma lot_le : d.lot r P A t i ≤ d.quota r P A t i := by
  rw [lot_eq, quota_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => Micro.leafTail_le ..)

lemma mills {m : I → Micro} (hm : BigMicro U m) :
    Tendsto (fun i => (m i).leafTail 0 / (m i).tail) U.f (𝓝 1) := by
  let w : TrimBits := ⟨true, ⊥⟩
  have h (n) : w.leaves n = {none} := by
    ext j
    cases j <;> simp [w]
  simpa [TrimBits.lot, TrimBits.quota_eq, h, Micro.fee] using hm.lot
    (s := fun _ => 0) (c := 0) (by simp) (fun _ => w)

lemma ratio (hr : r.Valid U A) (hd : d.Good r U t) :
    Tendsto (fun i => d.lot r P A t i / d.quota r P A t i) U.f (𝓝 1) := by
  have h : Tendsto (fun i =>
      ((d.micro r i).leafTail 0 / (d.micro r i).tail) ^ t.length) U.f (𝓝 1) := by
    by_cases ht : t = []
    · simp [ht]
    · have hb := hr.flight.big d.fast (Badges.mem_atSlot.mp (hd ht).fast.1).1
      simpa using (mills hb).pow t.length
  simpa [lot, quota, stretch_eq, div_pow, div_mul_div_comm] using h.mul (hr.lot P)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

section point

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def Loud (d : Drum S I) (r : Station I l y) (D : Vox R p C) (P : Reserve)
    (A : Badges) (t : d.Tape A) (i : I) (X : r.poses A i) : Prop :=
  ∀ u, (D.vibe (d.route r P A t i X u)).Taut (d.atChip r P A t i u)

variable {D : Vox R p C} (hD : D.RankLaw) (X : r.poses A i)
include hD

lemma cut_prod :
    rk (d.cut r D P A t i X) =
    ∏ u, rk (D.leaf (d.atChip r P A t i u) (d.route r P A t i X u) (d.pitch r P A t i u)) :=
  (congrArg rk (d.cut_eq r P A t i D X)).trans (hD.weave.weave _ _)

lemma rk_cut (hv : d.Loud r D P A t i X) :
    rk (d.cut r D P A t i X) = d.lot r P A t i := by
  rw [d.cut_prod r P A t i hD X, lot_eq]
  exact Finset.prod_congr rfl fun u _ => hD.rk_leaf _ _ _ (hv u)

lemma cut_le :
    rk (d.cut r D P A t i X) ≤ d.lot r P A t i := by
  rw [d.cut_prod r P A t i hD X, lot_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => rk_nonneg _) fun _ _ => hD.leaf_le ..

end point

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (q : Gears)

lemma mass_eq :
    (d.capsule r D q P A t).mass i = d.quota r P A t i := by
  rw [quota, r.quota_eq]
  rfl

lemma capsule_valid (hr : r.Valid U A) (hD : ∀ i, (D i).RankLaw) :
    (d.capsule r D q P A t).Valid U where
  mass_le := (hr.capsule_valid hD q P).mass_le.imp fun k h => by
    filter_upwards [h] with i hi
    simp only [capsule, stretch_eq]
    rw [mul_left_comm k]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  cut_le := by
    refine ⟨1, Eventually.of_forall fun i X => ?_⟩
    rw [one_mul, mass_eq]
    exact (d.cut_le r P A t i (hD i) X).trans (d.lot_le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
