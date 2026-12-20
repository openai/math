module

public import OAI.NumberTheory.RankCircuits.Aero.Asset

/-! # Maps, stocks and scalar supply -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A B C : Type} [Field K] {P : Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]

section
variable (g : A →ₐ[K] B)

def on (x : Asset P A) : Asset P B := mint P (x.dev.map g)

private lemma run_on (R) (x : Asset P A) :
    run R (on g x) = run (R.map fun l => l.comp g.toLinearMap) x :=
  calc
    _ = run (R.map fun l => l.comp g.toLinearMap) (mint P x.dev) := by
      rw [on,run_mint,run_mint]
      rfl
    _ = _ := by rw [mint_dev]

private lemma on_mint (D) :
    on g (mint P D) = mint P (D.map g) := by
  apply asset_ext
  intro R
  rw [run_on,run_mint,run_mint]
  rfl

/-- Mapping signal algebras. -/
def issue : Asset P A →+o Asset P B where
  toFun := on g
  monotone' := fun _ _ h => asset_le fun R => by
    rw [run_on,run_on]
    exact run_le_run _ h
  map_zero' := by
    rw [← mint_zero,on_mint,← mint_zero]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_one g) (fun _ => rfl)
  map_add' x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    rw [← mint_prod, on_mint, on_mint, on_mint, ← mint_prod]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_mul g ..) (fun _ => rfl)

@[simp] lemma issue_mint (D) :
    issue g (mint P D) = mint P (D.map g) :=
  on_mint ..


lemma issue_issue (h : B →ₐ[K] C) (x : Asset P A) :
    issue h (issue g x) = issue (h.comp g) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  simp only [issue_mint]
  rfl

@[simp] lemma issue_coin (c) :
    issue (P := P) g (coin c) = coin c := by
  change issue g (mint P _) = mint P _
  rw [issue_mint]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_one g) (fun _ => rfl)

lemma charge_issue (L) (x : Asset P A) :
    charge L (issue g x) = charge (L.comp g.toLinearMap) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [issue_mint,charge_mint,charge_mint]
  rfl

end

lemma run_scalar (R : Reader S K A) (D : Device S K) :
    run R (mint P (D.map (algebraMap K A))) = run (P := P) R 0 + P.worth D := by
  rw [← mint_zero, run_mint, run_mint, ← P.prod]
  refine P.iso (.prodCongr (Equiv.prodPUnit _).symm (.refl _))
    (fun _ _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
  · intro p
    change (R.val p.1) ((algebraMap K A) (D.val p.2)) = _ * D.val p.2
    rw [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,mul_comm]
    rfl
  · simp


lemma scalar_eq (A : Type) [CommSemiring A] [Algebra K A] {D : Device S K}
    {c : ℝ} (h : P.worth D = c) :
    mint P (D.map (algebraMap K A)) = coin c :=
  asset_ext fun R => by rw [run_scalar,h,← zero_add (coin c),run_coin]

lemma scalar_le (A : Type) [CommSemiring A] [Algebra K A] {D : Device S K}
    {c : ℝ} (h : P.worth D ≤ c) :
    mint P (D.map (algebraMap K A)) ≤ coin c :=
  asset_le fun R => by
    rw [run_scalar,← zero_add (coin c),run_coin]
    gcongr

/-- An asset the owner can freely copy and erase. -/
structure Stock (x : Asset P A) : Prop where
  pos : 0 ≤ x
  clone : x + x ≤ x

variable {x y z : Asset P A}

lemma stock_zero : Stock (0 : Asset P A) := ⟨le_rfl,(zero_add _).le⟩

lemma Stock.add (hx : Stock x) (hy : Stock y) : Stock (x+y) :=
  ⟨add_nonneg hx.pos hy.pos, by rw [add_add_add_comm]; exact add_le_add hx.clone hy.clone⟩

lemma Stock.issue (hx : Stock x) (g : A →ₐ[K] B) : Stock (issue g x) :=
  ⟨by simpa using OrderHomClass.monotone (Aero.issue g) hx.pos,
   by simpa using OrderHomClass.monotone (Aero.issue g) hx.clone⟩


lemma Stock.combine (hx : Stock x) (hy : y ≤ x) (hz : z ≤ x) : y + z ≤ x :=
  (add_le_add hy hz).trans hx.clone

lemma Stock.free (hx : Stock x) (hy : Stock y) (hs : y ≤ x) : x + y = x :=
  le_antisymm (hx.combine le_rfl hs) (le_add_of_nonneg_right hy.pos)

variable {I : Type*} {s : Finset I} {f : I → Asset P A}

lemma stock_sum (h : ∀ i ∈ s, Stock (f i)) : Stock (∑ i ∈ s, f i) := by
  constructor
  · exact Finset.sum_nonneg fun i hi => (h i hi).pos
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (h i hi).clone

lemma Stock.gather (hx : Stock x) (h : ∀ i ∈ s, f i ≤ x) : ∑ i ∈ s, f i ≤ x := by
  induction s using Finset.induction_on with
  | empty => simpa using hx.pos
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact hx.combine h.1 (ih h.2)
