module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ArithmeticGates
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget

/-!
# Pairs of operands and their arithmetic budgets

*p-adic Schanuel* §8. `Race` is a prescription through the cloud index
(selected before sampling, but possibly depending on other parameters).
Reserve variables I for all gates used before the final gates in
the operands (the "seed"). The final gates can use all of J.
This distinction is for the arc case; in the common cases there is
no problem just taking I = J. In applications we have a specified
injection from I to J (and compatible radii etc.).

We measure format by depth, template temperatures, power dimensions,
and separately dimensions through the cloud.
Charge budget conditions locally at each cloud index.
In the arc case use **two** budgets as in *p-adic Schanuel* L5506:
one for the seed (in variables I; thus *not* charged e.g. for
the arc variable), one for the whole prescription in J.
This means the combined budget covers the seed as well (after
extension to J). In a common case I = J just use the same
budget throughout.

Here we give predicates on seed and final parts separately so one
can also mix charges and formulate hypotheses including different
places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Matrix Filter

structure Race (I J K : Type) [Field K] where
  X : Reg ℕ
  lhs : Operand (Fleet I K) (Fleet J K) X
  rhs : Operand (Fleet I K) (Fleet J K) X

variable {I I' J J' K K' : Type} [Field K] [Field K']

/-- Sending a gate through a ring homomorphism, index by index. -/
def Fleet.via {ι : Type} (φ : Puiseux I K →+* Puiseux I' K') (X : Reg ι)
    (A : Fleet I K X) : Fleet I' K' X :=
  fun b => GeneralLinearGroup.map φ (A b)

theorem Script.fleet_map_via {ι : Type} (φ : Puiseux I K →+* Puiseux I' K')
    {X : Reg ι} (s : Script (Fleet I K) X) :
    (s.map (Fleet.via φ)).fleet = Fleet.via φ _ s.fleet := by
  funext b
  unfold fleet Fleet.via
  rw [denote_map, map_denote]

namespace Race

variable (r : Race I J K)

@[simp] def side : Bool → Operand (Fleet I K) (Fleet J K) r.X
  | false => r.lhs
  | true => r.rhs

def depth := max r.lhs.depth r.rhs.depth

def Format (L : ℕ) (B : ℝ) := ∀ u, (r.side u).Format L B

def Tepid (ℓ : Filter ℕ) (L : ℕ) (B : ℝ) := ∀ u, (r.side u).Tepid ℓ L B

lemma side_depth_le (u) : (r.side u).depth ≤ r.depth := by
  cases u
  · exact le_max_left ..
  · exact le_max_right ..

variable {r} {L : ℕ} {B B' : ℝ} {ℓ : Filter ℕ}

lemma Tepid.mono (h : r.Tepid ℓ L B) (hb : B ≤ B') : r.Tepid ℓ L B' :=
  fun u => Seed.Tepid.mono (h u) hb

lemma Format.tepid (h : r.Format L B) : r.Tepid ℓ L B :=
  fun u => Seed.Format.tepid (h u)

section

def AllSeed (r : Race I J K) (P : ∀ X : Reg ℕ, Fleet I K X → Prop) :=
  ∀ u, (r.side u).seed.All P

variable {P Q : ∀ X : Reg ℕ, Fleet I K X → Prop}

lemma AllSeed.imp (h : r.AllSeed P) (k : ∀ X g, P X g → Q X g) : r.AllSeed Q :=
  fun u => (h u).imp k

lemma allSeed_and :
    r.AllSeed (fun X g => P X g ∧ Q X g) ↔ r.AllSeed P ∧ r.AllSeed Q := by
  simp only [AllSeed, Seed.all_and, forall_and]

lemma eventually_allSeed {α : Type*} {l : Filter α}
    {p : α → ∀ X : Reg ℕ, Fleet I K X → Prop} :
    (∀ᶠ i in l, r.AllSeed (p i)) ↔ r.AllSeed (fun X g => ∀ᶠ i in l, p i X g) := by
  unfold AllSeed
  rw [Filter.eventually_all]
  simp only [Seed.eventually_all]

end

section

def AllFinal (r : Race I J K) (P : ∀ X : Reg ℕ, Fleet J K X → Prop) :=
  ∀ u, (r.side u).finalGate.All P

variable {P Q : ∀ X : Reg ℕ, Fleet J K X → Prop}

lemma AllFinal.imp (h : r.AllFinal P) (k : ∀ X g, P X g → Q X g) : r.AllFinal Q :=
  fun u => (h u).imp k

lemma allFinal_and :
    r.AllFinal (fun X g => P X g ∧ Q X g) ↔ r.AllFinal P ∧ r.AllFinal Q := by
  simp only [AllFinal, Script.all_and, forall_and]

lemma eventually_allFinal {α : Type*} {l : Filter α}
    {p : α → ∀ X : Reg ℕ, Fleet J K X → Prop} :
    (∀ᶠ i in l, r.AllFinal (p i)) ↔ r.AllFinal (fun X g => ∀ᶠ i in l, p i X g) := by
  unfold AllFinal
  rw [Filter.eventually_all]
  simp only [Script.eventually_all]

end

section

variable (r) (f : ∀ X : Reg ℕ, Fleet I K X → Fleet I' K' X)
  (g : ∀ X : Reg ℕ, Fleet J K X → Fleet J' K' X)

abbrev map : Race I' J' K' :=
  ⟨r.X, r.lhs.map f g, r.rhs.map f g⟩

@[simp] lemma X_map : (r.map f g).X = r.X := rfl
lemma lhs_map : (r.map f g).lhs = r.lhs.map f g := rfl
lemma rhs_map : (r.map f g).rhs = r.rhs.map f g := rfl

lemma side_map (u) : (r.map f g).side u = (r.side u).map f g := by cases u <;> rfl

@[simp] lemma depth_map : (r.map f g).depth = r.depth := by
  simp only [depth, Operand.depth_map]

@[simp] lemma tepid_map :
    (r.map f g).Tepid ℓ L B ↔ r.Tepid ℓ L B := by
  unfold Tepid
  refine forall_congr' fun u => ?_
  rw [side_map]
  exact Seed.fits_map _

@[simp] lemma allSeed_map (P) :
    (r.map f g).AllSeed P ↔ r.AllSeed (fun X a => P X (f X a)) := by
  unfold AllSeed
  refine forall_congr' fun u => ?_
  rw [side_map]
  exact Seed.all_map ..

@[simp] lemma allFinal_map (P) :
    (r.map f g).AllFinal P ↔ r.AllFinal (fun X a => P X (g X a)) := by
  unfold AllFinal
  refine forall_congr' fun u => ?_
  rw [side_map]
  exact Script.all_map ..

end

section
variable [Fintype I] [Fintype J] {f : ValuationType}

/-- One-index, evaluated budget on all seed and final gates. -/
def Rated (r : Race I J K) (b : ℕ) (p : Port I K f) (q : Port J K f) (t c : ℝ) :=
  (r.AllSeed fun _ g => p.Rated t c (g b)) ∧
  (r.AllFinal fun _ g => q.Rated t c (g b))

lemma Rated.mono {b : ℕ} {p : Port I K f} {q : Port J K f} {t c d : ℝ}
    (h : r.Rated b p q t c) (ht : 0 < t) (k : c ≤ d) :
    r.Rated b p q t d :=
  ⟨h.1.imp (fun _ _ h => h.mono ht k), h.2.imp (fun _ _ h => h.mono ht k)⟩

lemma eventually_rated {p : ℕ → Port I K f} {q : ℕ → Port J K f} {t c : ℕ → ℝ} :
    (∀ᶠ b in ℓ, r.Rated b (p b) (q b) (t b) (c b)) ↔
      (r.AllSeed fun _ g => ∀ᶠ b in ℓ, (p b).Rated (t b) (c b) (g b)) ∧
      (r.AllFinal fun _ g => ∀ᶠ b in ℓ, (q b).Rated (t b) (c b) (g b)) := by
  simp only [Rated, eventually_and, eventually_allSeed, eventually_allFinal]

end

/-! Coefficient budgets: ProfileBounds is the base condition, Carries has the
stronger archimedean summability. One can go from ProfileBounds to Carries
by paying the small geometric `swell` surcharge once per gate. -/

variable [NumberField K]

section
variable [Fintype I] {e : I → ℕ+}

def FundsSeed (r : Race I J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  r.AllSeed fun _ g => s.ProfileBounds (g b)

def CarriesSeed (r : Race I J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  r.AllSeed fun _ g => s.Carries (g b)

variable {b : ℕ} {s t : Puiseux.GrowthBudget K e}

lemma FundsSeed.swell (h : r.FundsSeed b s) : r.CarriesSeed b s.swell :=
  AllSeed.imp h fun _ _ h => h.swell

lemma CarriesSeed.funds (h : r.CarriesSeed b s) : r.FundsSeed b s :=
  AllSeed.imp h fun _ _ h => h.funds

lemma FundsSeed.up (h : r.FundsSeed b s) (le : s ≤ t) : r.FundsSeed b t :=
  AllSeed.imp h fun _ _ h => h.up le

lemma CarriesSeed.up (h : r.CarriesSeed b s) (le : s ≤ t) : r.CarriesSeed b t :=
  AllSeed.imp h fun _ _ h => h.up le

end

section
variable [Fintype J] {e : J → ℕ+}

def FundsFinal (r : Race I J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  r.AllFinal fun _ g => s.ProfileBounds (g b)

def CarriesFinal (r : Race I J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  r.AllFinal fun _ g => s.Carries (g b)

variable {b : ℕ} {s t : Puiseux.GrowthBudget K e}

lemma FundsFinal.swell (h : r.FundsFinal b s) : r.CarriesFinal b s.swell :=
  AllFinal.imp h fun _ _ h => h.swell

lemma CarriesFinal.funds (h : r.CarriesFinal b s) : r.FundsFinal b s :=
  AllFinal.imp h fun _ _ h => h.funds

lemma FundsFinal.up (h : r.FundsFinal b s) (le : s ≤ t) : r.FundsFinal b t :=
  AllFinal.imp h fun _ _ h => h.up le

lemma CarriesFinal.up (h : r.CarriesFinal b s) (le : s ≤ t) : r.CarriesFinal b t :=
  AllFinal.imp h fun _ _ h => h.up le

end

variable [Fintype J] {e : J → ℕ+}

/-- Combined budget. Typically φ is renaming by the injection I ↪ J. -/
def ProfileBounds (r : Race I J K) (φ : Puiseux I K →+* Puiseux J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  (r.AllSeed fun _ g => s.ProfileBounds (GeneralLinearGroup.map φ (g b))) ∧
    r.FundsFinal b s

def Carries (r : Race I J K) (φ : Puiseux I K →+* Puiseux J K) (b : ℕ) (s : Puiseux.GrowthBudget K e) :=
  (r.AllSeed fun _ g => s.Carries (GeneralLinearGroup.map φ (g b))) ∧
    r.CarriesFinal b s

variable {φ : Puiseux I K →+* Puiseux J K} {b : ℕ} {s t : Puiseux.GrowthBudget K e}

lemma ProfileBounds.swell (h : r.ProfileBounds φ b s) : r.Carries φ b s.swell :=
  ⟨h.1.imp (fun _ _ h => h.swell), h.2.swell⟩

lemma Carries.funds (h : r.Carries φ b s) : r.ProfileBounds φ b s :=
  ⟨h.1.imp (fun _ _ h => h.funds), h.2.funds⟩

lemma ProfileBounds.up (h : r.ProfileBounds φ b s) (le : s ≤ t) : r.ProfileBounds φ b t :=
  ⟨h.1.imp (fun _ _ h => h.up le), h.2.up le⟩

lemma Carries.up (h : r.Carries φ b s) (le : s ≤ t) : r.Carries φ b t :=
  ⟨h.1.imp (fun _ _ h => h.up le), h.2.up le⟩

@[simp] lemma funds_id {r : Race J J K} :
    r.ProfileBounds (RingHom.id _) b s ↔ r.FundsSeed b s ∧ r.FundsFinal b s := Iff.rfl

@[simp] lemma carries_id {r : Race J J K} :
    r.Carries (RingHom.id _) b s ↔ r.CarriesSeed b s ∧ r.CarriesFinal b s := Iff.rfl

end Race

end OAI.NumberTheory.Transcendence.VolumeComparison
