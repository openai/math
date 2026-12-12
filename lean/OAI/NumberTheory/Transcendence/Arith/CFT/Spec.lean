module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
public import OAI.NumberTheory.Transcendence.Arith.Arch

/-!
# Class field theory: character correspondence

`Match χ ψ` means values of a continuous Galois character χ on arithmetic
Frobenii agree with values of a finite order Hecke character ψ on
uniformizers away from some finite set of primes.

`Reciprocity` is the assembly node that every χ has a match; uniqueness
(both sides); and local compatibility. `Existence` is that every ψ has a
match. We bundle the main interface into class `Full`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Local Place

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The graph of the character correspondence. -/
def Match (χ : GalChar K) (ψ : Hecke K) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GK K), IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x

/-- Local compatibilities at a finite place. See `Match.localInfo`. -/
structure LocalInfo (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop where
  /-- Value set on Frobenius lifts = value set on uniformizers. -/
  frobenius :
    χ '' {g | IsGeoFrobK K ι g⁻¹} =
    ψ.component (fin (finPlace K ι)) '' {x | (finPlace K ι).ord x = 1}
  /-- Value set on inertia = value set on units. -/
  ramification :
    (fun g : localGal K ι => χ (resK K ι g)) '' {g | (g : GQp p) ∈ inertia p} =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _)
  /-- Full local image. -/
  decomposition :
    Set.range (fun g : localGal K ι => χ (resK K ι g)) =
    Set.range (ψ.component (fin (finPlace K ι)))

/-- Collection of reciprocity properties at a number field. -/
structure ReciprocityAt (K : IntermediateField ℚ ℂ) [NumberField K] : Prop where
  unique_left {χ χ' ψ} : Match (K := K) χ ψ → Match χ' ψ → χ = χ'
  unique_right {χ ψ ψ'} : Match (K := K) χ ψ → Match χ ψ' → ψ = ψ'
  exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ
  fin_loc {χ ψ} : Match (K := K) χ ψ →
    ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), LocalInfo χ ψ ι
  arch_loc {χ ψ} : Match (K := K) χ ψ → ∀ g (h : archConj g ∈ GK K),
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, h⟩

class Reciprocity : Prop where
  atField (K : IntermediateField ℚ ℂ) [NumberField K] : ReciprocityAt K

class Existence : Prop where
  exists_match {K : IntermediateField ℚ ℂ} [NumberField K] (ψ : Hecke K) : ∃ χ, Match χ ψ

class Full : Prop extends Reciprocity, Existence

lemma Full.assemblyStep [Reciprocity] [Existence] : Full := {}

namespace Match

variable {χ χ' : GalChar K} {ψ ψ' : Hecke K}

lemma one : Match (K := K) 1 1 := by simp [Match]

lemma mul (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ * χ') (ψ * ψ') := by
  filter_upwards [h, h'] with p h h' ι g hg x hx
  simp [h ι g hg x hx, h' ι g hg x hx]

lemma inv (h : Match χ ψ) : Match χ⁻¹ ψ⁻¹ := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

lemma div (h : Match χ ψ) (h' : Match χ' ψ') : Match (χ / χ') (ψ / ψ') := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

lemma pow (h : Match χ ψ) (n : ℕ) : Match (χ ^ n) (ψ ^ n) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

lemma twist (h : Match χ ψ) (σ : GQ) : Match (χ.twist σ) (ψ.twist σ) := by
  filter_upwards [h] with p h ι g hg x hx
  simp [h ι g hg x hx]

variable [Reciprocity]

lemma unique_left (h : Match χ ψ) (h' : Match χ' ψ) : χ = χ' :=
  (Reciprocity.atField K).unique_left h h'

lemma unique_right (h : Match χ ψ) (h' : Match χ ψ') : ψ = ψ' :=
  (Reciprocity.atField K).unique_right h h'

lemma localInfo (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    LocalInfo χ ψ ι := (Reciprocity.atField K).fin_loc h ι

lemma parity (h : Match χ ψ) (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := (Reciprocity.atField K).arch_loc h ..

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma unramified_iff (h : Match χ ψ) :
    ψ.Unramified (finPlace K ι) ↔
    ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1 := by
  have h' := (h.localInfo ι).ramification
  exact (Set.image_subset_iff (t := {1})).symm.trans
    ((h' ▸ Set.image_subset_iff))

lemma euler (h : Match χ ψ) (hu : ψ.Unramified (finPlace K ι)) {g : GK K}
    (hg : IsGeoFrobK K ι g⁻¹) : ψ.euler (finPlace K ι) = χ g := by
  obtain ⟨x,hx,he⟩ := ((h.localInfo ι).frobenius).le ⟨g,hg,rfl⟩
  simpa [hu.component_eq, show (finPlace K ι).ord x = 1 from hx] using he

end Match

/-- Corresponding Hecke character (chooses a match when available). -/
def GalChar.hecke (χ : GalChar K) : Hecke K :=
  open Classical in if h : ∃ ψ, Match χ ψ then h.choose else 1

/-- Corresponding Galois character (chooses a match when available). -/
def Hecke.galois (ψ : Hecke K) : GalChar K :=
  open Classical in if h : ∃ χ, Match χ ψ then h.choose else 1

lemma GalChar.match_hecke [Reciprocity] (χ : GalChar K) : Match χ χ.hecke := by
  have h := (Reciprocity.atField K).exists_match χ
  rw [GalChar.hecke, dite_eq_left h]; exact h.choose_spec

lemma Hecke.match_galois [Existence] (ψ : Hecke K) : Match ψ.galois ψ := by
  have h := Existence.exists_match ψ
  rw [Hecke.galois, dite_eq_left h]; exact h.choose_spec

variable [Reciprocity] (χ : GalChar K) (ψ : Hecke K)

lemma match_iff : Match χ ψ ↔ χ.hecke = ψ :=
  ⟨fun h => χ.match_hecke.unique_right h, fun h => h ▸ χ.match_hecke⟩

lemma GalChar.injective_hecke : Function.Injective (hecke (K := K)) :=
  fun χ _ h => χ.match_hecke.unique_left ((match_iff _ _).mpr h.symm)

/-- Pull back finite-order characters along the Artin symbol. -/
def heckeHom : GalChar K →* Hecke K where
  toFun := GalChar.hecke
  map_one' := (match_iff _ _).mp Match.one
  map_mul' χ χ' := (match_iff _ _).mp (χ.match_hecke.mul χ'.match_hecke)

lemma Match.orderOf {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ) :
    orderOf ψ = orderOf χ := by
  rw [← (match_iff ..).mp h]
  exact orderOf_injective heckeHom GalChar.injective_hecke χ

@[simp] lemma heckeHom_apply : heckeHom χ = χ.hecke := rfl

lemma GalChar.hecke_one : (1 : GalChar K).hecke = 1 := map_one heckeHom
lemma GalChar.hecke_mul (χ' : GalChar K) :
    (χ * χ').hecke = χ.hecke * χ'.hecke := map_mul heckeHom ..
lemma GalChar.hecke_inv : (χ⁻¹).hecke = χ.hecke⁻¹ := map_inv heckeHom _
lemma GalChar.hecke_pow (n : ℕ) : (χ ^ n).hecke = χ.hecke ^ n := map_pow heckeHom ..
lemma GalChar.hecke_twist (σ : GQ) :
    GalChar.hecke (χ.twist σ) = χ.hecke.twist σ := (match_iff ..).mp (χ.match_hecke.twist σ)

variable [Existence]

lemma match_iff' : Match χ ψ ↔ ψ.galois = χ :=
  ⟨fun h => ψ.match_galois.unique_left h, fun h => h ▸ ψ.match_galois⟩

lemma GalChar.galois_hecke : χ.hecke.galois = χ := (match_iff' ..).mp χ.match_hecke

lemma Hecke.hecke_galois : ψ.galois.hecke = ψ := (match_iff ..).mp ψ.match_galois

/-- The class field theory correspondence. -/
def heckeEquiv : GalChar K ≃* Hecke K where
  __ := heckeHom
  invFun := Hecke.galois
  left_inv x := GalChar.galois_hecke x
  right_inv x := Hecke.hecke_galois x

@[simp] lemma heckeEquiv_apply : heckeEquiv χ = χ.hecke := rfl
@[simp] lemma heckeEquiv_symm_apply : heckeEquiv.symm ψ = ψ.galois := rfl

end OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open NumberField Place

/-- Assembly input: cyclotomic Hecke characters. -/
class CycloAux : Prop where
  exists_cyclo (K : IntermediateField ℚ ℂ) [NumberField K] (m : ℕ) [NeZero m]
    (φ : (ZMod m)ˣ →* qbar) :
    ∃ ψ : Hecke K,
      (∀ v : FinPlace K, ¬ v.resPrime.val ∣ m → ∀ x, v.ord x = 1 →
        ∀ z : (ZMod m)ˣ, z.val = v.asIdeal.absNorm → ψ.component (fin v) x = φ z) ∧
      (∀ v : InfinitePlace K, v.IsReal → ψ.parity v = φ (-1))

end OAI.NumberTheory.Transcendence.Arith.CFT
