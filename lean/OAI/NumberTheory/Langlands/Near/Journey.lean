module

public import Mathlib.Topology.Algebra.Group.Units

public import OAI.NumberTheory.Langlands.NearDisc.NearAPI
public import OAI.NumberTheory.Langlands.Near.Twist
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Values
import OAI.NumberTheory.Langlands.Near.Raw
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc AlgebraicGeometry.Langlands.EtaleTheory Site

namespace Family

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (Gp p)}
  {R : Type} [CommRing R] {q : etale.Pt (spec R)}
  (d : Disc G q) (V : Values q)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (ρ : Loop q →ₜ* H) (U : Levels H)

/-- Small quotient carousel. -/
def car : Carousel q (ULift (Cell U)) where
  act := ((MulAction.toPermHom (Cell U) (ULift.{1} (Cell U))).comp (code U)).comp ρ.toMonoidHom
  trivial := by
    have k : ∀ᶠ a in nhds (1 : Loop q), code U (ρ a) = 1 :=
      (((continuous_code U).comp ρ.continuous).tendsto (1 : Loop q)).eventually
        (p := fun y => y = 1) (by change ∀ᶠ y in nhds (code U (ρ 1)), y = 1; simp [nhds_discrete])
    filter_upwards [k] with a e
    change MulAction.toPermHom _ _ (code U (ρ a)) = _
    rw [e, map_one]

/-- Sample values along the family (over C). -/
def observe :
    (∀ r, Journey q r → ULift.{1} (Cell U) → r.geo) →+* (D p × H → Cp p) where
  toFun f t := f _ (d.path t.1) ⟨code U t.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def stage := (V.vals (car ρ U)).map (observe d U)

lemma stage_antitone : Antitone (stage d V ρ) := by
  intro U W le f hf
  let π : Cell U →* Cell W := QuotientGroup.map _ _ (.id _) le
  obtain ⟨v, hv, rfl⟩ := Subring.mem_map.mp hf
  exact Subring.mem_map.mpr ⟨_,
    V.pre _ (car ρ W) (fun i => ⟨π i.down⟩) (fun a i =>
      congrArg ULift.up (map_mul π (code U (ρ a)) i.down)) hv, rfl⟩

def store := ⨆ U, stage d V ρ U

lemma mem {f} : f ∈ store d V ρ ↔ ∃ U, ∃ v ∈ V.vals (car ρ U), observe d U v = f :=
  (Subring.mem_iSup_of_directed (stage_antitone d V ρ).directed_le).trans
    (exists_congr fun _ => Subring.mem_map)

lemma move (k : H) {f} (hf : f ∈ store d V ρ) :
    (fun t => f (t.1, t.2*k)) ∈ store d V ρ := by
  obtain ⟨U, v, hv, rfl⟩ := (mem d V ρ).mp hf
  refine (mem d V ρ).mpr ⟨U, _,
    V.pre _ (car ρ U) (fun i => ⟨i.down * code U k⟩)
      (fun a i => congrArg ULift.up (mul_assoc (code U (ρ a)) i.down _)) hv, ?_⟩
  funext t
  exact congrArg (fun h => v _ (d.path t.1) ⟨h⟩) (map_mul (code U) t.2 k).symm

lemma base (r : R) (x : D p) : (probe (d.point x)).baseValue r = d.point x r := by
  rfl

lemma desc {a : D p → Cp p} (ha : (fun t => a t.1) ∈ store d V ρ) :
    ∃ b ∈ analytic p, (b : D p → Cp p) = a := by
  obtain ⟨U, v, hv, eq⟩ := (mem d V ρ).mp ha
  obtain ⟨r, hr⟩ := V.trace _ hv
  obtain ⟨f, hf⟩ := d.analytic r
  let c : Cp p := Fintype.card (ULift.{1} (Cell U))
  refine ⟨c⁻¹ • reading f, (analytic p).smul_mem (reading_mem f) _, ?_⟩
  funext x
  change c⁻¹ * eval x f = a x
  rw [hf, ← base d r x, ← hr _ (d.path x)]
  have hx (i) : v _ (d.path x) i = a x := by
    obtain ⟨i⟩ := i
    obtain ⟨k, rfl⟩ := code_surj U i
    exact congrFun eq (x, k)
  simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (show c ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

lemma galois (g : G) {f} (hf : f ∈ store d V ρ)
    (x : D p) (h : H) : f (g • x, ρ (d.wheel g x) * h) = g • f (x, h) := by
  obtain ⟨U, v, hv, rfl⟩ := (mem d V ρ).mp hf
  change v _ (d.path (g • x)) ⟨code U _⟩ = _
  rw [map_mul]
  change v _ (d.path (g • x)) ((car ρ U).act (d.wheel g x) ⟨code U h⟩) = _
  rw [← V.inv _ hv, d.wheel_path, V.step _ hv]
  rfl

variable [TotallyDisconnectedSpace H]

def raw : Raw p H where
  T := store d V ρ
  move := move d V ρ
  desc := desc d V ρ
  smooth hf := by
    obtain ⟨U, v, hv, rfl⟩ := (mem d V ρ).mp hf
    exact ⟨U, fun x h k e => congrArg (fun i => v _ (d.path x) ⟨i⟩) e⟩
  sep x {h k} ne := by
    have one : (1 : H) ∈ ({h⁻¹ * k} : Set H)ᶜ := Ne.symm (inv_mul_eq_one.not.mpr ne)
    obtain ⟨U, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      isClosed_singleton.isOpen_compl one
    have hh : code U h ≠ code U k := fun e =>
      @sub (h⁻¹ * k) ((code_one ..).mp (by simp [e])) rfl
    obtain ⟨v, hv, h⟩ := V.separates (car ρ U) (d.path x)
      (i := ⟨code U h⟩) (j := ⟨code U k⟩) (fun e => hh (congrArg ULift.down e))
    exact ⟨_, (mem d V ρ).mpr ⟨U, v, hv, rfl⟩, h⟩

variable {ℓ n : ℕ} [Fact ℓ.Prime]

/-- Given also a faithful realization, these are the required twisted samples. -/
def twist (ι : H →* (Mat n ℚ_[ℓ])ˣ) (inj : Function.Injective ι)
    (cont : Continuous ι) : Twist G ℓ n H where
  S := (raw d V ρ).samples
  rho := ι
  inj := inj
  cont := Units.continuous_val.comp cont
  c g x := ι (ρ (d.wheel g x))
  cocycle g h x := by simp [Disc.wheel_mul]
  ride g x k := ρ (d.wheel g x) * k * (ρ (d.wheel g 0))⁻¹
  ride_eq g x k := by simp
  stable g {_} hf := (raw d V ρ).stable g.val
      (fun x k => ρ (d.wheel g x) * k * (ρ (d.wheel g 0))⁻¹) (fun f hf => by
    change _ ∈ store d V ρ
    convert move d V ρ (ρ (d.wheel g 0))⁻¹ hf using 1
    funext t
    rw [mul_assoc, inv_smul_eq_iff]
    exact galois d V ρ g hf _ _) hf

/-- Invoke the twisted sample result, restricting to the small-universe
compact matrix image of the Loop group. -/
lemma via {P : (G → D p → Mat n ℚ_[ℓ]) → Prop}
    (ok : ∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
      (W : Twist G ℓ n H), P (fun g x => (W.c g x).val))
    [ValuesAPI] (base : etale.PathBase (spec R))
    (φ : Loop q →* Mat n ℚ_[ℓ]) (hc : Continuous φ) :
    P (fun g x => φ (d.wheel g x)) := by
  obtain ⟨V⟩ := ValuesAPI.exists_sys base q
  have cu : Continuous φ.toHomUnits := Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩
  let S := φ.toHomUnits.range
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range cu)
  have : TotallyDisconnectedSpace (Mat n ℚ_[ℓ]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → ℚ_[ℓ]))
  have : TotallyDisconnectedSpace (Mat n ℚ_[ℓ])ˣ :=
    ⟨fun _ _ h _ hx _ hy => Units.ext <|
      (h.image Units.val Units.continuous_val.continuousOn).subsingleton
        ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩⟩
  exact ok (twist d V ⟨φ.toHomUnits.rangeRestrict, cu.subtype_mk _⟩
    S.subtype Subtype.val_injective continuous_subtype_val)

end Family

public theorem api_of_twist [PeriodRings] [ValuesAPI] (a : Away) (h : Here) :
    NearDisc.API where
  away := by
    intro p ℓ n _ _ R _ G q ne base _ d
    exact Family.via d (fun W => a ne W) base
  here := by
    intro p n _ R _ G q base op d
    exact Family.via d (fun W => h op W) base

end OAI.NumberTheory.Langlands.Near
