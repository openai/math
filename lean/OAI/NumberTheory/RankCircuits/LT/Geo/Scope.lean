module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Head
public import OAI.NumberTheory.RankCircuits.LT.Geo.Zone
public import OAI.NumberTheory.RankCircuits.LT.Geo.Pages
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger
public import OAI.NumberTheory.RankCircuits.LT.Amp.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

abbrev scope (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  (Ade.rowG K).window (S : Set Row)

variable (S : Finset Row)

theorem scope_map (f : F →+* K) (x) : Ade.mapG f x ∈ scope K S ↔ x ∈ scope F S := by
  simp only [scope,Bank.mem_window]
  change (∀ r, _ → Ade.getG r _ ∈ B.ballG K r) ↔ (∀ r, _ → Ade.getG r _ ∈ B.ballG F r)
  simp only [Ade.getG_mapG,B.mapG_ballG]

private theorem scope_tail (x : G) : x ∈ (Ade.rowG K).tail S ↔
    x ∈ scope K S ∧ head K S x = 1 := by
  rw [Bank.mem_tail]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨fun r _ => h r,funext fun r => e r r.2⟩
  · rintro ⟨h,e⟩
    have e' (r) (hr : r ∈ S) : (Ade.rowG K).get r x = 1 := congrFun e ⟨r,hr⟩
    refine ⟨e',fun r => ?_⟩
    by_cases hr : r ∈ S
    · rw [e' r hr]
      exact one_mem _
    · exact h r hr

@[fun_prop]
theorem continuous_head : Continuous (head K S) := (Ade.rowG K).continuous_view S

variable {S}

theorem scope_zone (K : Type) [Field K] [NumberField K] :
    ∀ᶠ S in atTop, Zone (scope K S) (head K S) := by
  filter_upwards [(Ade.rowG K).eventually_open_window] with S ho
  refine ⟨ho,continuous_head S,?_,?_⟩
  · have e := Set.ext (fun x : GL2 (Ade K) => show x ∈ ((Ade.rowG K).tail S : Set _) ↔
      x ∈ {x ∈ scope K S | head K S x = 1} from scope_tail S x)
    rw [← e]
    exact (Ade.rowG K).compact_patch _
  · let i := (Ade.rowG K).zoneView S.finite_toSet
    exact ⟨fun x => i.symm x,continuous_subtype_val.comp i.symm.continuous,fun x =>
      ⟨(Ade.rowG K).zone_le_window _ (i.symm x).2,i.apply_symm_apply _⟩⟩

theorem scope_large {D : Set G} (hd : IsCompact D) :
    ∀ᶠ S in atTop, D ⊆ scope K S := (Ade.rowG K).eventually_window hd

theorem scope_small (x : G) {D} (hd : D ∈ 𝓝 x) :
    ∀ᶠ S in atTop, ∀ y ∈ scope K S, head K S y = head K S x → y ∈ D := by
  have hu : {z | x*z ∈ D} ∈ 𝓝 1 := (continuous_const.mul continuous_id').continuousAt
    (by simpa using hd)
  filter_upwards [scope_large (isCompact_singleton (x := x)),(Ade.rowG K).eventually_tail hu]
    with S hx hs y hy e
  have hz : x * (x⁻¹ * y) ∈ D := hs ((scope_tail S _).mpr
    ⟨(scope K S).mul_mem ((scope K S).inv_mem (hx rfl)) hy,by simp [e]⟩)
  rwa [mul_inv_cancel_left] at hz

theorem scope_level {p : G → Prop} (h : Ade.level K p) :
    ∀ᶠ S in atTop, ∀ x ∈ scope K S, head K S x = 1 → p x := by
  let u := {x | Ade.getG none x = 1 → p x}
  filter_upwards [scope_small 1 (show u ∈ 𝓝 1 from h),eventually_finset_mem_atTop none]
    with S hs hS x hx e
  exact hs x hx (by rwa [map_one]) (congrFun e ⟨none,hS⟩)

namespace Side

variable (s : Side t K) (S)

theorem orbit_scope {δ} (h : Ade.diagG δ ∈ scope K S) {x} (hx : x ∈ scope K S) :
    s.orbit δ x ∈ scope K S :=
  mul_mem (mul_mem (inv_mem hx) h) ((scope_map S s.σ _).mpr hx)

theorem head_orbit (δ x) :
    head K S (s.orbit δ x) = s.orbitH S δ (head K S x) := by
  funext r
  change Ade.getG _ (x⁻¹ * _ * Ade.mapG s.σ x) = _
  rw [map_mul,map_mul,map_inv,Ade.getG_diagG,Ade.getG_mapG]
  rfl

end Side

variable (S)

def readout (p : Ade E × Ade E) : Param E S := fun r => (p.1 r,p.2 r)

@[fun_prop]
theorem continuous_readout : Continuous (readout (E := E) S) := by unfold readout; fun_prop

namespace Side

variable (s : Side t K)

theorem head_cast (x) : s.castH S (head K S x) = readout S (s.cast x) := by
  funext r
  change s.castB _ (Ade.getG _ x) = _
  have h := glmap_bfold (Ade.map s.σ) (τ := B.map r s.σ) (Ade.get r)
    (fun y => Ade.map_apply ..) s.n x
  rw [castB,← h,traceDet_map]
  simp only [readout,cast,Prod.map_apply',Ade.get_apply,Ade.map_apply]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
