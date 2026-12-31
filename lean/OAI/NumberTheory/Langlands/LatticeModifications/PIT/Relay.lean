module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Changing world and transporting the short heart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

variable {I : Type}
variable {J : Type}
variable [Serre.Available.{0}]

namespace Fog

variable (g : Fog I)

/-- Objects of finite cost killed by depth. -/
def Small (x : g.world) := g.Finite x ∧ g.depth x = 0

theorem Small.iso {g : Fog I} {x y : g.world} (h : g.Small x) (e : IsoA x y) : g.Small y :=
  ⟨h.1.iso e, by rw [← e.hom_epic.cancel, g.natural, h.2, Mor.zero_seq, Mor.seq_zero]⟩

variable {D : Ac.{0}} [Abel D] (T : Fuse g.C D)

def Kills := ∀ X, IsZeroA (g.fuse.obj X) → IsZeroA (T.obj X)

variable (h : g.Kills T)

theorem inverts : g.Kills T → T.af.Inverts g.thin.Weak :=
  fun k => Serre.inverts T.exact (fun X u => k X ((g.quo.null_iff _).mp u))

@[instance_reducible]
def descend (h : g.Kills T) : AF g.world D := g.quo.desc T.af (inverts g T h)

theorem descend_exact : (g.descend T h).Exact := g.quo.desc_exact _ _ T.exact

theorem descend_map {X Y : ∀ i, g.C i} (f : ∀ i, Mor (X i) (Y i)) :
    (g.descend T h).map (g.fuse.map f) = T.map f :=
  g.quo.desc_map _ _ _

theorem descend_cut {X : ∀ i, g.C i} (S : ∀ i, Sb (X i)) :
    (g.descend T h).sub (g.fuse.cut S) = T.cut S := by
  have e : S = (fun i => (S i).incl.range) := funext fun i => (S i).range_incl.symm
  rw [e, Fuse.cut_range, Fuse.cut_range, (g.descend_exact T h).sub_range, descend_map]

end Fog

variable {U : UFrame I} {V : UFrame J} {p : I → Film} {q : J → Film}
variable {H : I → Heart} {K : J → Heart}

/-- Exact change of through-fog category preserving finite shorts. -/
structure Relay (U : UFrame I) (p : I → Film) (V : UFrame J) (q : J → Film) where
  af : AF (haze U p).world (haze V q).world
  exact : af.Exact
  small : ∀ x, (haze U p).Small x → (haze V q).Small (af x)

theorem LightPath.small (L : LightPath p H) (U : UFrame I) (X) :
    (haze U p).Small (L.beam U X) :=
  ⟨L.finite_beam U X,L.depth_beam U X⟩

namespace Relay

variable (R : Relay U p V q) (L : LightPath p H) (M : LightPath q K)

theorem exists_step :
    ∃ F : AF (glass U H).C (glass V K).C, Nonempty (AI (F.seq (M.beam V)) ((L.beam U).seq R.af)) := by
  apply (M.beam_sat V).lift
  intro X
  have k := R.small _ (L.small U X)
  exact M.exists_beam V _ k.1 k.2

/-- Induced functor between the measured short hearts. -/
def step : AF (glass U H).C (glass V K).C :=
  (R.exists_step L M).choose

def compare : AI ((R.step L M).seq (M.beam V)) ((L.beam U).seq R.af) :=
  (R.exists_step L M).choose_spec.some

abbrev comp (x) : IsoA (M.beam V (R.step L M x)) (R.af (L.beam U x)) :=
  (R.compare L M).app x

theorem step_exact : (R.step L M).Exact :=
  (((L.beam_exact U).seq R.exact).of_iso (R.compare L M).symm).of_seq (M.beam_sat V).faithful

def Scales (r : ℝ) := 0 ≤ r ∧ ∀ x, (haze U p).Small x →
  (haze V q).ν (R.af x) = ENNReal.ofReal r * (haze U p).ν x

theorem step_scales {r : ℝ} (h : R.Scales r) :
    (R.step L M).Scales r where
  exact := R.step_exact L M
  nonneg := h.1
  len_mul X := by
    rw [← ENNReal.ofReal_eq_ofReal_iff ((len _).nonneg _)
      (mul_nonneg h.1 ((len _).nonneg _)), ENNReal.ofReal_mul h.1,
      ← M.ν_beam, (haze V q).ν_iso (R.comp L M X), h.2 _ (L.small U X), L.ν_beam]

@[instance_reducible]
def id (U : UFrame I) (p : I → Film) : Relay U p U p :=
  ⟨AF.id _, .id _, fun _ h => h⟩

theorem id_scales : (id U p).Scales 1 :=
  ⟨zero_le_one, fun _ _ => by rw [ENNReal.ofReal_one, one_mul]; rfl⟩

end Relay

/-- Annual data inducing a relay; reindex years and apply a family of exact
functors. Require that they preserve shorts and scale cost in the limit
(for objects of finite through-fog cost). -/
structure AnnualRelay (U : UFrame I) (p : I → Film) (V : UFrame J) (q : J → Film) (r : ℝ) where
  index : J → I
  year j : AF (p (index j)).C (q j).C
  exact j : (year j).Exact
  short : ∀ᶠ j in V.f, ∀ X, (p (index j)).Clear X → (q j).Clear (year j X)
  nonneg : 0 ≤ r
  scale (X : ∀ i, (p i).C) (c : ℝ) :
    Tendsto (fun i => (p i).ν (X i)) U.f (𝓝 c) →
    Tendsto (fun j => (q j).ν (year j (X (index j)))) V.f (𝓝 (r*c))

namespace AnnualRelay

variable {r : ℝ} (P : AnnualRelay U p V q r)

@[instance_reducible]
def stage : AF (haze U p).sky (haze V q).sky :=
  AF.pi fun j => (Ac.eval _ (P.index j)).seq (P.year j)

omit [Serre.Available] in
theorem stage_exact : P.stage.Exact :=
  AF.pi_exact fun _ => (Ac.eval_exact ..).seq (P.exact _)

@[instance_reducible]
def fuse : Fuse (haze U p).C (haze V q).world :=
  ⟨P.stage.seq (haze V q).F, P.stage_exact.seq (haze V q).exact⟩

theorem kills : (haze U p).Kills P.fuse := by
  intro X h
  rw [haze.isZero_obj] at h
  exact (haze.isZero_obj V q _).mpr (by simpa only [mul_zero] using! P.scale X _ h)

@[instance_reducible]
def af : AF (haze U p).world (haze V q).world :=
  (haze U p).descend P.fuse P.kills

theorem ν_af (x) (hx : (haze U p).Finite x) :
    (haze V q).ν (P.af x) = ENNReal.ofReal r * (haze U p).ν x := by
  let X := (haze U p).repr x
  have h := (haze U p).tendsto_cost_real X hx
  erw [haze.cost_eq] at h
  have k := P.scale X _ h
  change Tendsto (fun j => (q j).ν (P.stage X j)) _ _ at k
  rw [← haze.cost_eq V q (P.stage X)] at k
  have e := (haze V q).ofReal_eq_ν _ k
  rw [show (haze U p).F X = x from rfl, ENNReal.ofReal_mul P.nonneg, ENNReal.ofReal_toReal hx] at e
  exact e.symm

theorem small (x) (hx : (haze U p).Small x) : (haze V q).Small (P.af x) := by
  obtain ⟨y,e⟩ := (amberPath p).exists_beam U _ hx.1 hx.2
  refine Fog.Small.iso ?_ (P.af.iso e.some)
  constructor
  · rw [Fog.Finite, P.ν_af _ ((amberPath p).finite_beam U y)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((amberPath p).finite_beam U y)
  · let X := ((resin U p).repr y).1
    let W j := P.year j ((p (P.index j)).incl (X (P.index j)))
    change (haze V q).depth ((haze V q).fuse.obj W) = 0
    rw [Fog.depth_obj]
    apply Fog.map_eq_zero
    filter_upwards [P.short] with j hj
    exact hj _ (X (P.index j)).2

@[instance_reducible]
def relay : Relay U p V q where
  af := P.af
  exact := (haze U p).descend_exact P.fuse P.kills
  small := P.small

theorem scales : P.relay.Scales r :=
  ⟨P.nonneg, fun x h => P.ν_af x h.1⟩

theorem map {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :
    P.relay.af.map ((haze U p).fuse.map f) =
      (haze V q).fuse.map (fun j => (P.year j).map (f (P.index j))) :=
  (haze U p).descend_map P.fuse P.kills f

theorem cut {X : ∀ i, (p i).C} (S : ∀ i, Sb (X i)) :
    P.relay.af.sub ((haze U p).fuse.cut S) =
      (haze V q).fuse.cut (fun j => (P.year j).sub (S (P.index j))) := by
  have e : S = (fun i => (S i).incl.range) := funext fun i => (S i).range_incl.symm
  conv_lhs => rw [e, Fuse.cut_range, P.relay.exact.sub_range, P.map]
  exact (haze V q).fuse.cut_range _ |>.symm

end AnnualRelay

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
