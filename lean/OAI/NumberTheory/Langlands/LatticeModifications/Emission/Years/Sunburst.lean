module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-!
# Bare wheel rays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {σ : Type} (x : Years K T) (p : x.Buttons) (m : T.Records)

@[instance_reducible]
def spokes (L : Daylot σ) (a : σ) : Forge (x.machine m) :=
  { x.axis p 0 m (L.ray a) with n := L.degree a }

abbrev Floatwheel (L : Daylot σ) := Forge.Wheel (x.spokes p m L)

variable {x p m} {s : ℕ → ℕ} {L : Daylot σ}
variable {U : UFrame I} {d : Deck U} {F : Face}

theorem spokes_eq (v : L.Ok F s) (a : σ) :
    x.spokes p m L a = x.axis p s m (L.ray a) := by
  unfold spokes
  rw [← v.height]
  rfl

def Floatwheel.Ready (z : x.Floatwheel p m L) (U : UFrame I) (F : Face) :=
  z.Ok (x.edict m U F) (fun a => (L.ray a).path)

theorem Age.brightSpokes (h : x.Age U p s d F m) (inc : L.Ok F s) (a : σ) :
    (x.spokes p m L a).Bright (L.ray a).path (x.edict m U F) := by
  rw [spokes_eq inc]
  exact h.sun _ (inc.sun a)

theorem Age.works (h : x.Age U p s d F m) (inc : L.Ok F s) :
    Forge.Factory (x.spokes p m L) (x.edict m U F) (fun a => (L.ray a).path) :=
  ⟨fun a => by rw [spokes_eq inc]; exact h.stocks.axis_stocks _ h.sound h.decks _,
    fun a => (h.brightSpokes inc a).backs h.decks.growing⟩


theorem Age.freshWheel [Finite σ] (h : x.Age U p s d F m) (inc : L.Ok F s)
    {W} (u : Forge.Reserve (m.station U F) W) :
    ∃ z : x.Floatwheel p m L, z.Ready U F ∧
      ∀ᶠ i in U.f, Disjoint (W i) (z.atlas.whole i) :=
  (h.works inc).fresh h.basic u

theorem stencil_spokes :
    (x.edict m U F).stencil 0 (fun a => (L.ray a).path) = L.stencil F := by
  unfold Edict.stencil Daylot.stencil
  congr 1
  funext a
  change F.pack ((1:ℚ) • (L.ray a)) = _
  rw [one_smul]

theorem Age.resourced (h : x.Age U p s d F m) :
    Forge.Resourced (x.edict m U F) (F.light s) := by
  intro z hz
  have zpos (c : F) : 0 < z c := by
    have : (0:ℝ) < ↑(z c) := hz c
    exact_mod_cast this
  let w : Qty := F.extend z
  have sun : F.Sunray w := by
    refine ⟨F.supports_extend z, Face.extend_nonneg (fun c => (zpos c).le), fun e => ?_⟩
    obtain ⟨c,hc⟩ := h.nonempty
    have g := F.pack_extend z
    rw [show F.extend z = 0 from e, map_zero] at g
    exact (zpos ⟨c,hc⟩).ne (congrFun g _)
  refine ⟨x.axis p s m w,w.path,sun.le s,?_,h.stocks.axis_stocks _ h.sound h.decks _,
    (h.sun w sun).backs h.decks.growing⟩
  change F.pack ((1:ℚ) • w) = _
  rw [one_smul]
  exact F.pack_extend z

variable (x m)

/-- Annual canonical loom plan. -/
def plan : I → LoomPlan :=
  fun i => .hireFrom (m.roster.lane i) (x i).rolesTest

variable {x m}

theorem Age.plan_sound (h : x.Age U p s d F m) :
    LoomPlan.Sound (x.plan m) (m.station U F) (fun i => (x i).rolesTest) :=
  LoomPlan.hireFrom_sound h.decks.growing
    (h.decks.heading.2.mono fun _ h => h.has) h.basic.roles .zero

/-- Canonical wheel on the spokes of `L` in station `F`,
at maxRef speed. Independence of `U`, deck and lamp; annual
definitional formula for each constituent. -/
def drum [Encodable σ] (x : Years K T) (p : x.Buttons) (m : T.Records) (L : Daylot σ) (F : Face) :
    x.Floatwheel p m L :=
  fun a =>
    let axis := x.spokes p m L a
    axis.pack (x.plan m) (Encodable.encode a) F (.any _) (axis.maxRef (x.plan m))

theorem Floatwheel.Ready.of_ready {z : x.Floatwheel p m L}
    (h : x.Age U p s d F m) (inc : L.Ok F s)
    (r : ∀ a, (x.spokes p m L a).Ready (m.station U F) (.any _)
      (fun i => (x i).rolesTest) (z a))
    (dj : Pairwise fun a b => ∀ᶠ i in U.f, Disjoint (z a i).foot (z b i).foot) :
    z.Ready U F :=
  ⟨fun a => ⟨r a,(h.brightSpokes inc a).axis,(h.brightSpokes inc a).license _
    { (r a).usage with roles := .of_forall fun _ _ _ => trivial } _ (r a).grows⟩,dj⟩

/-- Drum with possibly smaller supply of roles. -/
def drumAt [Encodable σ] (x : Years K T) (p : x.Buttons) (m : T.Records)
    (L : Daylot σ) (F : Face) (r : Roles I) :
    x.Floatwheel p m L :=
  let P i := LoomPlan.hireFrom (m.roster.lane i) (r i)
  fun a =>
    let axis := x.spokes p m L a
    axis.pack P (Encodable.encode a) F (.any _) (axis.maxRef P)

theorem Age.drumAt [Encodable σ] (h : x.Age U p s d F m) (inc : L.Ok F s)
    {r : Roles I} (many : ManyRoles U r)
    (sub : ∀ᶠ i in U.f, r i ⊆ (x i).rolesTest) :
    (x.drumAt p m L F r).Ready U F := by
  let P i := LoomPlan.hireFrom (m.roster.lane i) (r i)
  have pr : LoomPlan.Sound P (m.station U F) r :=
    LoomPlan.hireFrom_sound h.decks.growing
      (h.decks.heading.2.mono fun _ h => h.has) many .zero
  have pl : LoomPlan.Sound P (m.station U F) (fun i => (x i).rolesTest) :=
    {pr with
      reaches := fun t =>
        {(pr.reaches t) with
          role := ((pr.reaches t).role.and sub).mono fun _ h => h.2 h.1}}
  apply Floatwheel.Ready.of_ready h inc
  · intro a
    have ray := inc.sun a
    exact Forge.ready_pack (p := x.spokes p m L a) pl ray.supports ray.nonneg
      (Forge.grows_max pl _) (Eventually.of_forall fun _ => le_rfl)
      (h.stocks.axis_stock s h.sound F (L.ray a) _ _)
  · exact fun _ _ ne => pl.inj.mono fun i f =>
      (P i).disjoint_foot f (Encodable.encode_injective.ne ne) _ _ _ _

theorem Age.drum_ready [Encodable σ] (h : x.Age U p s d F m) (inc : L.Ok F s) :
    (x.drum p m L F).Ready U F :=
  h.drumAt inc h.basic.roles (.of_forall fun _ => Set.Subset.rfl)

/-! Basis specialization. -/

abbrev axes (x : Years K T) (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records) (A : Face) :=
  x.spokes p m (A.daylot s)

abbrev Daywheel (x : Years K T) (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records) (A : Face) :=
  x.Floatwheel p m (A.daylot s)

abbrev wheel (x : Years K T) (p : x.Buttons) (s : ℕ → ℕ) (m : T.Records) (A F : Face) :
    x.Daywheel p s m A :=
  x.drum p m (A.daylot s) F

variable {A : Face}

theorem Age.ready (h : x.Age U p s d F m) (inc : A ⊆ F) :
    (x.wheel p s m A F).Ready U F :=
  h.drum_ready (Face.daylot_ok inc)

theorem Age.factory (h : x.Age U p s d F m) (inc : A ⊆ F) :
    Forge.Factory (x.axes p s m A) (x.edict m U F) (fun a => (A.rays a).path) :=
  h.works (Face.daylot_ok inc)

end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
