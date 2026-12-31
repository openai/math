module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
public import OAI.NumberTheory.Langlands.WeightMonodromy.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.ReadLocal
public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.PlacesLocal

/-!
# Interpolation on the loom

Basic API for producing a Press in the entropy loom, retaining the
loom definitions for links into the packet searches and their enhancements.

Also definitions used for the separate stronger API with Agrees, tying it
to local jet projection. No motion inputs are required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open EN Arrows Fold Restr.Packet Filter
open scoped Topology

/-- Inputs over a field of measured places. -/
structure Stock (P : GField) where
  emb (v : FinPlace P) : P →+* Cp v.p
  hemb (v x) : ‖emb v x‖ = v.toPlace.abv x
  s : ℕ → Finset (FinPlace P)
  shop (j) : Shop P (s j)
  exh (v) : ∀ᶠ j in U.f, v ∈ s j
  paid (j) : (shop j).Paid emb

variable {K P : GField} (S : Stock P)

namespace Stock

/-- A thickness limit. -/
abbrev Limit (L : Loom (weights P)) :=
  WorldUL family.lens temp (fun j => (S.shop j).W) L.world

abbrev loc (v) (j) := (S.shop j).W.loc v

/-- Jets along the stock. -/
abbrev JetSeq := (v : FinPlace P) → (j : ℕ) → Jets (S.loc v j) v.p

/-- Slots for jet readings over a field below P. -/
abbrev slots (ds : S.JetSeq) (h : K ≤ P) (v) (j) : Slots (S.loc v j) K :=
  (ds v j).slots K ((S.emb v).comp (GField.incl h))


lemma rate_gen (j) (A) : rate (S.shop j).W.gen A = logCard A :=
  ((S.shop j).rate .gen A).trans (one_mul _)

lemma rate_loc (v) (j) (A) : rate (S.loc v j) A = logCard A :=
  ((S.shop j).rate (.loc v) A).trans (one_mul _)

lemma exists_limit [UltraResults] : ∃ L, Nonempty (S.Limit L) := by
  have h (A : Lab kit) :
      Tendsto (fun j => rate (S.shop j).W.gen (family.lens.seq A j) / temp.R j)
        family.U.f (𝓝 (scale.rate A)) := by
    simp_rw [S.rate_gen]
    exact scale.tendsto_rate A
  obtain ⟨W, ⟨m⟩, ew⟩ := UltraResults.world family.lens temp
    (fun j => (S.shop j).W) (weights P)
    (fun A => ⟨_, (h A).eventually_le_const (lt_add_one _)⟩)
    (fun v => by simp_rw [Shop.wt]; exact tendsto_const_nhds)
  let L : Loom (weights P) :=
    ⟨W, ew, fun v => v.toPlace.weight_pos, m.good,
      fun A => tendsto_nhds_unique (m.gen.rate A) (h A)⟩
  refine ⟨L, ?_⟩
  unfold Limit
  rw [L.world_eq]
  exact ⟨m⟩

end Stock


section
variable [EmAtlasTheorem] [AtlasTheorem]

/-- Layer of interpolated data laid over the loom. -/
structure Layer (r : Restr.Request K P) (L : Loom (weights P)) where
  ink : Ink L.desk K r.anchor
  canvas (v : FinPlace P) : Canvas L.desk K r.anchor v
  star : FinPlace P

namespace Layer

variable [Win.RoomAPI] {r : Restr.Request K P} {L : Loom (weights P)}
  (A : Layer r L)

@[implicit_reducible]
def press : Press r where
  R := L.ar
  clock := L.stationary
  rooms := L.rooms
  desk := L.desk
  ink := A.ink
  canvas := A.canvas
  star := A.star

/-- Identification of kite as solar cue, whenever the band fits at this place. -/
def Kites (v : FinPlace P) (C : Jets.Projection (L.world.loc v) K r.anchor) : Prop :=
  ∀ (D : ℝ) (J : Band K.G) (w T : ℝ), 0 < w → 0 < T →
    (r.phase v).cost (J.profile w) ≤ D →
    (L.windows v).readLocal (L.rooms v (tile K r.anchor D).row) (C.ramp D J w T) =
      (A.press.prism D v).send ((A.press.ink.cue D (J.profile w)).scale T)

variable {S}

/-- Link to local projection and its tests. -/
def Agrees (m : S.Limit L) (ds : S.JetSeq) : Prop :=
  ∀ v, ∃ C : Jets.Projection (L.world.loc v) K r.anchor,
    C.Testing (m.loc v) (S.slots ds r.le v) (r.phase v) ∧
    A.Kites v C

end Layer

end


/-- Basic interpolation output. -/
class BasicFoundryAPI : Prop where
  build :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
      {K P : GField} (r : Restr.Request K P), r.Valid →
        ∀ (S : Stock P) {L} (_ : S.Limit L),
          ∃ A : Layer r L, A.press.Law ∧ A.press.Price c


namespace Stock

lemma exists_emb (v : FinPlace P) : ∃ σ : P →+* Cp v.p, ∀ x, ‖σ x‖ = v.toPlace.abv x := by
  let f : v.Comp →ₐ[ℚ_[v.p.val]] Cp v.p := IsAlgClosed.lift
  exact ⟨f.toRingHom.comp (algebraMap P v.Comp), fun x =>
    ((isometry_of_isAlgebraic f).norm_map_of_map_zero (map_zero f) _).trans
      (v.toPlace.norm_algebraMap x)⟩

lemma exists_exh (P : GField) :
    ∃ s : ℕ → Finset (FinPlace P), ∀ v, ∀ᶠ j in U.f, v ∈ s j := by
  refine ⟨fun j => (FinPlace.finite_q_le j).toFinset, fun v => ?_⟩
  filter_upwards [U_le_atTop (eventually_ge_atTop v.q)] with j hj
  rw [Set.Finite.mem_toFinset]; exact hj

end Stock

theorem exists_stock [ShopAPI] (P : GField) : Nonempty (Stock P) := by
  choose emb hemb using Stock.exists_emb (P := P)
  obtain ⟨s, exh⟩ := Stock.exists_exh P
  choose d paid using fun j => ShopAPI.make P (s j) emb hemb
  exact ⟨⟨emb, hemb, s, d, exh, paid⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
