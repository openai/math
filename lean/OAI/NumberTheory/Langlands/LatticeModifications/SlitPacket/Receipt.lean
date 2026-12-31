module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Brill
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# BP receipts at a slit

For interpreting positive evaluations. Main theorem `receipt`.
-/

/-!
# Through years: damage on active arrows

Vanishing damage in one lamp iff in the other. Any (nonnegative)
renormalization common to both.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {c : ℝ} {q p : Lamps M}

def HarmlessIn (U : UFrame I) (u : I → ℝ) (p : Lamps M)
    {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) : Prop :=
  Tendsto (fun i => (p i).ν (f i).ker.obj / u i) U.f (𝓝 0) ∧
    Tendsto (fun i => (p i).ν (f i).range.quot / u i) U.f (𝓝 0)

variable (U : UFrame I) {u : I → ℝ}

private theorem cost_iff
    (hu : ∀ i, 0 ≤ u i)
    {X : ∀ i, (q i).C} {Y : ∀ i, (p i).C}
    (b : ∀ i, (p i).ν (Y i) ≤ (q i).ν (X i) ∧ (q i).ν (X i) ≤ c * (p i).ν (Y i)) :
    Tendsto (fun i => (q i).ν (X i) / u i) U.f (𝓝 0) ↔
      Tendsto (fun i => (p i).ν (Y i) / u i) U.f (𝓝 0) := by
  constructor
  · intro t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun i => div_nonneg (Lamp.ν_nonneg ..) (hu i))
      (fun i => div_le_div_of_nonneg_right (b i).1 (hu i))
  · intro t
    have g := t.const_mul c
    rw [mul_zero] at g
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
      (fun i => div_nonneg (Lamp.ν_nonneg ..) (hu i)) (fun i => ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (b i).2 (hu i)

theorem harmless_iff (w : ∀ i, Placement c (q i) (p i))
    (hu : ∀ i, 0 ≤ u i) {X Y : ∀ i, M.N i}
    (f : ∀ i, (M.bench i).Arr (X i) (Y i)) :
    HarmlessIn U u q (fun i => (q i).eye.map (f i)) ↔
      HarmlessIn U u p (fun i => (p i).eye.map (f i)) :=
  and_congr
    (cost_iff _ hu fun i => (w i).kernel _)
    (cost_iff _ hu fun i => (w i).cokernel _)

theorem harmless_pre
    (cost : ∀ i X, (p i).ν X = len _ X)
    {X Y Z : ∀ i, (p i).C} (e : ∀ i, IsoA (X i) (Y i))
    (f : ∀ i, Mor (Y i) (Z i)) :
    HarmlessIn U u p (fun i => (e i).hom ≫ₐ f i) ↔ HarmlessIn U u p f := by
  have ker (i) : (p i).ν ((e i).hom ≫ₐ f i).ker.obj = (p i).ν (f i).ker.obj := by
    rw [cost, cost]
    change (len _).sb _ = (len _).sb _
    apply add_right_cancel (b := (len _).rk ((e i).hom ≫ₐ f i))
    rw [Length.ker_add_rk, Length.rk_epic_seq _ (e i).hom_isIso.epic, Length.ker_add_rk]
    exact (len _).iso (e i)
  simp only [HarmlessIn, ker, (e _).hom_isIso.epic.range_seq]

theorem harmless_unit {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i)) :
    HarmlessIn U (fun _ => 1) p f ↔
      Tendsto (fun i => (p i).ν (f i).ker.obj) U.f (𝓝 0) ∧
      Tendsto (fun i => (p i).ν (f i).range.quot) U.f (𝓝 0) := by
  simp only [HarmlessIn, div_one]

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

/-!
# Whole-slit price

Even for a packet of signed words, pricing it with whole-slit cuts (whole
scalar image on ordinary words) gives the whole slit on that packet, in the
year limit, assuming BP credentials and scalar compatibility.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Filter Supply PIT EyeYear Emission Oriel
open scoped Ac

variable {I : Type}

private theorem paper_scalar {M : Machine I} {a : Batch M.N} {p : Lamps M}
    (full : ∀ i, (p i).Full)
    (r : Receipts M a) (τ : Scalars p) (i : I) (h : (p i).Compatible (τ i)) :
    paper p r i (Plate.push ⊤ τ) = ((τ i).app (purse p r i)).range := by
  -- Scalar respects BP assembly with auxiliaries by whiskering compatibility.
  have g : (start r i full).Arrow (start r i full)
      (fun _ => (τ i).app _) ((τ i).app _) := by
    erw [start, Lamp.coil_arrow]
    intro j
    erw [← h]
    exact (τ i).natural _
  apply Fuse.Seam.Cut.eq (paid r i full _)
  change (start r i full).Cut (fun _ => ((τ i).app _).push ⊤) _
  simpa only [Mor.push_top] using! g.range

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {m : T.Records}
  {q : Batch (x.machine m).N}

/-- Given BP credentials (as in `File`), pricing by whole scalar images
on receipt roots gives the whole scalar image on the packet. -/
theorem price_scalar
    (full : ∀ i, (x.lamp m i).Full)
    (τ : Scalars (x.lamp m))
    (compat : ∀ᶠ i in U.f, (x.lamp m i).Compatible (τ i))
    (r : Receipts (x.machine m) q)
    (ok : Ok U m q)
    (packed : (step x U).ok (purse (x.lamp m) r))
    (iso : (ferry r ok packed).IsIso)
    (intact : ∀ P, (ferry r ok packed).push (book r packed P) = price P r ok) :
    price (Plate.push ⊤ τ) r ok =
      ((step x U).map (vault U m ok) (vault U m ok)
        (fun i => (τ i).app (glow (x.lamp m) q i))).range := by
  -- On RHS, the image is unchanged by precomposing with the bridge. Now work year by year.
  rw [← intact, ← iso.epic.range_seq, ferry, book, ← ULPlan.sub_push,
      ← ULPlan.map_seq, ← ULPlan.sub_range]
  refine (step x U).sub_congr_ae _ (compat.mono fun i h => ?_)
  erw [paper_scalar full r τ i h, ← Mor.range_seq]
  exact congrArg Mor.range ((τ i).natural _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

/-!
# Slit calculation via BP credentials

Given a Docket at wide lamps, pricing via placement of slit
plate Q. We verify slit semantics: wage via receipt BP
calculation in slit lamps on Q, placed in wide lamps.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Supply PIT EyeYear WhFull.Impeller
open scoped Ac

variable {I : Type} {c : ℝ}

section
variable {M : Machine I} {q p : Lamps M}
    (w : ∀ i, Placement c (q i) (p i))
    {b : Batch M.N} (r : Receipts M b)

include w in
theorem vacant_iff {s : Station I} {Y : I → Tokens} (g : Coins M Y) :
    Vacant s q g ↔ Vacant s p g := by
  unfold Vacant
  exact forall_congr' fun A => forall_congr' fun m => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    harmless_iff s.U w (fun i => (stampGauge_pos s m i).le)
      (fun i => put M i (A i) (Y i) (A i ∪ Y i) (g i))

private noncomputable abbrev src (i : I) (j : (b i).idx) :=
  M.V i (r i j).root ⊗ₒ b.termAux i j

set_option backward.isDefEq.respectTransparency.types false in
private theorem active_bridge (i : I) :
    ∃ g : (M.bench i).Arr (bipro (src r i)) (M.value b i),
      ∀ t : Lamps M,
        ((t i).eval.biproIso _).inv ≫ₐ (t i).eye.map g = bridge t r i := by
  obtain ⟨g, h⟩ := active_delivery fun j =>
    show (M.bench i).Arr (src r i j) (M.value b i) from
      (M.bench i).A.wr ((r i j).map (b.words i j)) (b.termAux i j) ≫ₐ
        (M.bench i).F.map (M.orient i ((b i).term j)) ≫ₐ
        (M.bench i).F.map (M.into i (b i) j)
  refine ⟨g, fun t => ?_⟩
  rw [h, bridge]
  simp only [Bench.Eye.map_seq, Bench.Eye.map_wr, Bench.Eye.map_passive]

include w

private theorem harmless_bridge {U : UFrame I} :
    HarmlessIn U (fun _ => 1) q (bridge q r) ↔
      HarmlessIn U (fun _ => 1) p (bridge p r) := by
  choose g hg using active_bridge r
  have h (t : Lamps M) (cost : ∀ i X, (t i).ν X = len _ X) :
      HarmlessIn U (fun _ => 1) t (bridge t r) ↔
        HarmlessIn U (fun _ => 1) t (fun i => (t i).eye.map (g i)) := by
    rw [← funext (fun i => hg i t)]
    exact harmless_pre U cost (fun i => ((t i).eval.biproIso _).symm) _
  rw [h q (fun i => (w i).narrow), h p (fun i => (w i).wide)]
  exact harmless_iff _ w (fun _ => zero_le_one) _

private theorem cleared {s x y m} (a : Cleared s p x y m r) (full : ∀ i, (q i).Full) :
    Cleared s q x y m r := by
  -- Damage transfer on bridge, then on fee for each selector.
  have both := harmless_bridge w r (U := s.U)
  rw [harmless_unit, harmless_unit] at both
  obtain ⟨loss, missing⟩ := both.mpr ⟨a.loss, a.missing⟩
  refine ⟨a.spark, a.valid, a.aligned, ?_, a.ordinary, loss, missing,
    a.aligned.mono fun i h => claim r i full h⟩
  intro z hz
  have v := a.branch hz
  refine ⟨v.toFeePoll, v.ordinary, (vacant_iff w _).mpr v.vacant, ?_⟩
  have hu := stampGauge_pos s (fun i => (z i).m)
  exact (harmless_iff s.U w (fun i => (hu i).le)
    (fun i => (z i).r.map (z i).A)).mpr v.fee_damage

end

open Emission Oriel

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records} {b : Batch (x.machine m).N}
    {q : Lamps (x.machine m)}
    (w : ∀ i, Placement c (q i) (x.lamp m i))
    (ok : Ok U m b)

/-- Narrow cuts represent the wide wage, i.e., their placements give
that cut after taking year limit. -/
def Represents (ξ : ∀ i, Sb (glow q b i)) (wage : Sb (vault U m ok)) : Prop :=
  (step x U).sub _ (fun i => (w i).cut (ξ i)) = wage

/-- Wage at the slit.

Use together with `Cleared` at the same U at wide lamps: hence a BP
calculation of the wage in narrow lamps (`claim`), reaching it by
placement. No statement here on the root cuts themselves.
Specifies also the result for the whole slit. -/
structure AtSlit (Q : Plate q) (r : Receipts (x.machine m) b)
    (wage : Sb (vault U m ok)) : Prop where
  full (i) : (q i).Full
  cleared {s a y g} : Cleared s (x.lamp m) a y g r → Cleared s q a y g r
  represents : Represents w ok (Q.claim r) wage
  whole : Q = ⊤ → wage =
    ((step x U).map (vault U m ok) (vault U m ok)
      (fun i => (w i).scalar.app (glow (x.lamp m) b i))).range

/-- Slit via Docket at wide lamps.

Suppose the wage is priced wide via placement of narrow plate Q.
* We get BP receipt credentials also on the narrow lamps.
* This narrow computation (`claim`) represents the wage.
* And at Q=top the wage is the whole slit (via scalar image
  on the vault itself). -/
theorem receipt (Q : Plate q)
    (full : ∀ i, (x.lamp m i).Full)
    {F d a y g} {r : Receipts (x.machine m) b} (D : Docket U F d a y g r)
    {wage : Sb (vault U m ok)}
    (price_eq : price (placedPlate w Q) r ok = wage) :
    AtSlit w ok Q r wage := by
  subst wage
  have h i := (w i).full (full i)
  refine ⟨h, fun a => cleared w _ a h, ?_, ?_⟩
  · rw [Represents, price]
    rw [funext (fun i => (w i).claim Q (placedPlate w Q) r i fun _ => rfl)]
  · rintro rfl
    have top : placedPlate w ⊤ = Plate.push ⊤ (fun i => (w i).scalar) :=
      funext fun i => funext fun _ => (w i).whole _
    rw [top]
    exact price_scalar full _ (.of_forall fun i => (w i).compat) r ok
      D.packed D.iso D.intact

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket
