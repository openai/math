module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Order
public import OAI.NumberTheory.Langlands.Vase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.TintClear

/-!
# Contrast at an orbit: score becomes an ordinary gap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

private lemma dual {C : Ac} [Abel C] [Measured C] {X : C} (a b : Sb X) :
    gap a.op b.op = gap b a := by
  rw [gap,gap_eq,← Sb.op_sup,Sb.rk_eq,Sb.rk_eq,Sb.rk_eq,Sb.rk_eq,
    len_sb_op,len_sb_op,sup_comm]
  ring

namespace Cloud

variable [Wires.ExtensionKit.{0,0}]
variable {A B : Cloud} [A.Central] [B.Central] {F : AF A.op.N B.op.N}
variable (s : A.op.Spree B.op F)
variable {w : {x : ℝ // 0 < x}} {X : A.op.N}

/-- Common ordinary gap test from comparing two aperture washes. -/
def bridge (a b : Sb (A.op.W.aperture w X)) : Test A where
  d := w.val
  X := X.unop
  p := (A.op.spread w X b).unop
  q := (A.op.spread w X a).unop

lemma tint_gap (a b : Sb (A.op.W.aperture w X)) :
    gap (s.tintWash w X a) (s.tintWash w X b) =
    gap (s.sp (A.op.spread w X b)).unop (s.sp (A.op.spread w X a)).unop / w := by
  rw [gap,aperture_rk,aperture_rk,OrderIso.map_inf,
    s.spread_tintWash,s.spread_tintWash,
    ← dual]
  erw [Sb.op_unop, Sb.op_unop,gap,sub_div]
  rfl

variable (a b : Sb (A.op.W.aperture w X))

lemma tint_unop {G : AF A.N B.N} (t : A.Spree B G) (p : t.Scalar) :
    gap ((t.op p).tintWash w X a) ((t.op p).tintWash w X b) =
    ((bridge a b).sp t).gap / w := by
  erw [tint_gap]
  change gap (t.sp (bridge a b).p).op.unop (t.sp (bridge a b).q).op.unop / _ = _
  rw [Sb.unop_op,Sb.unop_op]
  rfl

lemma unop_sub (e : A.Emb B) (p : Sb (A.op.W.eval w X)) :
    (e.op.sub p).unop = e.sub p.unop := by
  have h := e.op_sub_op p.unop
  erw [Sb.op_unop] at h
  erw [h,Sb.unop_op]

lemma tint_before {C : Cloud} [C.Central] (e : A.Emb B) {G : AF B.N C.N}
    (t : B.Spree C G) (p : t.Scalar) :
    gap ((e.op.spree.seq (t.op p)).tintWash w X a)
      ((e.op.spree.seq (t.op p)).tintWash w X b) =
    (((bridge a b).map e).sp t).gap / w := by
  rw [tint_gap]
  change gap (t.sp (e.op.sub (A.op.spread w X b)).unop).op.unop
    (t.sp (e.op.sub (A.op.spread w X a)).unop).op.unop / _ = _
  rw [Sb.unop_op,Sb.unop_op, unop_sub,unop_sub]
  rfl

end Cloud
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}


open Timbral Coat Display

abbrev squints (rd : x.RawD s r) (v : t.Valid) (j : x.Season) (i : I) :=
  Coat.Score (j.eyes t i) ((rd.paper v j.L).ink i)


variable {v : t.Valid} {rd : x.RawD s r} {i : I}

local notation "a" => x.dBand i
local notation "W" => j.level i
local notation "c" => x.cabin
local notation "L" => t.slide (x.dBand i)

lemma squint_test (u : Coat.Score (j.eyes t i) ((rd.paper v j.L).ink i)) :
    ∃ h : ((L).rig (c).V).actor.Test,
      (∀ z, u.weight ((t.epProbe v a c z).film W) =
        (h.sp (((L).rig (c).V).ep z)).gap / (W).val) ∧
      ∀ (k : Cabin) (b : k.Reindex c) (K : t.Pad k) (y : t.Exposure a k K),
        u.weight ((t.slotProbe v a c k b y).film W) =
          ((h.map ((L).incl b)).sp (((L).rig k.V).slot y)).gap / (W).val := by
  obtain ⟨Z,p,q,g⟩ := u.squint (rd.storage v _ i)
  let A := ((L).rig (c).V).actor
  change Sb (A.op.W.aperture W (A.op.R.stored.orig Z)) at p q
  refine ⟨Cloud.bridge p q, fun z => ?_, fun k b K y => ?_⟩
  · refine (g _ (fun _ _ => rfl)).trans ?_
    exact Cloud.tint_unop p q _ (((v.valid _).holds _).ep_scalar z)
  · refine (g _ (fun _ _ => rfl)).trans ?_
    exact Cloud.tint_before p q _ _ (((v.valid _).holds _).slot_scalar y)

variable {J : Type} [Fintype J] {k : Cabin}

omit [QLinear B.N] in
private lemma slide (v : t.Valid) (b : k.Reindex c) (e : Bool)
    {K : t.Pad k} (z : t.Exposure a k K) (h : J → ((L).rig (c).V).actor.Test)
    (orb : ∃ s, z.z = (x.isle i).turns e s)
    (d : J → ℝ) (hd : ∀ j, 0 ≤ d j ∨ z.Thin b) :
    ∃ s, ∑ j, d j * ((h j).sp (((L).rig (c).V).ep ((x.isle i).turns e s))).gap ≤
      ∑ j, d j * ((((h j).map ((L).incl b)).sp (((L).rig k.V).slot z)).gap / z.scale) := by
  obtain ⟨g,hg⟩ := (v.valid a).slot_order b h d (K := fun _ => K) (fun _ => z) hd
  obtain ⟨s,hs⟩ := orb
  obtain ⟨u,hu⟩ := (v.valid a).replay_family h b (Y := fun _ => (chart p).Spin)
    (fun _ s _ => (x.isle i).turn e s) (fun j => g j * s j)
  have r : (a).rotate z.z g = fun j => (x.isle i).turn e (g j * s j) := by
    rw [hs]
    exact funext fun _ => Subtype.ext ((chart p).rot_mul ..).symm
  simp_rw [r,hu] at hg
  exact ⟨u,hg⟩

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma vector (ℓ : (J → ℝ) →ₗ[ℝ] ℝ) :
    ∃ d : J → ℝ, (Monotone ℓ → ∀ j, 0 ≤ d j) ∧ ∀ z, ℓ z = ∑ j, d j * z j := by
  classical
  let e (j k : J) : ℝ := if k = j then 1 else 0
  refine ⟨ℓ ∘ e, fun h j => ℓ.map_zero ▸ h (show 0 ≤ e j from fun k => ?_), fun z => ?_⟩
  · change (0:ℝ) ≤ if k = j then 1 else 0
    split <;> norm_num
  · have hz : z = ∑ j, z j • e j := by
      ext k
      simp [e]
    conv_lhs => rw [hz]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

lemma score_slide (b : k.Reindex c) (e : Bool) {K : t.Pad k}
    (z : t.Exposure a k K)
    (u : J → Coat.Score (j.eyes t i) ((rd.paper v j.L).ink i))
    (orb : ∃ s, z.z = (x.isle i).turns e s)
    (ℓ : (J → ℝ) →ₗ[ℝ] ℝ) (pos : Monotone ℓ ∨ z.Thin b) :
    ∃ s, ℓ (fun n => j.factor i * (u n).weight
        ((t.epProbe v a c ((x.isle i).turns e s)).film W)) ≤
      ℓ (fun n => j.factor i / z.scale *
        (u n).weight ((t.slotProbe v a c k b z).film W)) := by
  choose h ep sl using fun n => squint_test (u n)
  obtain ⟨d,dpos,lin⟩ := vector ℓ
  obtain ⟨s,hs⟩ := slide v b e z h orb d fun n => pos.imp_left fun g => dpos g n
  refine ⟨s,?_⟩
  rw [lin,lin]
  replace hs := mul_le_mul_of_nonneg_left hs
    (div_nonneg (j.pos i).le (W).property.le)
  rw [Finset.mul_sum,Finset.mul_sum] at hs
  refine le_trans (le_of_eq ?_) (le_trans hs (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [ep]
    ring
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [sl]
    ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

end
end

/-! # Endpoint programs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}


open Timbral

variable (v : t.Valid) {k : Cabin}

namespace Season

abbrev epHeart (j : x.Season) (m : Actual B p) :=
  fun i => (epLens m x.cabin).heart (j.level i)

def epAir (j : x.Season) (m : Actual B p) (U : UFrame I) :
    Coat.Air U (j.epHeart m) :=
  ⟨j.factor,fun _ => (j.pos _).le⟩


/-- EP program at one orbit. -/
@[instance_reducible]
def orbit (j : x.Season) (rd : x.RawD s r) (U : UFrame I) (e : Bool) :
    Coat.Program (j.eyes t) (j.ridgeAir t U) (rd.paper v j.L) (j.epAir m U) where
  Opt _ := x.cabin.J → (chart p).Spin
  nonempty _ := ⟨1⟩
  film i s := (t.epProbe v _ _ ((x.isle i).turns e s)).film (j.level i)
  level s := ((x.pose v (x.ep e s)).reel j U rd).level


variable (j : x.Season) (rd : x.RawD s r)

/-- Eligibility of any pose for one orbit, tested on the year bench
Guard. -/
def Contrast (U : UFrame I) (e : Bool) (z : x.Pose v) (full : Prop := False) :=
  (j.orbit v rd U e).Contrast (z.reel j U rd) full

lemma ep_contrast (U : UFrame I) (e : Bool) (s : x.Orbit) (full : Prop) :
    j.Contrast v rd U e (x.pose v (x.ep e s)) full :=
  fun _ _ _ _ => .of_forall fun i _ _ h => ⟨s i,h⟩

lemma slot_contrast {e : Bool} (b : k.Reindex x.cabin)
    {K : I → t.Pad k} (z : ∀ i, t.Exposure (x.dBand i) k (K i))
    (turn : ∀ᶠ i in U.f, ∃ s, (z i).z = (x.isle i).turns e s)
    {full : Prop} (thin : full → ∀ᶠ i in U.f, (z i).Thin b) :
    j.Contrast v rd U e (x.slotPose v b z) full := by
  intro J _ ℓ pos
  have p : ∀ᶠ i in U.f, Monotone ℓ ∨ (z i).Thin b :=
    pos.elim (fun h => .of_forall fun _ => .inl h) (fun h => (thin h).mono fun _ => .inr)
  let := Fintype.ofFinite J
  filter_upwards [turn,p] with i turn p
  intro u a h
  obtain ⟨s,hs⟩ := score_slide b e (z i) u turn ℓ p
  exact ⟨s,hs.trans_lt h⟩

/-- A pose welcome as a reader at this vase. -/
def Guest (U : UFrame I) (z : x.Pose v) :=
  ∃ e, j.Contrast v rd U e z

lemma guest (U : UFrame I) (w : x.Reads) :
    j.Guest v rd U (x.pose v w) := by
  cases w with
  | ep e s => exact ⟨e,j.ep_contrast v rd U e s _⟩
  | slot k b e a =>
    refine ⟨e, j.slot_contrast v rd b _ (.of_forall fun i => ⟨_,rfl⟩) False.elim⟩


end Season
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

/-!
# The vase crew

For verifying the edict: the two EP orbits and the kiosk's home
(needed by continued challenges). We can include additional eligible
poses too, interpolated by contrast.
-/
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}


namespace Season.Vase

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r) (v : t.Valid)

abbrev home := (a.kiosk rd v).reader

abbrev epRead (e : Bool) (s : x.Orbit) := a.watch rd v (x.ep e s)

/-- The kiosk home and all guests (including native EP and orbit slots). -/
def crew : Crew (x.engine s r) D :=
  fun R => R = a.home rd v ∨ ∃ z, j.Guest v rd U z ∧ R = a.read rd z

lemma crew_watch (p) : a.crew rd v (a.watch rd v p) :=
  .inr ⟨_, j.guest v rd U p, rfl⟩

lemma crew_home : a.crew rd v (a.home rd v) := .inl rfl

variable [AddCommGroup D] (H : I → ℝ) (β : x.Ballot s r D)

/-- Epic verification header. -/
structure Tent : Prop extends a.office.Roof (a.edict rd v H β) (rd.paper v j.L) where
  checks (e σ) : (a.epRead rd v e σ).Checks (a.edict rd v H β)

namespace Tent
variable {a rd v H β} (q : a.Tent rd v H β)
include q


lemma verifies (R) (h : a.crew rd v R) : R.Verified (a.edict rd v H β) := by
  rcases h with rfl | ⟨z,⟨e,hz⟩,rfl⟩
  · exact q.toRoof.reader _ (q.checks false 1)
  · exact q.toRoof.verifies _ hz (q.checks e)

lemma late {l : Launch (x.engine s r) D}
    (w : ∃ b c, l.OK (a.edict rd v H β) b c)
    {d y} (u : a.office.Late (a.edict rd v H β) d y l)
    (ep : ∀ e σ, (a.epRead rd v e σ).Late (a.edict rd v H β) d y l)
    (R) (h : a.crew rd v R) :
    R.Late (a.edict rd v H β) d y l := by
  rcases h with rfl | ⟨z,⟨e,hz⟩,rfl⟩
  · exact q.toRoof.reader_late _ w u (ep false 1)
  · exact q.toRoof.late _ hz w u (ep e)

end Tent
end Season.Vase
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

end
end

/-!
# Coherent guards through the era
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}

namespace RawD
variable (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ)

lemma safeRank (i) : (rd.guard v H).SafeRank i :=
  Coat.Paper.safeRank _ _ ((x.dYears t s i).lamp.eye) (rd.storage v H i)
    (t.medium_clear _ _ _ _)


lemma coherent (i) : (rd.guard v H).Coherent i := by
  apply Coat.Paper.coherent
  intro X q
  let d := t.here (x.host i)
  let : QLinear d.A.op.N := d.emb.op.qLinear_codomain
  let : QLinear d.A.op.W.int := (x.engine s r).bench i |>.qLinearJ
  let Z := d.A.op.R.stored.orig X
  have e : d.A.op.W.wire.map (q • aid Z) = q • aid _ := by
    rw [AF.map_qsmul, AF.map_aid]
  erw [← e]
  exact t.inner _ _ _ _ _

lemma good (U : UFrame I) : (rd.guard v H).Good U :=
  .of_forall (rd.coherent v H)


lemma accepts_le {H K : I → ℝ} (i) (pos : 0 < K i) (le : K i ≤ H i)
    {z X Y} (a : Car ((x.engine s r).R i) ((x.engine s r).bench i).A z X Y) :
    (rd.guard v H).accepts i a → (rd.guard v K).accepts i a :=
  t.ink_res _ _ _ (by
    rw [Cloud.normalize_pos pos, Cloud.normalize_pos (pos.trans_le le)]
    exact le) _

lemma guard_le {H K : I → ℝ} (pos : ∀ᶠ i in U.f, 0 < K i) (le : K ≤ᶠ[U.f] H)
    {a b} (w : MX (x.engine s r) a b) (g : (rd.guard v H).OK U w) :
    (rd.guard v K).OK U w := by
  filter_upwards [pos,le,g] with i pos le g
  exact fun _ _ _ => rd.accepts_le v i pos le _ (g _ _ _)

end RawD
namespace Season.Vase

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ)

lemma restricts :
    a.old.Restricts (rd.guard v H) where
  guard _ _ := .of_forall fun _ _ _ _ => trivial

variable [AddCommGroup D] (β : x.Ballot s r D)

lemma basic (h : a.old.Basic) :
    (a.edict rd v H β).Basic :=
  h.poll _ _ (.of_forall fun _ => ⟨rd.coherent ..,rd.safeRank _ _ _⟩)

lemma laws (h : a.office.Laws a.old) :
    a.office.Laws (a.edict rd v H β) :=
  (a.restricts ..).laws h

/-- Era kiosk authority through guard. -/
lemma roof (p : ∀ᶠ i in U.f, 0 < j.L i) (le : j.L ≤ᶠ[U.f] H)
    (h : a.office.Laws a.old)
    (tgt : ∀ z, Lit (r.station U f) a.head z → a.office.Tight (r.station U f) z) :
    a.office.Roof (a.edict rd v H β) (rd.paper v j.L) where
  valid := (a.laws _ _ _ β h).valid
  tight := tgt _
  good := rd.good ..
  guard := rd.guard_le v p le

end Season.Vase
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
