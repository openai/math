module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.SalaryPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Paid
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Salary issue, bare specialization: unary or paired.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

open Cache
namespace Bare

theorem installed (s : Staffed x U m Y) {mode : Seal.Mode} (up : mode.up)
    {b} (studio : (Payee.bare x U m Y mode).studio.Valid (Lab.orthant Y) b)
    {c : Crew (x.machine m) Idle} (sound : c.Sound (Payee.bare x U m Y mode).E True) :
    (Payee.bare x U m Y mode).Installed where
  canopy := by
    obtain ⟨_, _, v⟩ := s.exists_vol
    exact ⟨_, _, Payee.bare_canopy s v _⟩
  studio := ⟨_, studio⟩
  up := up
  crew := ⟨_, sound⟩

variable (k : Gear x U m Y)
variable (mode : Seal.Mode)
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (r : Recipe U (x.lamp m) Z) (wide : Qty → Prop) (gate : Heading Idle Y) (z : Z)

local notation "G" => Payee.bare x U m Y mode

def contract : Contract G Z where
  wage := r.wage wide
  fee _ := 0
  gate := gate
  mask := z

structure Market : Prop where
  price : ∃ fee, Recipe.Good (m.station U k.face) r wide fee ∧ ∀ i, ContinuousOn (fun v => fee v i) {v | wide v}
  radial {v} : wide v → ∀ᶠ t : ℚ in 𝓝[<] 1, wide (t • v)
  pose {v d} : Y.supports v → gate.live v d → Y.White v ∧ wide (k.watch.width v)
  deep : ∃ b : Y → ℝ, ∀ (v : Qty) d, Y.supports v → (∀ i : Y, b i < (v i : ℝ)) → gate.live v d
  sail : (r.reader (x.viewer m) z k.watch).Sailing (x.edict m U Y) gate (x.scenery.stamp m Y)

variable {k r wide gate z}

lemma support (a : (G).Seed) (q : (G).Packet) : Y.supports ((G).width a q) := by
  rw [(G).width_eq]
  exact a.1.property.width.supports.add ((G).parcel q).approaches.supports

lemma Market.tail (h : Market k r wide gate z) (a : (G).Seed) :
    (G).studio.test.Tail ((contract mode r wide gate z).ok a) := by
  obtain ⟨b, l⟩ := h.deep
  refine (G).tail Y.plainHead_valid b (fun v d hv hi => l v d hv ?_) a
  exact fun i => sub_pos.mp (hi i)

lemma Market.live (h : Market k r wide gate z) (a : (G).Seed) (q : (G).Packet)
    (p : gate.live ((G).width a q) ((G).fee a q)) :
    (G).studio.roll.live (k.load (G) a) q :=
  k.live_load G (a := a) (q := q) (h.pose (support mode a q) p).1

lemma Market.fund [Law] (h : Market k r wide gate z) (s : Staffed x U m Y) :
    ∃ p, (contract mode r wide gate z).Fund k p := by
  obtain ⟨fee, good, cont⟩ := h.price
  obtain ⟨vol, cv, w⟩ := (k.staffed s).exists_vol
  refine ⟨_, Law.bare_pays (k.staffed s) good w, ?_⟩
  refine Altitude.full (h := (G).head) Y.plainHead_valid (fun v d sun _ live => ?_)
  let w := k.watch.width v
  have hw : wide w := (h.pose sun.1 live).2
  refine ⟨(h.radial hw).mono fun _ ht => ⟨ht, rfl⟩, fun i => ?_⟩
  have l : Tendsto (fun t : ℚ => t • w) (𝓝[<] 1) (𝓝 w) := by
    have m : Continuous (fun t : ℚ => t • w) := by fun_prop
    simpa [ContinuousWithinAt] using (show ContinuousWithinAt _ (Set.Iio (1 : ℚ)) 1 from m.continuousWithinAt)
  exact (cv.continuousAt.tendsto.comp l).sub
    ((cont i w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨l, h.radial hw⟩))

theorem Market.valid [Law] (h : Market k r wide gate z) (s : Staffed x U m Y) :
    (contract mode r wide gate z).Valid k := by
  have p (a : (G).Seed) (q : (G).Packet) (hq : (contract mode r wide gate z).ok a q) :
      (G).live a q ∧ (contract mode r wide gate z).pose k a q := by
    obtain ⟨t, w⟩ := h.pose (support mode a q) hq
    exact ⟨t, w, rfl⟩
  obtain ⟨_, f⟩ := h.fund mode s
  exact {
    rates := ⟨_, f⟩
    tail := h.tail mode
    live hq := (p _ _ hq).1
    pose hq := (p _ _ hq).2
    sailing := h.sail
    paid {a q q'} hq hq' e := k.paid (G) a s (ascending_bare mode) f.pays
       (p _ _ hq).1 (p _ _ hq').1 (p _ _ hq).2 (p _ _ hq').2 e
  }

lemma link_eq (a : (G).Seed) (q : (G).Packet) :
    k.link (G) a q = k.route (G) a q := by exact Mor.aid_seq _

lemma square {a : (G).Seed} {B : (G).Metal} (d : (G).Frame B)
    (q : (G).Packet) (u : (G).live (k.load (G) a) q)
    (i : ((G).see B q).obj ((G).gen.obj (k.load (G) a)) ⟶ B.up.obj (k.meal (G) a q)) :
    i ≫ B.up.map ((contract mode r wide gate z).insert k a q) =
          ((G).see B q).map (𝟙 _) ≫ Contract.link k a d q u ↔
    i = (d.iso _ _ u).hom ≫ B.up.map (k.route (G) a q) := by
  change i ≫ B.up.map (𝟙 (k.meal (G) a q)) = _ ↔ _
  unfold Contract.link
  erw [B.up.map_id, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp, link_eq]

lemma anchor (s : Staffed x U m Y) (a : (G).Seed) :
    (contract mode r wide gate z).Anchored k a (𝟙 _) := by
  right
  intro B _ _ d q _ u
  have live : (G).live a q := by simpa only [Payee.live, Gear.width_load, Gear.fee_load] using u
  let iso := (k.route_iso (G) a s live).iso
  refine ⟨d.iso _ _ u ≪≫ B.up.mapIso ⟨iso.hom, iso.inv, iso.hom_inv, iso.inv_hom⟩, ?_⟩
  exact (square mode d q u _).mpr rfl

def mealRow {M : Machine I} {p : Lamps M} (r : Recipe U p Z) (z : Z)
    (v : Qty) (b : Batch M.N) : Row Z (bowl U p).C where
  src := meal U p b
  tgt := (r.total z v b).obj
  cash := (r.total z v b).β

/-- Issue the bare recipe at a seed. On gate-live packets the row
is read as the recipe, via route (identity if unary, cube if paired). -/
theorem Market.issue [Law] (h : Market k r wide gate z)
    (inst : (G).Installed) (a : (G).Seed) :
    ∃ T, ∃ cash : Z → ((G).gen.obj (k.load (G) a) ⟶ T),
      ∀ {B : (G).Metal} {s}, B.Good s → ∀ d : (G).Frame B, ∀ q,
      gate.live ((G).width a q) ((G).fee a q) → ∀ u,
      ∃ i : Row.map ⟨_, T, cash⟩ ((G).see B q) ≅
         (mealRow r z (k.width (G) a q) (k.joint (G) a q)).map B.up,
         i.hom.src = (d.iso (k.load (G) a) q u).hom ≫ B.up.map (k.route (G) a q) := by
  obtain ⟨_, _, c⟩ := inst.canopy
  obtain ⟨T, cash, issue⟩ :=
     Law.issue inst (h.valid mode c.year) (anchor mode c.year a)
  refine ⟨T, cash, ?_⟩
  intro B _ good d q hq u
  obtain ⟨i, hi⟩ := issue good d q hq u
  exact ⟨i, (square mode d q u _).mp hi⟩

end Bare
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
