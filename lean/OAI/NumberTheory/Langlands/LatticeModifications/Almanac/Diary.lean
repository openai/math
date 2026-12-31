module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Effective
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Calibration

/-!
# Diaries

A placement in the setting of a mission.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}

structure Diary (o : Outpost B) {l : S.Scope o.p} (b : Banner l a)
    (X : I → WireSys B.N) (s : I → Shipment) where
  r : Mission.Run X o l (fun _ => a)
  P : Placard o b r.site (fun j => s j.1)

abbrev word (s : I → Shipment) := fun i => (s i).w

abbrev Dispatch (S : FieldSetup F) (X : I → WireSys B.N) (s : I → Shipment) :=
  Remote S X (word s)

abbrev meter (S : FieldSetup F) (X : I → WireSys B.N) (s : I → Shipment) :=
  remoteTariff S X (word s)

abbrev Policy (S : FieldSetup F) (X : I → WireSys B.N) (s : I → Shipment) :=
  ∀ i, B.Cuts S (X i) (s i).w → Prop

abbrev swatch (S : FieldSetup F) (X : I → WireSys B.N) (s : I → Shipment) : Policy S X s :=
  fun i => (s i).Swatch S (X i)

variable {X : I → WireSys B.N} {s : I → Shipment}
variable {o' : Outpost B} {l' : S.Scope o'.p} {a' : S.QuakeShape} {b' : Banner l' a'}

namespace Diary
variable (D : Diary o b X s) (U : UFrame I)

abbrev during := D.r.during
abbrev site := siteTariff D.r U (word s)
abbrev lift := D.r.lifted (w := word s)

abbrev gift (Ω : Plaque S) : (D.site U).Space := D.P.gift (D.during U) Ω

abbrev Reads (Ω) (x : Dispatch S X s) := D.P.Earns (D.during U) Ω (D.lift x)

structure Good (g : I → ℝ) (c μ : ℝ) : Prop where
  calib : Calibrated D.r U (word s) g c
  redeemed : D.P.Redeemed (D.during U) μ

abbrev cash (g) : (meter S X s U g).Space → (D.site U).Space :=
  exchange D.r U (word s) g

namespace Good
variable {D U} {g : I → ℝ} {c μ : ℝ} (h : D.Good U g c μ) {Ω : Plaque S}
include h

lemma reads_iff (x : Dispatch S X s) :
    D.Reads U Ω x ↔ ∃ k, (meter S X s U g).Tracks x k ∧ D.cash U g k = D.gift U Ω :=
  h.calib.tracks_iff (h.calib.works.takes x)

lemma reads_iff_tracks {k} (e : D.cash U g k = D.gift U Ω)
    (x : Dispatch S X s) :
    D.Reads U Ω x ↔ (meter S X s U g).Tracks x k := by
  rw [h.reads_iff]
  constructor
  · rintro ⟨j,hj,f⟩
    rwa [← h.calib.rail.injective (f.trans e.symm)]
  · exact fun a => ⟨_,a,e⟩

lemma reads_take {x : Dispatch S X s} {z} (t : D.r.Takes U (w:=word s) x z) :
    D.Reads U Ω x ↔ D.P.Earns (D.during U) Ω z :=
  (h.reads_iff x).trans (h.calib.tracks_iff t).symm


lemma reads_iff_dist {x : Dispatch S X s} (hx : D.Reads U Ω x)
    (y : Dispatch S X s) :
    D.Reads U Ω y ↔ Tendsto (fun i => dist (y i) (x i) / g i) U.f (𝓝 0) := by
  obtain ⟨k,t,e⟩ := (h.reads_iff _).mp hx
  have eq : (fun i => dist (y i) (x i) / g i) =ᶠ[U.f]
      (fun i => rdist (y i) (x i) / (meter S X s U g).fee i) := by
    filter_upwards [h.calib.charge] with i hi
    rw [dist_eq_rdist,max_eq_left hi.le]
  rw [h.reads_iff_tracks e,tendsto_congr' eq]
  refine ⟨fun ty => (ty.eq_iff t).mp rfl,fun ht => ?_⟩
  have paid : (meter S X s U g).Paid y := by
    refine t.1.of_gap (B:=1) ?_
    filter_upwards [ht.eventually (ge_mem_nhds one_pos)] with i hi
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (gap_nonneg ..))
      (le_max_right ..)).trans hi
  exact ⟨paid,(paid.tracks.eq_iff t).mpr ht⟩

end Good

end Diary

/-- Common remote representatives, through the mission eras. -/
def Share (U : UFrame I) (P : Policy S X s) (D : Diary o b X s) (E : Diary o' b' X s) : Prop :=
  ∀ Ω, ∃ x, (∀ᶠ i in U.f, P i (x i)) ∧ D.Reads U Ω x ∧ E.Reads U Ω x

namespace Share

variable {U : UFrame I} {P : Policy S X s}
  {D : Diary o b X s} {E : Diary o' b' X s}
  {g : I → ℝ} {c c' μ ν : ℝ}

lemma symm (h : Share U P D E) : Share U P E D := by
  intro Ω
  obtain ⟨x,hx,l,r⟩ := h Ω
  exact ⟨_,hx,r,l⟩

lemma iff_cash (l : D.Good U g c μ) (r : E.Good U g c' ν) :
    Share U P D E ↔
      ∀ Ω, ∃ k ∈ (meter S X s U g).In P,
        D.cash U g k = D.gift U Ω ∧ E.cash U g k = E.gift U Ω := by
  constructor
  · intro h Ω
    obtain ⟨x,hx,d,e⟩ := h Ω
    obtain ⟨k,t,u⟩ := (l.reads_iff x).mp d
    obtain ⟨k',t',v⟩ := (r.reads_iff x).mp e
    cases t.2.symm.trans t'.2
    exact ⟨_,⟨_,t,hx⟩,u,v⟩
  · intro h Ω
    obtain ⟨k,⟨x,t,p⟩,d,e⟩ := h Ω
    exact ⟨_,p,(l.reads_iff_tracks d x).mpr t,(r.reads_iff_tracks e x).mpr t⟩


lemma reads_iff (h : Share U P D E) (l : D.Good U g c μ) (r : E.Good U g c' ν)
    (Ω) (x : Dispatch S X s) :
    D.Reads U Ω x ↔ E.Reads U Ω x := by
  obtain ⟨k,-,d,e⟩ := (iff_cash l r).mp h Ω
  rw [l.reads_iff_tracks d,r.reads_iff_tracks e]

end Share

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
