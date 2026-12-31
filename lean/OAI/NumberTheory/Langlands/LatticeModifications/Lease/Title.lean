module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Parcel
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Tube

/-!
# Capsule settlement coverage

A jet certificate bears the box in any view of the lease.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}

namespace Lease

open CategoryTheory.Langlands

variable {U : UFrame I} {c : Capsule C sites} {hc : c.Valid U}
  {L : Lease c} {v : Viewport U} {d j : ℝ} {f : LotList sites}
  {Y : ∀ i, Sb (gen _ (c.bundle i))}

open Classical in
def pool (c : Capsule C sites) (f : LotList sites) (i) :=
  (f i).image (c.cut i)

lemma offers_pool (hf : c.Affordable U f) (h : f.In U (L.field v d)) :
    ∃ k > 0, ∀ᶠ i in U.f, L.job.Offers i (v.width i * d) k (pool c f i) := by
  classical
  obtain ⟨k,hk,hf⟩ := hf
  refine ⟨k,hk, ?_⟩
  filter_upwards [hf,h] with i ba sub
  constructor
  · rw [pool,Finset.coe_image]
    exact Set.image_mono sub
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
      (c.mass_pos i).le) ba

lemma parcelRaw_eq (v : Viewport U) (c : Capsule C sites) (f : LotList sites) (i h H)
    (e : v.width i * h = H) (w : H ≤ v.W i) :
    c.parcelRaw v f h i = (up _ w).push (PointJob.bid H (pool c f i)) := by
  classical
  apply eq_of_forall_ge_iff
  intro b
  rw [Mor.push_le_iff, PointJob.bid, pool, Capsule.parcelRaw,
    Finset.sup_image, Finset.sup_le_iff, Finset.sup_le_iff]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [Capsule.item, e, genTail_of_le w, Mor.push_le_iff]
  rfl

variable [Serre.Available.{0}]

lemma parcel_gap (hc : c.Valid U) (hv : v.Macro) (hd : 0 < d) (hf : c.Affordable U f)
    (h : f.In U (L.field v d)) {r η : ℝ}
    (g : L.job.Captures U j Y η) (hr : (c.sound v).Rate Y r) :
    gap (c.parcel v f (j*d)) ((c.sound v).tube v.W Y (j*d)) ≤ η*j*d := by
  obtain ⟨k,hk,ofr⟩ := offers_pool hf h
  obtain ⟨b,hb,vb⟩ := hv
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto ((hf.shows hc v _).gap (hr.shows v.W _))
  filter_upwards [ofr,vb,g _ (mul_pos hb hd) k hk _ (div_pos he hd),v.wide (j*d)] with i o bnd est wide
  have e : v.width i * (j*d) = j*(v.width i*d) := by ring
  rw [e] at wide
  rw [div_le_iff₀ ((c.sound v).scale_pos i), parcelRaw_eq _ _ _ _ _ _ e wide, Sound.tubeRaw]
  change gap _ (genTail _ (v.width i * _) _) ≤ _ * (v.width i * L.job.unit i)
  rw [e, genTail_of_le wide]
  refine le_trans (Mor.gap_push ..) ((est _ (mul_le_mul_of_nonneg_right bnd hd.le) _ o).trans_eq ?_)
  field_simp

lemma covers (hc : c.Valid U) (hv : v.Macro) (hd : 0 < d) (g : L.job.JetCert U j Y) :
    (c.book hc v).book.surface.Covers ((c.sound v).tube v.W Y (j*d)) (L.sky v d) (fun _ => j*d) := by
  rw [sky, Capsule.covers_parcel_iff]
  intro f hf h
  apply gap_nonpos.mp
  simpa using parcel_gap (r := L.r j) hc hv hd hf h g.captures g.rank

lemma hasBox [U.CI] (hc : c.Valid U) (hv : v.Macro) (hd : 0 < d) (g : L.job.JetCert U j Y) :
    L.HasBox hc v d j :=
  OrderSheet.forms_of_covers (Soft.const (U.isClopen_sees _).isOpen _) (covers hc hv hd g)

lemma HasBox.bound (ha : L.HasBox hc v d j) (hv : v.Macro) (hd : 0 < d)
    (g : L.job.JetCert U j Y) :
    L.box hc v d j ≤ (c.sound v).tube v.W Y (j*d) :=
  Surface.Forms.le ha (Lease.covers hc hv hd g)
