module

public import OAI.NumberTheory.RankCircuits.LT.Finite.CompactLoom
public import OAI.NumberTheory.RankCircuits.LT.Finite.Sphere
public import OAI.NumberTheory.RankCircuits.LT.Finite.Stamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

open Threader

private lemma int_unit (x : v.int) : IsUnit x ↔ ‖(x : v.F)‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y,e⟩
    refine (mem_int.mp x.property).antisymm ?_
    calc
      1 = ‖(x : v.F) * (y : v.F)‖ :=
        (congrArg norm (congrArg Subtype.val e) |>.trans norm_one).symm
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mem_int.mp y.property)
  · intro h
    exact ⟨⟨(x : v.F)⁻¹, mem_int.mpr (by simp [h])⟩, Subtype.ext
      (mul_inv_cancel₀ (norm_pos_iff.mp (h.symm ▸ one_pos)))⟩

private lemma from_int (x : GL2 v.F) :
    (∃ y, GL2.map v.int.subtype y = x) ↔ x ∈ v.ballG := by
  rw [mem_ballG]
  constructor
  · rintro ⟨y,rfl⟩
    rw [det_map]
    exact ⟨mem_int.mp y.a.property, mem_int.mp y.b.property,
      mem_int.mp y.c.property, mem_int.mp y.d.property,
      (v.int_unit _).mp (det y).isUnit⟩
  · rintro ⟨ha,hb,hc,hd,ht⟩
    exact ⟨⟨⟨x.a,mem_int.mpr ha⟩, ⟨x.b,mem_int.mpr hb⟩, ⟨x.c,mem_int.mpr hc⟩,
      ⟨x.d,mem_int.mpr hd⟩, (v.int_unit _).mpr ht⟩, rfl⟩

lemma orb (s : v.F →+* v.F) (hn : ∀ x, ‖s x‖ = ‖x‖) {d : ℕ}
    (unit : ‖(d : v.F)‖ = 1) (pos : 0 < d) (per : ∀ x, s^[d] x = x)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ x, ‖x‖ = 1 ∧ ‖x - s^[i] x‖ = 1)
    {J : Subgroup (GL2 v.F)}
    (j : ∀ x, x ∈ J ↔ x ∈ v.ballG ∧ GL2.map s x = x)
    {B : Amp (GL2 v.F)} (b : B.Avg J) :
    (Amp.sub v.ballG).push (stamp s d) = B.push traceDet := by
  let r : v.int →+* v.int :=
    (s.comp v.int.subtype).codRestrict v.int (fun x =>
      mem_int.mpr ((hn x).le.trans (mem_int.mp x.property)))
  let q := v.int.subtype
  have link : Function.Semiconj q r s := fun _ => rfl
  have qi : Function.Injective q := Subtype.val_injective
  have iso : Isometry s := AddMonoidHomClass.isometry_of_norm _ hn
  have ir : Isometry r := fun x y => iso (q x) (q y)
  have lock (x) : GL2.map q (GL2.map r x) = GL2.map s (GL2.map q x) := rfl
  have cq : Continuous q := continuous_subtype_val
  have : CompactSpace v.int := isCompact_iff_compactSpace.mp v.int_compact
  have : CompactSpace (GL2 v.int) :=
    GL.closedEmbedding_coords.compactSpace
  let H := spool (GL2.map r)
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (show IsClosed (H : Set (GL2 v.int)) from
      isClosed_eq (GL2.continuous_map ir.continuous) continuous_id).isCompact

  have a : Amp.sub v.ballG = (haar _).push (GL2.map q) := by
    have eq : Subgroup.map (GL2.map q) ⊤ = v.ballG := by
      ext
      rw [← v.from_int, Subgroup.mem_map]
      simp [q]
    exact (avg_sub v.ballG_compact).unique
      (eq ▸ avg_haar.push (GL2.continuous_map cq))

  let down := (GL2.map q).comp H.subtype
  have cd : Continuous down := (GL2.continuous_map cq).comp continuous_subtype_val
  have be : B = (haar _).push down := by
    have eq : Subgroup.map down ⊤ = J := by
      ext y
      rw [j, ← v.from_int]
      constructor
      · rintro ⟨⟨x,(hx : GL2.map r _ = _)⟩,-,rfl⟩
        refine ⟨⟨x,rfl⟩, (lock x).symm.trans ?_⟩
        rw [hx]; rfl
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨⟨x, GL2.map_injective _ qi ((lock x).trans hx)⟩, trivial, rfl⟩
    exact b.unique (eq ▸ avg_haar.push cd)

  have loom : (haar H).push (fun x => traceDet x.1) =
      (haar _).push (stamp r d) := by
    have ju y : IsUnit y ↔ ‖q y‖ = 1 := v.int_unit _
    refine compact_loom (R := v.int) (fun x => (mem_int (v := v)).mp x.property) v.int_unit r ir pos
      (fun x => qi ((link.iterate_right d x).trans (per _))) ?_ ?_ _ _
      avg_haar.mass (fun x => avg_haar.left x trivial)
      avg_haar.mass (fun x => avg_haar.left x trivial)
    · rw [ju]
      rwa [map_natCast]
    · intro i hi
      obtain ⟨x,hx,ex⟩ := sep i hi
      refine ⟨⟨x,mem_int.mpr hx.le⟩,(ju _).mpr ?_⟩
      rw [map_sub, link.iterate_right i]
      exact ex

  have l := congrArg (Amp.push (Prod.map q q)) loom.symm
  have cp : Continuous (Prod.map q q) := cq.prodMap cq
  rw [push_push _ (continuous_stamp _ _ ir.continuous) cp,
      push_push _ (by fun_prop) cp] at l
  simp_rw [stamp, ← traceDet_map, glmap_bfold _ q link] at l
  rw [a, be, push_push _ (GL2.continuous_map cq) (continuous_stamp _ _ iso.continuous),
    push_push _ cd continuous_traceDet]
  exact l

end Spot

end OAI.NumberTheory.RankCircuits.LT
