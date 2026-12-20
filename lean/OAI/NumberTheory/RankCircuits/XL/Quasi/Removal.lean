module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Access
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Reduction

/-!
# Remove the anomaly by Hecke and oddness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open PowerSeries _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

namespace Vertical

variable {δ : Derivation ℤ QField QField} {p : Pack} {f : ZSer}

def across (δ : Derivation ℤ QField QField) (s : PowerSeries ℂ) (u : Aff) : QField :=
  (u.m:QField) * δ (incl (u.sub s))

lemma across_e2 (hv : Vertical δ) (u : Aff) : across δ e2 u = 1 := by
  have z := hv.vanish u.pos (u.defect e2_moderate)
  rw [Nat.cast_smul_eq_nsmul,map_sub,map_sub,hv.rise,map_nsmul,map_nsmul,nsmul_eq_mul] at z
  exact sub_eq_zero.mp z

lemma across_eq (hv : Vertical δ) (hp : p.eval f = 0) (u : Aff) :
    incl (u.sub (castS (anomaly * p.marked Quad.l f))) * across δ (castS f) u =
      incl (u.sub (castS (-(f * p.marked Quad.i f)))) := by
  let j := incl.comp (u.sub.comp castS)
  have e := Pack.vertical_identity hp j (hv.vanish u.pos u.tower_sub)
    (hv.vanish u.pos u.disc_sub)
  have a : ↑u.m * δ (j anomaly) = 1 := by
    unfold j; rw [RingHom.comp_apply,RingHom.comp_apply,cast_anomaly]
    exact hv.across_e2 u
  change j _ * (_ * δ (j f)) = j _
  rw [mul_left_comm, e, mul_left_comm, a, mul_one]

variable {B : ℕ} {a : ℕ → ℤ}

lemma across_trace (δ : Derivation ℤ QField QField) (h : RoughHecke B a)
    {l : ℕ} (hl : l.Prime) (hb : B < l) :
    a l * across δ (intSeries a) (Aff.dil l hl.ne_zero) =
      across δ (intSeries a) (Aff.dil (l^2) (pow_ne_zero _ hl.ne_zero)) +
        ∑ j ∈ Finset.range l, across δ (intSeries a) (Aff.twist l hl.ne_zero j) := by
  have e := congrArg (fun s => δ (incl s)) (h.trace hl hb)
  simp only [map_zsmul,map_nsmul,map_add,map_sum] at e
  simp only [zsmul_eq_mul,nsmul_eq_mul] at e
  simpa only [across,Aff.dil,Aff.twist,Nat.cast_one,one_mul] using e

private lemma unit_odd (n d : PowerSeries ℂ)
    (nn : constantCoeff n ≠ 0) (dn : constantCoeff d ≠ 0)
    (z : QField) (h : incl d * z = incl n)
    (hm : incl (rescale (-1) d) * -z = incl (rescale (-1) n)) : False := by
  have e : d * rescale (-1) n + rescale (-1) d * n = 0 := by
    apply incl_injective
    rw [map_add,map_mul,map_mul,← h,← hm,map_zero]
    ring
  have c := congrArg constantCoeff e
  rw [map_add,map_mul,map_mul,map_zero] at c
  have cr (x : PowerSeries ℂ) : constantCoeff (rescale (-1) x) = constantCoeff x := by
    simpa only [coeff_zero_eq_constantCoeff,pow_zero,one_mul] using coeff_rescale x (-1) 0
  rw [cr,cr,← two_mul] at c
  exact mul_ne_zero two_ne_zero (mul_ne_zero dn nn) c

private lemma no_odd (n d : ZSer) (nn : n ≠ 0) (dn : d ≠ 0)
    (ord : order n = order d)
    (z : QField) (h : incl (castS d) * z = incl (castS n))
    (hm : incl (rescale (-1) (castS d)) * -z = incl (rescale (-1) (castS n))) : False := by
  let e : ZSer := X^(order n).toNat
  have ne : castS e ≠ 0 := (map_ne_zero_iff castS castS_injective).mpr (pow_ne_zero _ X_ne_zero)
  have en : e * divXPowOrder n = n := X_pow_order_mul_divXPowOrder
  have ed : e * divXPowOrder d = d := by
    unfold e; rw [ord]; exact X_pow_order_mul_divXPowOrder
  have nz {s : ZSer} (ns : s ≠ 0) : constantCoeff (castS (divXPowOrder s)) ≠ 0 := by
    have e := coeff_castS (divXPowOrder s) 0
    simp only [coeff_zero_eq_constantCoeff] at e
    rw [e]
    simpa [constantCoeff_divXPowOrder_eq_zero_iff]
  refine unit_odd _ _ (nz nn) (nz dn) z ?_ ?_
  · apply mul_left_cancel₀ ((map_ne_zero_iff incl incl_injective).mpr ne)
    rw [← mul_assoc,← map_mul,← map_mul,ed,h,← map_mul,← map_mul,en]
  · have ne' := (map_ne_zero_iff _ (rescale_injective (neg_ne_zero.mpr one_ne_zero))).mpr ne
    apply mul_left_cancel₀ ((map_ne_zero_iff incl incl_injective).mpr ne')
    rw [← mul_assoc,← map_mul,← map_mul,← map_mul,ed,hm,
      ← map_mul,← map_mul,← map_mul,en]

theorem removal (h : RoughHecke B a) {w : ℕ} (hp : p.Homog 2 w)
    (hi : p.Irred (PowerSeries.mk a)) :
    ∃ k, ∀ x ∈ p.s, x.i = k := by
  obtain ⟨δ,hv⟩ := exists_vertical
  apply hi.fixed
  by_contra hn
  let f := PowerSeries.mk a
  let n := -(f * p.marked Quad.i f)
  let d := anomaly * p.marked Quad.l f
  have nn : n ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.series_ne hn)
  have dn : d ≠ 0 := mul_ne_zero anomaly_ne (hi.marked_l_ne hp h.series_ne)
  have eq (u : Aff) :
      incl (u.sub (castS d)) * across δ (intSeries a) u = incl (u.sub (castS n)) := by
    rw [← castS_mk]
    exact hv.across_eq hi.1 u
  have ord := Reduction.orders B n d _ nn dn eq
    (fun l hl hb => ⟨a l,across_trace δ h hl hb⟩)
  refine no_odd n d nn dn ord (δ (incl (intSeries a))) ?_ ?_
  · have e := eq (Aff.dil 1 one_ne_zero)
    rw [across,Aff.sub_dil,Aff.sub_dil,Aff.sub_dil] at e
    simpa [Aff.dil] using e
  · have e := eq (Aff.twist 2 (by decide) 1)
    rw [across,h.series_odd,map_neg,map_neg,Aff.sub_twist,Aff.sub_twist] at e
    simpa [Aff.twist,root_two] using e

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
