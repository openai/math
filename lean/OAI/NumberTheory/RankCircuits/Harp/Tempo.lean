/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Recital
public import OAI.NumberTheory.RankCircuits.Harp.Portfolio

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Harp
open Matrix

abbrev Gram := HMatrix Col Col ℝ

@[internal] def covary (b : Tile) : Gram :=
  htrans (hm (brace b)) * hm (brace b)

theorem rows_gram (C : Gram) (i j) :
    (C * htrans C : Gram) i j = hsum (fun k => C i k * C j k) := by
  standardize
  rw [FMeasure.eval_count,Matrix.mul_apply]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

end Harp

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

namespace Recital

variable {z} (a : z.Recital g r t X)

theorem costs_query (s : Spans z.E g r t v q) (p : Priced T) :
    a.toResonates.Costs (z.rowQuery r v T q X)
      (fun b i j => profile z.E r t v q b i * profile z.E r t v q b j) := by
  simpa only [rowQuery,register_rod,profile_entry] using
    a.toResonates.costs_peep v p s.fine s.mods

theorem costs_stem (u : Sound g s) :
    a.toResonates.Costs (z.harp.dense (stem z.E r t s) X)
      (fun b i j => weight s b i * weight s b j) := by
  have d := u.spans (E:=z.E) (r:=r) a.zone a.clock
  rw [z.dense_stem _ a.clock u.sized]
  simpa only [register_rod,Stencil.rod,← profile_entry,profile_weight u.sized] using
    a.toResonates.costs_duet (vec s) d.fine d.mods

theorem costs_stem_of (u : Sound g s) (v : Tile → Vec)
    (e : ∀ b, g.Tiny (hvnorm (weight s b - v b))) :
    a.toResonates.Costs (z.harp.dense (stem z.E r t s) X)
      (fun b i j => v b i * v b j) := by
  refine (a.costs_stem u).atMatrix fun b i j => ?_
  have h k : v b k =ₐ[g.v] weight s b k := by
    have p := entry_le_hvnorm (weight s b - v b) k
    rw [Arr.sub_apply] at p
    trop only [p,e b]
  have m' k : g.Mod (weight s b k) := by trop only [u.mod b,entry_le_hvnorm (weight s b) k]
  xtrop only [h i,h j,m' i,m' j]

theorem costs_ax (hx : g.Mod (hvnorm x)) :
    a.toResonates.Costs (z.rowAx r t x X)
      (fun b i j => aim x b i * aim x b j) :=
  a.costs_stem_of (physical_sound a.zone hx) _ (fun b => by trop only [a.zone,physical_close x b])

theorem costs_extra (k) :
    a.toResonates.Costs (z.harp.dense (stem z.E r t (extra k)) X)
      (fun b i j => reserve b i k * reserve b j k) := by
  refine (a.costs_stem_of (extra_sound a.zone k) (fun b => hcol (reserve b) k)
    (fun b => by trop only [a.zone,extra_close k b])).atMatrix fun b i j => ?_
  rw [show hcol (reserve b) k i = reserve b i k by standardize; rfl,
    show hcol (reserve b) k j = reserve b j k by standardize; rfl]
  trop

theorem costs_axis (k) :
    a.toResonates.Costs (z.harp.dense (stem z.E r t (axis k)) X)
      (fun _ i j => (1 : Gram) i k * (1 : Gram) j k) := by
  refine (a.costs_stem (axis_sound _ _)).atMatrix fun b i j => ?_
  have e (i) : weight (axis k) b i = (1 : Gram) i k := by
    rw [axis_weight]; standardize; simp [Pi.single_apply,Matrix.one_apply]
  rw [e,e]; trop

variable [z.PitchEngine]

theorem costs_columns {u : Col → topS.R} {C : Tile → Gram}
    (h : ∀ k, a.toResonates.Costs (u k) (fun b i j => C b i k * C b j k))
    (lu : Legal u := by legal) (lc : Legal C := by legal) :
    a.toResonates.Costs (Scale.sum u)
      (fun b i j => (C b * htrans (C b) : Gram) i j) := by
  have := a.zone.small
  simp only [rows_gram]
  exact Resonates.Costs.sum h

theorem costs_bank :
    a.toResonates.Costs (z.rowBank r t X)
      (fun _ i j => (1 : Gram) i j) := by
  rw [rowBank,bank,Instrument.dense,Instrument.band_sum_apply]
  have d := a.costs_columns (C:=fun _ => 1) (u:=fun k =>
    z.harp.band (topAudible 0) (stem z.E r t (axis k)) X) a.costs_axis
  simpa only [show htrans (1 : Gram) = 1 by standardize; simp, mul_one] using d

theorem costs_sum :
    a.toResonates.Costs (z.rowSum r t X)
      (fun b i j => m⁻¹ * covary b i j) := by
  let e := fun k => z.harp.band (topAudible 0) (stem z.E r t (extra k)) X
  have s := a.costs_columns (C:=fun b => reserve b) (u:=e) a.costs_extra
  have d := ((a.costs_bank.scale hedge (by trop [a.zone])).add s).scale m⁻¹ (by trop [a.zone])
  refine d.adjust ?_ ?_
  · have eq : z.rowSum r t X =
        topS.res m⁻¹ * (topS.res hedge * z.rowBank r t X + Scale.sum e) := by
      rw [rowSum,j,Instrument.dense,Instrument.band_scale,Instrument.band_add,Instrument.band_scale,
        Loss.smul_apply, Loss.add_apply,Loss.smul_apply,Instrument.band_sum_apply,
        max_eq_left (by rtrop),max_eq_left (by rtrop)]
    rw [eq]; simp only [Scale.R.val_mul,Scale.R.val_add]
    xrtrop only [a.zone,a.costs_bank.mod,s.mod]
  · intro b i j
    have : covary b i j =
        hedge * (1 : Gram) i j + (reserve b * htrans (reserve b) : Gram) i j := by
      rw [covary,← reserve_gram]
      standardize; rfl
    rw [this]; trop

theorem costs_trace :
    a.toResonates.Costs (m * (z.rowSum r t X).val) (fun b i j => covary b i j) := by
  refine (a.costs_sum.scale m (by trop [a.zone])).atMatrix fun b i j => ?_
  rw [mul_inv_cancel_left₀ (by trop : m ≠ 0)]
  trop

include a in
theorem trace :
    (Scale.sum (fun k => z.rowAx r t (hsingle k 1) X)).val
      =ₐ[g.v] m * (z.rowSum r t X).val := by
  refine (a.costs_columns (C:=fun b => htrans (hm (brace b))) ?_).eq a.costs_trace ?_
  · intro k
    refine (a.costs_ax (by trop)).atMatrix fun b i j => ?_
    have e (i) : aim (hsingle k 1) b i = htrans (hm (brace b)) i k := by
      standardize; simp
    rw [e,e]; trop
  · intro b i j
    rw [show htrans (htrans (hm (brace b))) = hm (brace b) by standardize; simp, covary]
    trop

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
