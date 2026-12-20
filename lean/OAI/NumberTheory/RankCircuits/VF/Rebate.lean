/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Length
public import OAI.NumberTheory.RankCircuits.Pool.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

namespace Region

variable [PlaceAPI]
variable {z : Archive} {a : Flank} (r : Region z a)

/-- Join deficiency in the pool fits under WC rebate. -/
theorem send_rebate (U V) :
    (r.send (U ⊔ V)).leak (r.send U ⊔ r.send V) ≤
      r.body.rebate r.body (Hom.id _) U V := by
  cases a
  · exact z.main.poolLow_rebate z.vf (fun ⦃_⦄ => z.pool_pays r.low) (fun ⦃_⦄ => z.pool_coat r.low) _ _ _
  · exact z.main.poolHigh_rebate z.vf (fun ⦃_⦄ => z.pool_pays r.low) (fun ⦃_⦄ => z.pool_coat r.low) _ _ _

theorem expense_rebate {U V} (u : z.main.r.Mod (r.body.d U).val) (v : z.main.r.Mod (r.body.d V).val) :
    r.expense (U ⊓ V) + r.expense (U ⊔ V) +
      (r.send (U ⊔ V)).leak (r.send U ⊔ r.send V) / r.base
      ≤ₐ[z.main.G.res z.vf.f.v] r.expense U + r.expense V := by
  have h := r.body.arrow_id.grade_rebate U V u v
  rw [Hom.id_stop,Hom.id_pass] at h
  simp only [expense,← add_div]
  have i :
      - (r.body.d (U ⊓ V)).val + - (r.body.d (U ⊔ V)).val +
        ((r.send (U ⊔ V)).leak (r.send U ⊔ r.send V)).val
        ≤ₐ[z.vf.f.v] - (r.body.d U).val + - (r.body.d V).val := by
    rtrop -triggers only [h,r.send_rebate U V,f_r z]
  rtrop -triggers only [r.base_div i,edge_v (f_G z)]

variable [SQ.Passage]
variable {r} {U V : (z.main.X r.slot).Sub} (u : r.Brisk U) (v : r.Brisk V)
include u v

theorem Brisk.join :
    (r.send (U ⊔ V)).leak (r.send U ⊔ r.send V) / (z.Pool r.s).unit
      =ₐ[z.main.G.res brisk.v] 0 := by
  have e := r.expense_rebate (u.mod.mono (f_r z)) (v.mod.mono (f_r z))
  have p : 0 ≤ (r.send (U ⊔ V)).leak (r.send U ⊔ r.send V) := Sub.leak_nonneg ..
  rtrop -triggers only [e,u,v,u.sup v,u.inf v,p,r.base_pos,r.base_tiny,
    brisk_pin.le.trans (pin_f z),edge_v (f_G z),edge_v (brisk_G z)]

theorem Brisk.leak :
    (r.send U).leak (r.send V) / (z.Pool r.s).unit
      =ₐ[z.main.G.res brisk.v] U.leak V / (z.main.X r.slot).volumeUnit := by
  have e := u.join v
  rw [Sub.leak,inf_eq_right.mpr (sup_le (r.send.mono le_sup_left)
    (r.send.mono le_sup_right)),sub_div] at e
  rw [Sub.leak_eq,Sub.leak_eq,sub_div,sub_div]
  trop -triggers only [e,v.length,(u.sup v).length]

end Region
end OAI.NumberTheory.RankCircuits.VF
