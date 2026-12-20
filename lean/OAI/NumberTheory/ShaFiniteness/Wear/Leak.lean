module
public import OAI.NumberTheory.ShaFiniteness.Wear.Cut
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Hot
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Models
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Budget
public import OAI.NumberTheory.ShaFiniteness.Initial.BriefChange

/-!
# Leakage transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Play} {S : Square u.d} {P : RCPortal u.venue S.W} (b : GaugeBook u S P) (s : S.menu)

private theorem lat_base (v : FinPlace u.d.K) :
    ((b.slip s).sep v).lat (u.z.changeY _ _ .canon .sep).range = (S.slot s).base v := by
  have k := ((b.slip s).can v).onto_base ((b.slip s).sep v) _ (u.brief_changeY s.val v.1)
  rw [(b.slip s).changeY,(b.slip s).base_can] at k
  refine le_antisymm (fun x hx => ?_) k.sends
  obtain ⟨y,hy,rfl⟩ := k.lift x hx
  exact hy

private theorem local_st (X) (v : FinPlace u.d.K) :
    HasSt (u.venue.leak v _ (u.paint s.val v.1 X) (u.z.changeY _ _ .canon .sep).range)
      (((S.slot s).red v ((b.slip s).cold.cut X)).idx ((S.slot s).enf v) ((S.slot s).base v)) := by
  rw [←(b.slip s).base_sep, ←b.lat_base s]
  convert RC.Heat.Link.Models.base_idx ((b.slip s).red v X) (u.brief_changeY ..) using 1
  rw [Venue.leak, Venue.leak, HX.Obj.Sub.leak_eq, HX.Obj.Sub.leak_eq,
    Hom.image_sup, sup_assoc, sup_idem]

private theorem bleed_st (X) (p) :
    HasSt (u.faded s.val p X)
      ((S.slot s).bleed (S.slot s).base ((b.slip s).cold.cut X) p) := by
  rw [faded, ←(u.venue.panels p).sum_leak]
  exact RC.st_sum _ fun v _ => u.venue.st_share P.weight ⟨p,v⟩ (b.local_st s X _)

include b

theorem leakLaw (hm : S.menu = ⊤) (h : u.Guarded) : S.LeakLaw := by
  intro s ι _ g lo hi w
  rw [←b.cut_shadow hm s lo, ←b.cut_shadow hm s hi, ←b.cut_play]
  apply Finset.sum_le_sum
  intro p _
  rw [(b.bleed_st s _ p).le (b.bleed_st s _ p)]
  exact .of_le (h s.val p g lo hi w)

end OAI.NumberTheory.ShaFiniteness.Init.GaugeBook
