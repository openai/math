module

public import OAI.NumberTheory.ShaFiniteness.Activation.EyeMore
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-!
# Reading a local degree gain

The index restricted to a cut is realized as a one-sided length discrepancy
in any sufficiently deep window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage Obj

theorem Tower.Sub.idx_gap {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) {L K P : T.Lat} (h : K ≤ P) (h' : P ≤ L) :
    U.idx L P = gap (U.cut L K) (P.cut L K) / M.unit := by
  let f := Lat.trim (le_refl L) h
  have he : f.ker = P.cut L K := Lat.ker_trim le_rfl h
  have hg : f.map (U.cut L K) = U.cut L P := U.rigid.cut_right h
  rw [U.idx_of_le h', ← hg, Hom.len_map, he]

namespace Board.Eye
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} {s : Stamp} {P : Board D W s}
variable (e : P.Eye)

abbrev film (L : (P.loc e.v).Lat) : e.bar.Cut := L.cut e.lat e.tail
abbrev gain (L : (P.loc e.v).Lat) (X : P.obj.Cut) := (P.red e.v X).idx e.lat L

variable {L K : (P.loc e.v).Lat}

theorem gain_eq (hl : e.tail ≤ L) (hh : L ≤ e.lat) (X) :
    e.gain L X = gap (e.trace X) (e.film L) := by
  rw [gain, Tower.Sub.idx_gap _ hl hh, W.unit, div_one]
  rfl

theorem map_film_le {A : D.Bop} (a : e.Valid A) (h : (P.hot e.v A).Sends L K) :
    (e.see A).map (e.film L) ≤ e.film K := by
  intro _ hx₀
  obtain ⟨_,hy,rfl⟩ := Hom.mem_map.mp hx₀
  obtain ⟨x,hx,rfl⟩ := Tower.Lat.mem_cut.mp hy
  exact Tower.Lat.mem_cut.mpr ⟨_,h hx,(e.see_cls a x).symm⟩

variable [W.Sound]

theorem gap_trace (X Y) : gap (e.trace X) (e.trace Y) ≤ e.depth * gap X Y := by
  rw [gap, e.len_trace, gap, mul_sub, ← e.len_trace (X ⊓ Y)]
  exact sub_le_sub_left (len_mono
    (le_inf (e.trace_mono inf_le_left) (e.trace_mono inf_le_right))) _

theorem gain_le (hl : e.tail ≤ L) (hh : L ≤ e.lat) (X) :
    e.gain L X ≤ e.depth * len X := by
  rw [e.gain_eq hl hh, ← e.len_trace]
  exact sub_le_self _ (Cut.len_nonneg _)

theorem gain_transfer {A : D.Bop} (a : e.Valid A)
    (hl : e.tail ≤ L) (hm : L ≤ K) (hh : K ≤ e.lat)
    {f : e.bar ⟶ₒ e.bar}
    (hf : f * e.see A = 1) (hmaps : f.map (e.film L) ≤ e.film K)
    {X Z} (h : (P.act A).map Z ≤ X) (Y) :
    e.gain K Y - e.gain L X ≤ e.depth * gap Y Z := by
  rw [sub_le_iff_le_add, e.gain_eq (hl.trans hm) hh, e.gain_eq hl (hm.trans hh)]
  refine (gap_triangle _ (e.trace Z) _).trans (add_le_add (e.gap_trace Y Z) ?_)
  have le := f.map_mono (e.map_trace_le a h)
  rw [← Hom.mul_map, hf, Hom.one_map] at le
  exact (gap_mono_left le _).trans ((gap_anti_right _ hmaps).trans (f.gap_map_le_map ..))

end Board.Eye
end OAI.NumberTheory.ShaFiniteness
