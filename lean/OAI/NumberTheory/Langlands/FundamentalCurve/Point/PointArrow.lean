module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointTan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tangent specialization at a point

At a point specializing all codes to clear cuts on a neutral
biproduct, strict arrows specialize to integral ones. The latter are
determined uniquely by the reading.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

namespace Point

variable (x : Point R) {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem watch_read : x.rep.watch.read = x.coord := funext x.len_rep

theorem watch_strict (hf : A.StrictAt B x f) : A.StrictAt B x.rep.watch.read f :=
  x.watch_read.symm ▸ hf


private theorem from_cut (ha : A.Neutral) (hf : A.StrictAt B x f)
    (V : Sb (Langlands.bip A.obj B.obj)) (hv : NeutralObj V.obj) [IsBundle V.quot]
    (same : x.rep.watch.F.sub (A.graph B f) = x.rep.watch.F.sub V) :
    ∃ i : Mor A.obj B.obj, x.rep.watch.F.map i = x.rep.watch.sp A B f := by
  let w := x.rep.watch
  let a : Mor V.obj A.obj := V.incl ≫ₐ bip.fst
  let b : Mor V.obj B.obj := V.incl ≫ₐ bip.snd
  have hs := x.watch_strict hf
  have hg : (w.F.map (A.graph B f).incl).Monic := by
    apply Mor.Monic.of_seq (g := w.F.map bip.fst)
    rw [← w.F.map_seq]
    exact (w.src_iso hs).monic
  have em : (w.F.map V.incl).Monic := (w.map_short V.short).monic
  have he : (w.F.map V.incl).range = (w.F.map (A.graph B f).incl).range := same.symm
  let e := em.iso hg he
  have e₁ : e.hom ≫ₐ w.F.map (A.src B f) = w.F.map a := by
    rw [Bundle.src, w.F.map_seq, ← Mor.seq_assoc, Mor.Monic.iso_hom, ← w.F.map_seq]
  have e₂ : e.hom ≫ₐ w.F.map (A.tgt B f) = w.F.map b := by
    rw [Bundle.tgt, w.F.map_seq, ← Mor.seq_assoc, Mor.Monic.iso_hom, ← w.F.map_seq]
  have eh : (w.F.map a).IsIso := by rw [← e₁]; exact e.hom_isIso.seq (w.src_iso hs)

  have pos : 0 < w.scale := zero_lt_one
  have h : a.IsIso := (w.mono_neutral pos hv ha.obj eh.monic).isIso
    (w.epi_neutral pos hv ha.obj eh.epic)
  refine ⟨h.iso.inv ≫ₐ b, ?_⟩
  change w.F.map _ = w.sp A B f
  apply eh.epic.cancel.mp
  have hb : a ≫ₐ h.iso.inv ≫ₐ b = b := h.iso.hom_inv_seq _
  rw [← w.F.map_seq, hb, ← e₁, Mor.seq_assoc, w.src_sp hs, e₂]

theorem exists_tan (ha : A.Neutral) (hb : B.Neutral) (hc : x.ClearAt (A.bip B))
    (hf : A.StrictAt B x f) :
    ∃ i : Mor A.obj B.obj, x.rep.watch.F.map i = x.rep.watch.sp A B f := by
  obtain ⟨V, hv, he⟩ := hc _ hf.rat
  unfold Bundle.Clear at hv
  have h : (A.bip B).Rational V := by rw [← Bundle.d_ne_bot, hv]; simp
  have := h.isSat.2
  rw [h.d_eq] at hv
  exact x.from_cut ha hf _ ((ha.bip hb).obj.sub _ (by exact_mod_cast hv)) he


theorem map_tan (ha : A.Neutral) (hb : B.Neutral) (hc : x.ClearAt (A.bip B))
    (hf : A.StrictAt B x f) :
    x.rep.watch.F.map (x.tan A B f) = x.rep.watch.sp A B f := by
  rw [tan, dite_eq_left (x.exists_tan ha hb hc hf)]
  exact (x.exists_tan ha hb hc hf).choose_spec

theorem faithful_neutral (ha : A.Neutral) (hb : B.Neutral) :
    Function.Injective (fun i : Mor A.obj B.obj => x.rep.watch.F.map i) :=
  x.rep.watch.faithful_neutral zero_lt_one ha.obj hb.obj

theorem rank_sp (hf : A.StrictAt B x f) :
    (len _).rk (x.rep.watch.sp A B f) = A.obsRank B x f := by
  rw [x.rep.watch.rank_sp (x.watch_strict hf), watch_read]

theorem rk_tan (ha : A.Neutral) (hb : B.Neutral) (hc : x.ClearAt (A.bip B))
    (hf : A.StrictAt B x f) :
    R.rk (x.tan A B f).range.obj = A.obsRank B x f := by
  rw [← x.rank_sp hf, ← x.map_tan ha hb hc hf, x.rep.watch.rank_neutral ha.obj hb.obj]
  exact (one_mul _).symm


theorem map_eq_sp_iff (hf : A.StrictAt B x f) (i : Mor A.obj B.obj) :
    x.rep.watch.F.map i = x.rep.watch.sp A B f ↔ A.obsRank B x (A.map B i - f) = 0 := by
  have hi := x.probe.strictAt (A.integral_map B i)
  rw [sub_eq_add_neg, ← x.rank_sp (hi.add x.probe hf.neg), (len_faithful _).rk_eq_zero,
    x.rep.watch.sp_add (x.watch_strict hi) (x.watch_strict hf.neg),
    x.rep.watch.sp_neg (x.watch_strict hf), x.rep.watch.sp_map, ← sub_eq_add_neg, sub_eq_zero]

theorem eq_tan_iff (ha : A.Neutral) (hb : B.Neutral) (hc : x.ClearAt (A.bip B))
    (hf : A.StrictAt B x f) (i : Mor A.obj B.obj) :
    i = x.tan A B f ↔ A.obsRank B x (A.map B i - f) = 0 := by
  rw [← x.map_eq_sp_iff hf, ← x.map_tan ha hb hc hf]
  exact (x.faithful_neutral ha hb).eq_iff.symm

theorem isClosed_strict (A B : R.Bundle) (f : Mor A.gen B.gen) :
    IsClosed {x : Point R | A.StrictAt B x f} := by
  by_cases hf : A.Rat B f
  · have e : {x : Point R | A.StrictAt B x f} = {x : Point R | A.obsDefect B x f = 0} := by
      ext; exact ⟨fun h => h.eq, fun h => ⟨hf, h⟩⟩
    rw [e]; exact isClosed_eq (continuous_apply _) continuous_const
  · have e : {x : Point R | A.StrictAt B x f} = ∅ := Set.eq_empty_of_forall_notMem
      fun _ h => hf h.rat
    rw [e]; exact isClosed_empty


theorem continuous_obsRank (A B : R.Bundle) (f : Mor A.gen B.gen) :
    Continuous (fun x : Point R => A.obsRank B x f) :=
  (continuous_apply _).sub (continuous_apply _)

theorem strict_generic (hf : A.Rat B f) : A.StrictAt B (generic R) f := by
  refine ⟨hf, ?_⟩
  rw [Bundle.obsDefect, generic_apply]
  have h := R.rk_exact (A.domain B f).short
  rw [(A.fiber_top_iff_rk _).mp hf.fiber_domain] at h
  exact add_eq_left.mp h.symm

theorem obsRank_generic (hf : A.Rat B f) : A.obsRank B (generic R) f = (len _).rk f := by
  rw [Bundle.obsRank, generic_apply, generic_apply, R.rk_exact (A.im B f).short,
    add_sub_cancel_right, ← B.rank_fiber, hf.fiber_im]
  rfl
