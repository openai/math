module
public import OAI.NumberTheory.ShaFiniteness.Bin.Probe
public import OAI.NumberTheory.ShaFiniteness.Fee.Monotone

/-!
# Inducing probe shrinkages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} {b : S.Bin} {e : Gate →* Gate}
  {h : b.Respects e} (r : Rack h) (s : S.menu) (p : Fee.Probe D)

/-- The inherited lattice satisfies the extra conditions. -/
theorem ind_clips_le (u) :
    b.ind s u (S.clips b.H s p u) ≤ r.cabinet.shrink s p u := by
  have sub : b.ind s u (S.clips b.H s p u) ≤ (r.cabinet.slot s).base u :=
    Tower.Sub.intervalLat_mono _ _ (b.rLe s u) (b.valid.clips_le s p u)
  by_cases hu : Unram D.K u.1
  · rwa [r.cabinet.shrink_eq s p ((r.cabinet.slot s).enf_eq hu)]
  intro x hx
  refine (r.cabinet.mem_shrink s p).mpr ⟨sub hx, fun T k => ?_⟩
  have ok := p.okExtra T k
  apply h.sends_patch s ok.rat u _ hx
  change ((S.slot s).hot u (D.rename e T)).Sends _ (S.basesWith S.view b.H s u)
  rw [D.rename_pure e ok.pure,S.clips_ram b.H s p hu,b.valid.current.bases_ram s hu]
  exact fun _ hy => ((S.mem_shrink s p).mp hy).2 T k

variable (b) in
theorem ind_clips_fin :
    ∀ᶠ u in cofinite, b.ind s u (S.clips b.H s p u) = (b.spanFace s).base u := by
  filter_upwards [S.clips_fin b.H s p,S.bases_fin b.H s] with u hu ku
  exact congrArg (b.ind s u) (hu.trans ku.symm)

theorem deg_ind_clips_le (w X) :
    (S.clipped b.H s p (b.a+w)).deg (b.pre s X) +
      ↑(-(S.clipped b.H s p (b.a+w)).price (b.vLo s)) ≤
      (r.cabinet.shrunk s p w).deg X := by
  unfold pre
  erw [← Bundle.deg_interval _ _ _ (b.vLe s)
    ((S.good_clipped b.H s p (b.a+w)).mpr (b.fine_lo.good_view s))
    ((S.good_clipped b.H s p (b.a+w)).mpr (b.fine_hi.good_view s))]
  have k := ((r.cabinet.shrunk s p w).integral_shrink
    (fun u => b.ind s u (S.clips b.H s p u))
    (((ind_clips_fin b s p).and (r.cabinet.shrink_fin s p)).mono
      (fun _ h => h.1.trans h.2.symm))
    (r.ind_clips_le s p)).map_inj (fun _ _ h => h) X
  erw [Hom.id_map] at k
  exact k

theorem price_clips_le (w) :
    (S.clipped b.H s p (b.a+w)).price (S.probe s p ⊓ b.vHi s) -
      (S.clipped b.H s p (b.a+w)).price (S.probe s p ⊓ b.vLo s) ≤
      (r.cabinet.shrunk s p w).price (r.cabinet.probe s p) := by
  let A := S.clipped b.H s p (b.a+w)
  have xl : A.Good (b.vLo s) := (S.good_clipped ..).mpr (b.fine_lo.good_view s)
  have xh : A.Good (b.vHi s) := (S.good_clipped ..).mpr (b.fine_hi.good_view s)
  have xp : A.Good (S.probe s p) := (S.good_clipped ..).mpr (S.good_probe s p)
  have j := A.supermod (b.vLo s) (S.probe s p ⊓ b.vHi s)
  rw [inf_left_comm,inf_eq_left.mpr (b.vLe s),xl.price,(xp.inf xh).price,(xp.inf xl).price,
    (xl.sup (xp.inf xh)).price,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at j
  have k := r.deg_ind_clips_le s p w (r.cabinet.probe s p)
  rw [r.pre_probe,(r.cabinet.good_shrunk_probe s p w).price] at k
  dsimp only [A] at *
  rw [(xl.sup (xp.inf xh)).price,← WithBot.coe_add,WithBot.coe_le_coe] at k
  linarith only [j,k]

theorem extra_le :
    r.cabinet.extra s p ≤ S.pot b.H s p b.hi - S.pot b.H s p b.lo := by
  have hw := mul_le_mul_of_nonneg_left (b.opt_lo.bound b.fine_hi.small)
    (mul_nonneg (sub_nonneg.mpr (p.keep_le_one S.menu s.val)) s.val.nu_pos.le)
  rw [S.pot_shift b.H s p b.fine_hi b.sp_hi b.a,
    S.pot_shift b.H s p b.fine_lo b.sp_lo b.a,
    prong,prong,Cabinet.extra]
  have P : r.cabinet.ordinary s = _ := b.span_mass s s.val.width
  rw [P]
  have hl := r.price_clips_le s p s.val.width
  unfold vLo vHi at *
  linarith only [hw,hl]

end OAI.NumberTheory.ShaFiniteness.FS.Bin.Rack
