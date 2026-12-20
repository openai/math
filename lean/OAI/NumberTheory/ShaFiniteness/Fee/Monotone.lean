module
public import OAI.NumberTheory.ShaFiniteness.Fee.Ends

/-!
# Multigrading potential is monotone on optimizer chains
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] (S : FS D) (B : S.tape.Hist) (s : S.menu)
  (p : Fee.Probe D)

theorem good_clipped (w) {X} :
    (S.clipped B s p w).Good X ↔ (S.slot s).Good X :=
  (Bundle.good_modify _).trans ((S.slot s).good_can w)

/-- Adjust the critical width used to compute a potential. -/
theorem pot_shift {X} (h : S.Fine X) (k : S.tape.Sp X) (a) :
    S.pot B s p X = S.prong B s p X (a + s.val.width) -
      (1 - p.keep S.menu s.val) * s.val.nu * (S.tape.deg B X + a * len X) := by
  have hx := (S.mask_probe s p).inf (.view h)
  unfold pot prong
  rw [S.price_view_width h.good s (h.good_view s) s.val.width (a + _)]
  unfold clipped
  rw [(S.slot s).price_width_modify hx.cal hx.good s.val.width (a + _),
    h.good.len_probe_inf_view s p k, S.tie.len_view s h.good, ← s.val.rate_mul]
  ring

namespace Valid
variable {S B} {X Y : S.tape.Cut} {a b : ℝ}

theorem integral_clipped (h : S.Valid B) (w) :
    (S.clipped B s p w).Integral (S.charged B s w) (S.slot s).obj.id :=
  (S.charged B s w).integral_shrink (S.clips B s p)
    (((S.clips_fin B s p).and (S.bases_fin B s)).mono (fun _ h => h.1.trans h.2.symm))
    (h.clips_le s p)

theorem prong_mono (h : S.Valid B) (hx : S.Fine X) (hy : S.Fine Y) (oy : S.tape.Opt B b Y)
    (le : X ≤ Y) {w} (hw : b + s.val.width ≤ w) :
    S.prong B s p X w ≤ S.prong B s p Y w := by
  have q := h.quote hy oy s hw
  have k := (h.integral_clipped s p w).grade (S.probe s p ⊓ S.view s Y) (S.view s X)
  have e := (S.tie.view_le_view s hx.good hy.good).mpr le
  have gx := (S.good_charged B s w).mpr (hx.good_view s)
  have px := (S.good_clipped B s p w).mpr ((S.good_probe s p).inf (hx.good_view s))
  have py := (S.good_clipped B s p w).mpr ((S.good_probe s p).inf (hy.good_view s))
  have gz := (S.good_charged B s w).mpr
    (((S.good_probe s p).inf (hy.good_view s)).sup (hx.good_view s))
  erw [Stage.Obj.Hom.id_comap,Stage.Obj.Hom.id_map,inf_assoc,inf_eq_right.mpr e,py.price,gx.price,
    px.price,gz.price,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at k
  unfold prong
  linarith only [k,q.le_zero (sup_le inf_le_right e) gz]

theorem pot_mono (h : S.Valid B) (k : B.On S.tape.Sp)
    (hx : S.Fine X) (kx : S.tape.Sp X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (ky : S.tape.Sp Y) (oy : S.tape.Opt B b Y)
    (le : X ≤ Y) (ab : a ≤ b) :
    S.pot B s p X ≤ S.pot B s p Y := by
  refine telescope (fun Z => S.Fine Z ∧ S.tape.Sp Z)
    (fun w => ⟨h.fine_hn w,S.tape.sp_hn k w⟩) _
    ((1 - p.keep S.menu s.val) * s.val.nu) ?_ ox oy ⟨hx,kx⟩ ⟨hy,ky⟩ le ab
  intro a b x y ox oy px py le _
  rw [S.pot_shift B s p px.1 px.2 b,S.pot_shift B s p py.1 py.2 b]
  linear_combination h.prong_mono s p px.1 py.1 oy le le_rfl +
    mul_le_mul_of_nonneg_left (ox.bound py.1.small)
      (mul_nonneg (sub_nonneg.mpr (p.keep_le_one S.menu s.val)) s.val.nu_pos.le)

theorem phi_mono (h : S.Valid B) (k : B.On S.tape.Sp)
    (hx : S.Fine X) (kx : S.tape.Sp X) (ox : S.tape.Opt B a X)
    (hy : S.Fine Y) (ky : S.tape.Sp Y) (oy : S.tape.Opt B b Y)
    (le : X ≤ Y) (ab : a ≤ b) (f) :
    S.phi B f X ≤ S.phi B f Y := by
  unfold phi
  split
  · exact h.pot_mono _ _ k hx kx ox hy ky oy le ab
  · exact le_rfl

end Valid
end OAI.NumberTheory.ShaFiniteness.FS
