/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Swatch
public import OAI.NumberTheory.RankCircuits.Rectangle.Cinders
public import OAI.NumberTheory.RankCircuits.Square.Budget

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory


/-- Total volume shift. -/
def index (z : Station) (s : Slot) (M : Swatch) : z.G.R :=
  Scale.sumOn z.primes (fun p => z.cost s p (M p))

@[legal] theorem legal_index (z : Station) : Legal z.index := by unfold index; legal

abbrev change (z : Station) (s : Slot) (M N : Swatch) (p : HPrime) :=
  z.changeY s p (M p) (N p)

@[legal] theorem legal_change (z : Station) : Legal z.change := by unfold change; legal

variable (z : Station) {s : Slot} {M N : Swatch}

theorem index_canon (hs : z.Live s) : z.index s .canon = 0 := by
  simp only [index,Swatch.canon_at]
  rw [Scale.sumOn_congr _ (g:=fun _ => 0) (h:=fun p hp => z.cost_canon hs hp)]
  · simp
  all_goals legal

theorem index_twist (hs : z.Live s) (hm : z.Worn M)
    {p e} (hp : z.Has p) (he : z.d.Mod (z.load e)) :
    z.index s (M.twist p e) = z.index s M - z.G.res (z.fare p e * s.nu) := by
  unfold index
  rw [← Scale.sumOn_spike z.primes hp (z.G.res (z.fare p e * s.nu)),← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_congr (G := z.G) z.primes (by legal) (by legal) fun q _ => ?_
    split
    · subst q
      rw [Swatch.twist_at_self,z.cost_twist hs hp (hm p hp) he]
    · rw [Swatch.twist_at_ne _ (Ne.symm ‹_›),sub_zero]
  all_goals legal

theorem index_change (hs : z.Live s) (hm : z.Worn M) (hn : z.Worn N)
    (h : z.Under s M N) :
    z.index s N - z.index s M =
      Scale.sumOn z.primes (fun p => (⊤ : (z.Y s p (N p)).Sub).leak
        (z.changeY s p (M p) (N p)).range) := by
  unfold index
  rw [← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_congr (G := z.G) z.primes (by legal) (by legal) fun p hp => ?_
    rw [Sub.leak,top_inf_eq,Sub.dim_top,(z.free_Y hs hp (hn p hp)).dim,
      z.dim_changeY hs hp (hm p hp) (hn p hp) (h p hp),sub_sub_cancel]
  all_goals legal

theorem mod_index (hs : z.Live s) (hm : z.Worn M) :
    z.d.Mod (z.index s M) := by
  have : z.d.Light z.primes := ⟨by trop [z.u.light_mod z.primes]⟩
  exact budget_sumOn z.primes (f := fun p => z.cost s p (M p)) (G := z.G)
    (fun p hp => z.mod_cost hs hp (hm p hp))

lemma coal_lt (p : HPrime) : z.u.Mod (z.coal p) := by
  by_cases h : z.Has p
  · trop
  · have a : z.k.diff p = 0 := z.k.diff_zero (mt (z.fits.ram p) h)
    have b : z.coal p = 0 := by standardize with a; rw [ite_eq_left a]
    trop

def ash := 2 * hsumOn z.primes z.coal

@[trop_trigger ash] theorem ash_bounds : 0 ≤ z.ash ∧ z.u.Mod z.ash := by
  have a : z.u.Mod (hsumOn z.primes z.coal) := by
    apply heval_mod
    · legal
    · exact fun p _ => z.coal_lt p
  have b : 0 ≤ hsumOn z.primes z.coal := by
    unfold hsumOn
    rw [← heval_zero (μ := HMeasure.count z.primes)]
    exact heval_mono _ (by legal) (by legal) (fun p => (z.coal_bounds p).1)
  unfold ash; trop

theorem index_sep (hs : z.Live s) :
    z.index s .sep ≤ z.G.res (s.t * s.nu * z.ash / 2) := by
  have : Legal (fun p => z.G.res (z.coal p)) :=
    Scale.legal_res_of_mod (by legal) (fun p => by trop [z.coal_lt p])
  have m := z.ash_bounds
  unfold ash at m ⊢
  rw [show s.t*s.nu*(2*hsumOn z.primes z.coal)/2=s.t*s.nu*hsumOn z.primes z.coal from by ring]
  rw [Scale.res_mul, ← Scale.sumOn_res, ← Scale.sumOn_mul (G := z.G) z.primes]
  · refine Scale.sumOn_mono (G := z.G) z.primes (by legal) (by legal) fun p hp => ?_
    rw [Swatch.sep_at, ← Scale.res_mul (by trop) (by trop [z.coal_lt p])]
    exact z.cost_sep_le hs hp
  all_goals first | legal | trop | intro p _; trop [z.coal_lt p]

end Station
end OAI.NumberTheory.RankCircuits.Square
