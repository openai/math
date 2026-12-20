/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Basis
public import OAI.NumberTheory.RankCircuits.SQ.API
public import OAI.NumberTheory.RankCircuits.WFlags.Wear
public import OAI.NumberTheory.RankCircuits.WFlags.Home

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

namespace SQ.Fixture

open scoped Classical
variable {z : Station} (k : Fixture z)

def portico : Swatch := { atP := fun p => if p = z.q then .sep else k.base p }

lemma portico_q : k.portico z.q = .sep := ite_eq_left rfl

lemma portico_else {p} (e : p ≠ z.q) : k.portico p = k.base p := ite_eq_right e

lemma worn_portico : z.Worn k.portico := by
  intro p hp
  by_cases e : p = z.q
  · rw [e,k.portico_q]
    exact z.valid_sep
  rw [k.portico_else e]
  exact k.worn_base p hp

variable {s : Slot}

lemma under_portico (s : Slot) : z.Under s k.base k.portico := by
  intro p hp
  by_cases e : p = z.q
  · subst p
    rw [k.portico_q, k.base_q]
    exact z.under_sep s _ hp
  rw [k.portico_else e]
  exact z.sub_refl ..

lemma route_portico [PlaceAPI] {A} (h : z.OkB A) :
    z.Route s k.portico k.portico A := by
  intro p _
  by_cases e : p = z.q
  · rw [e,k.portico_q]
    exact z.flies_sep (h.okLocal _) le_rfl le_rfl le_rfl s
  rw [k.portico_else e]
  exact k.flies_base e (h.okLocal _) s

lemma index_portico (hs : z.Live s) :
    z.index s k.portico - z.index s k.base ≤ z.G.res (s.t * s.nu * z.ash / 2) := by
  apply le_trans _ (z.index_sep hs)
  unfold Station.index
  rw [← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_mono (G := z.G) z.primes (by legal) (by legal) fun p hp => ?_
    rw [Swatch.sep_at]
    by_cases e : p = z.q
    · subst p
      rw [k.portico_q,k.base_q,z.cost_canon hs hp,sub_zero]
    rw [k.portico_else e, sub_self, ← z.cost_canon hs hp]
    exact z.cost_mono hs hp z.valid_canon z.valid_sep (z.under_sep s p hp)
  all_goals legal

lemma fee_portico (hs : z.Live s) :
    (z.slot s 0 k.portico).fee (z.change s k.base k.portico) ⊤ ≤ₐ[z.u.v]
      s.t * s.nu * z.ash / 2 := by
  have b := z.slot_shrink hs 0 k.worn_base k.worn_portico (k.under_portico s)
  have h0 : z.u.Mod 0 := by trop
  xrtrop only [hs, b.volume, z.slot_vol hs h0 k.worn_base, z.slot_vol hs h0 k.worn_portico,
    k.index_portico hs] unfold [Station.change]

def gateWall (z : Station) (s : Slot) := (z.changeY s z.q .canon .sep).range

def Shows (F B : (z.X s).Flag) (δ : ℝˢ) :=
  ∀ x, ((z.dyHome s z.q .sep B).cut x).leak (gateWall z s) ≤
    ((z.dyHome s z.q .sep F).cut (x-δ)).leak (gateWall z s)

lemma wear_portico (hs : z.Live s)
    {F B : (z.X s).Flag} {δ} (showing : Shows F B δ)
    (p : HPrime) (hp : z.Has p) (x) :
    (z.slot s 0 k.portico).wear (z.change s k.base k.portico) (B.cut x) p ≤
      (z.slot s 0 k.portico).wear (z.change s k.base k.portico) (F.cut (x-δ)) p := by
  unfold wear Station.change
  rw [← cut_dy _ hp, ← cut_dy _ hp,
    z.slot_dy hs hp (k.worn_portico p hp), z.slot_dy hs hp (k.worn_portico p hp)]
  beta_reduce
  by_cases e : p = z.q
  · subst p
    rw [k.portico_q,k.base_q]
    exact showing x
  · rw [k.portico_else e, z.changeY_self hs hp (k.worn_base p hp)]
    rw [show (Hom.id _).range = ⊤ from Iso.image_refl _]
    simp

lemma dg_portico [PlaceAPI] (hs : s.Mod z.u)
    {F : (z.X s).Flag} (hf : F.box 2) (cost : z.u.Mod ((k.bank s).dg F))
    {A} (h : z.OkB A) (t : z.htB A = 0)
    (u : (z.X s).Aut) (eu : u.hom = z.br s A)
    {δ : ℝˢ} (showing : Shows F (u.move F) δ)
    (d : 0 ≤ δ) (m : z.u.Mod δ) (w : δ*z.ash ≤ 1) :
    (k.bank s).dg F ≤ₐ[z.u.v] (k.bank s).dg (u.move F) + 25*k.tax s := by
  have live : z.Live s := by trop
  have b := z.slot_shrink live 0 k.worn_base k.worn_portico (k.under_portico s)
  have bud := z.slot_br hs (x := 0) (y := 0) (by trop) (by trop)
    k.worn_portico k.worn_portico h (by trop) (k.route_portico h)
  rw [← eu] at bud
  have dg := b.dg_transport u hf (by norm_num) (by trop) (by trop) (by unfold bank at cost; trop only [cost])
    (bud.afford (by trop)) δ (k.wear_portico live showing) (by trop)
  xrtrop only [hs, dg, bud.pole, k.fee_portico live, k.bank_covers s, w, d, m]
    unfold [bank,Station.change]

end SQ.Fixture
end OAI.NumberTheory.RankCircuits
