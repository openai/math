/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Ascend

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station.Ticket

variable {z : Station} {s t : Slot} {x y : ℝˢ} {i j : ℕˢ}
  (a : z.Ticket s x i) {p : HPrime} {M N : Swatch}

include a

/-- Volume at straight lattice. -/
def base := (a.deck (z.untwist i .canon)).vol

theorem pull_bot :
    (a.root.cold.pull ⊥ : z.C.Zone z.w) = (z.ev s x).ker.zone := by
  change (z.perron s x i).ker.zone = _
  rw [a.perron_ker]

theorem pull_top :
    (a.root.cold.pull ⊤ : z.C.Zone z.w) = z.v x := by rw [Stage.pull_top]; rfl

theorem base_le (U : (z.X s).Sub) :
    a.base ≤ z.height (a.root.cold.pull U) + z.roof.fast.rate * U.dim := by
  have h := a.straight.loss U z.roof.fast
  have d := le_trans (le_abs_self _) ((a.cover (z.untwist i .canon)).label.abs_d_le U)
  exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl d)

theorem base_eq : ∃ U,
    a.base = z.height (a.root.cold.pull U) + z.roof.fast.rate * U.dim := by
  obtain ⟨U,h⟩ := (a.cover (z.untwist i .canon)).label.best ⊥ z.roof.fast
  refine ⟨U,?_⟩
  rw [base, deck, vol,Bundle.d, a.straight.clip_top,h.clip,a.straight.mark]
  rw [HX.Obj.Sub.bot_delta,← sub_add,sub_sub_cancel]
  rfl

theorem base_le_base_code {t} (b : z.Ticket t x j)
    (ec : (z.ev s x).ker = (z.ev t x).ker) : a.base ≤ b.base := by
  obtain ⟨U,h⟩ := b.base_eq
  let R : z.C.Zone z.w := b.root.cold.pull U
  let V := a.root.cold.send R
  have bot : a.root.cold.pull ⊥ = b.root.cold.pull ⊥ :=
    by rw [a.pull_bot,b.pull_bot,ec]
  have top : a.root.cold.pull ⊤ = b.root.cold.pull ⊤ :=
    a.pull_top.trans b.pull_top.symm
  have e : a.root.cold.pull V = R := by
    apply Stage.pull_send
    · rw [bot]; exact b.root.cold.pull_mono bot_le
    · rw [top]; exact b.root.cold.pull_mono le_top
  have d : V.dim = U.dim := by
    rw [← a.root.good.dim,e,bot,← b.root.good.dim]
  have l := a.base_le V
  rw [e,d] at l
  exact l.trans_eq h.symm

theorem base_le_base (b : z.Ticket s x j) : a.base ≤ b.base :=
  a.base_le_base_code b rfl

theorem shift_under (hm : z.Worn M) (hn : z.Worn N) (h : z.Under s M N) :
    (a.deck M).vol - z.index s M =ₐ[z.r.v] (a.deck N).vol - z.index s N := by
  have shr := a.shrink hm hn h
  have eq : (a.deck N).fee (fun p => z.changeY s p (M p) (N p)) ⊤ =
      z.index s N - z.index s M := by
    rw [z.index_change a.live hm hn h]
    refine Scale.sumOn_congr z.primes (shr.legal_wear_p ⊤) (by legal) (fun p hp => ?_)
    rw [wear,(a.deck N).red_top hp]
  have e := shr.volume
  rw [eq] at e
  rtrop -triggers only [e,z.gaps]

theorem shift (hm : z.Worn M) (hn : z.Worn N) :
    (a.deck M).vol - z.index s M =ₐ[z.r.v] (a.deck N).vol - z.index s N := by
  obtain ⟨O,ho,h,k⟩ := common_upper s hm hn
  rtrop -triggers only [a.shift_under hm ho h,a.shift_under hn ho k]

def rent : z.G.R :=
  a.base - z.G.res' (x * s.nu) (by trop)

omit a in
@[legal] theorem legal_rent : Legal (@rent z) := by unfold rent base; legal

theorem rent_eq (b : z.Ticket s x j) : a.rent = b.rent := by
  unfold rent
  rw [le_antisymm (a.base_le_base b) (b.base_le_base a)]

theorem rent_add : a.rent + z.G.res (x*s.nu) = a.base := sub_add_cancel ..

theorem rent_upper : a.rent ≤ z.G.res (z.K0 * s.self) := by
  have h : a.base ≤ z.G.res (x*s.nu + z.K0 * s.self) :=
    (a.straight.vol_le z.roof.fast).trans a.height_bound
  rw [Scale.res_add (by trop) (by trop), add_comm,← a.rent_add] at h
  exact le_of_add_le_add_right h

theorem vol_canon :
    (a.deck .canon).vol =ₐ[z.r.v] a.rent + x*s.nu - z.fare z.q i * s.nu := by
  have e := a.shift z.worn_canon (z.worn_canon.untwist a.seat)
  rw [index_untwist a.live a.seat z.worn_canon,z.index_canon a.live,
    zero_add,← base,← a.rent_add] at e
  rtrop [z.gaps]

theorem vol (hm : z.Worn M) :
    (a.deck M).vol =ₐ[z.r.v] a.rent + (x - z.fare z.q i) * s.nu + z.index s M := by
  have e := a.shift hm z.worn_canon
  rw [z.index_canon a.live] at e
  rw [sub_mul]
  rtrop -triggers only [a.vol_canon,e,z.gaps]

omit a in
private theorem byCosts {a b c d v w : ℝˢ}
    (ec : a =ₐ[z.r.v] c + v) (ed : b =ₐ[z.r.v] d + w)
    (h : v =ₐ[z.G.v] w) (le : a ≤ₐ[z.h.v] b) :
    c ≤ₐ[z.r.v] d := by trop

omit a in
private theorem spread {x y n k : ℝˢ} {G : Scale} (h : k =ₐ[G.v] y - x) (hn : G.Mod n) :
    x*n =ₐ[G.v] y*n - k*n := by
  trop +ring [(k - (y - x))*n]

theorem rent_mono (b : z.Ticket s y j) (h : x ≤ y) :
    a.rent ≤ₐ[z.r.v] b.rent := by
  let k := z.step z.q (y-x)
  have hk := z.step_approx z.q_mem (sub_nonneg.mpr h)
  have c : z.Ticket s x 0 := ⟨a.live,a.wide,z.seat_zero⟩
  have d : z.Ticket s y k := ⟨b.live,b.wide,by unfold k; trop⟩
  have zero : z.fare z.q (0:ℕˢ) = 0 := by rw [hnatCast_zero, z.fare_zero_exp]
  have ar := c.ascend d (by standardize; simp) (by rw [zero]; unfold k; trop) z.worn_canon
  have le := ar.grade ⊤ ⊥
  rw [Hom.id_stop,Hom.id_pass] at le
  simp at le
  rw [a.rent_eq c,b.rent_eq d]
  have he : x*s.nu =ₐ[z.G.v] y*s.nu - z.fare z.q k * s.nu := spread hk (by trop)
  have ec := c.vol_canon
  rw [zero, zero_mul, sub_zero] at ec
  have ed := d.vol_canon
  rw [add_sub_assoc] at ed
  exact byCosts (z := z) ec ed he le

theorem rent_lower : -(s.mu * s.nu) ≤ₐ[z.r.v] a.rent := by
  let k := z.step z.q (x-s.mu)
  have hk := z.step_approx z.q_mem (show 0 ≤ x-s.mu by trop)
  have c : z.Ticket s x k := ⟨a.live,a.wide,by unfold k; trop⟩
  have ar := c.arrow_ev a.live.mu (by unfold k; trop)
  rw [z.ev_self a.live] at ar
  have le := ar.grade ⊤ ⊥
  rw [Hom.id_stop,Hom.id_pass] at le
  simp [sec_vol] at le
  rw [a.rent_eq c]
  have ed := c.vol_canon
  rw [add_sub_assoc] at ed
  exact byCosts (z := z) (a := 0) (v := s.mu * s.nu) (by trop) ed
    (spread hk (by trop)) le

end Station.Ticket
end OAI.NumberTheory.RankCircuits.Square
