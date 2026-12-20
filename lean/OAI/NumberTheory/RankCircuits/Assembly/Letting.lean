/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dock
public import OAI.NumberTheory.RankCircuits.Assembly.Coupon

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


/-- General division rule to move from a fine error bound on values
to a standard bound in normal coordinates. -/
structure Denom (g : Scale) {G : Scale} (n : G.R) : Prop where
  pos : 0 < n
  regular : g.Mod (n:ℝˢ)⁻¹

namespace Denom
omit [PlaceAPI]
variable {G g : Scale} {n x y : G.R} {u : ℝˢ}

lemma down (d : Denom g n) (e : x ≤ₐ[g.v] u) (v : u ≺ n.val) :
    0 ≤ₐ[2] -x/n := by
  have i := e.mul_right_nonneg (inv_pos.mpr (show 0 < n.val from d.pos)).le d.regular
  rtrop

lemma bridge (d : Denom g n) (e : y.val - x.val ≤ₐ[g.v] u) (v : u ≺ n.val) :
    -x/n ≤ₐ[2] -y/n := by
  have i := d.down (x:=y-x) (by simpa using e) v
  rw [neg_sub,sub_div] at i
  rw [neg_div,neg_div]
  trop only [i]

lemma res {x : ℝˢ} (hg : g ≤ G)
    (p : 0 < x) (m : g.Mod x) (i : g.Mod x⁻¹) :
    Denom g (G.res x) ∧ x ≼ (G.res x).val :=
  ⟨⟨by rtrop,by rtrop⟩,by rtrop⟩

lemma ratio_res {x y : ℝˢ} {a : ℝ} (hg : g ≤ G)
    (p : 0 < x) (m : g.Mod x) (i : g.Mod x⁻¹)
    (k : g.Mod y) (r : HasSt (y/x) a) :
    HasSt (G.res y/G.res x) a := by
  rw [← Scale.res_div (by trop) (by trop) (by trop)]
  rtrop

end Denom

/-- Calibration slot rates. -/
structure CalSlot (z : Archive) (s : Slot) (N : Camp.main.G.R) (a : ℝ) : Prop where
  good : s.Good z.torque.f
  denom : Denom z.torque.f N
  ratio : HasSt (Camp.main.G.res s.mu / N) a
  tiny : s.self ≺ₐ[deskScale.v] N.val


namespace CalSlot
variable {s : Slot} {N : Camp.main.G.R} {a : ℝ}

private lemma mk' (h : s.Good z.torque.f)
    {n : ℝˢ} (p : 0 < n) (m : z.torque.f.Mod n) (i : z.torque.f.Mod n⁻¹)
    (t : s.self ≺ₐ[deskScale.v] n) (r : HasSt (s.mu/n) a) :
    CalSlot z s (Camp.main.G.res n) a := by
  have g : z.torque.f ≤ Camp.main.G := by trop only
  obtain ⟨d,e⟩ := Denom.res g p m i
  exact ⟨h,d,Denom.ratio_res g p m i (by trop only [h]) r,
    by trop -triggers only [t,e,show 2 ≤ deskScale.v by trop only]⟩


lemma needle (h : Needle s) : CalSlot z s (z.main.X s).volumeUnit 1 := by
  have i := h.good
  rw [z.main.volumeUnit_X (by trop only [i])]
  apply mk' (by trop only [i]) s.mu_pos (by trop only [i]) (by trop only [i]) h.tiny
  rw [div_self s.mu_pos.ne']
  exact .one

lemma boot' : CalSlot z boot (Camp.main.G.res boot.nu) 0 :=
  mk' (by trop only [boot_good]) boot.nu_pos
    (by trop only [boot_good]) (by trop only [boot_small])
    (by trop only [boot_small]) (by unfold HasSt; rw [EmbedStd.zero]; trop only [boot_small])


variable (h : CalSlot z s N a)
include h

private lemma err {b} (m : deskScale.Mod b) :
    b * (4*z.torque.tax s) ≺ N.val := by
  rw [SQ.Fixture.tax]
  trop -triggers only [m,h.tiny,z.torque.K_bounds,show 2 ≤ deskScale.v by trop only]

lemma massPos : 0 < Camp.main.G.res s.mu :=
  (Denom.res (g:=z.torque.f) (by trop only) s.mu_pos
    (by trop only [h.good]) (by trop only [h.good])).1.pos

variable [SQ.Passage] [SQ.PassagePlus]

lemma floor {b} (p : 0 < b) (m : deskScale.Mod b) : (voucher z s N b).Floor :=
  fun _ hx => h.denom.down (z.torque.body_floor h.good p (by trop only [m]) hx)
    (h.err m)

lemma capped {o q} (d : Ticketed (z:=z) o q) :
    Capped (-(z.torque.body s 0).dg (o.K s.mu) / N) (a*q) := by
  have m : deskScale.Mod amplitude := by trop only
  have e := (d.receipt h.good).bound (by trop only) (by trop only) (d.boxK _)
  apply Capped.down (x:= - (z.main.sec s.mu).dg (o.K s.mu) / N)
  · let x := (z.main.sec s.mu).dg (o.K s.mu)
    have p : 0 < z.main.G.res s.mu := h.massPos
    have c : Capped (-x/(z.main.G.res s.mu)) q := d.label (by trop only [h.good])

    have j := c.mul h.ratio (div_nonneg p.le h.denom.pos.le)
    rw [mul_comm,div_mul_div_cancel₀ p.ne'] at j
    exact j
  · exact h.denom.bridge (AlmostLE.trans (.of_le (le_abs_self _)) e) (h.err m)

lemma recover {o q} (d : Ticketed (z:=z) o q) :
    (voucher z s N couponCap).Recovery (display s o) (a*q) := by
  refine Bench.Reach.of_test (f:=o.K s.mu) ?_ ?_ (h.capped d)
  · exact (d.boxK _).mono (by trop only)
  · change Capped ((o.K s.mu).nd (o.Y s)) 0
    rw [Capped,EmbedStd.zero]
    trop -triggers only [d.lengthened h.good,show 2 ≤ z.main.G.res gS.v by rtrop only]

theorem rent (F : Cab z) (L : F.Lease) : F.Rent s N a where
  sharp p d := h.recover (F.diag p d)
  loose := ⟨_,L.choose_spec.1,fun p => h.recover (L.choose_spec.2 p)⟩
