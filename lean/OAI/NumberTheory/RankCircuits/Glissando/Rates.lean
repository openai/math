/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.RebateSeam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Glissando


open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF Pas Tally
set_option synthInstance.maxSize 4096
attribute [local trop_trigger hintCast] hintCast_hnatCast

variable {z : Archive} {s : Slot} {p : HPrime} {r : ℝˢ} {S : HFinset hPrimes}
local notation "Z" => z.main
local notation "rr" => z.main.G.res
local notation "γ" => rr pin.v
local notation "D" => Q 10000000

section
variable (z r)

/-- Linear lower approximation to a fee — legal on all primes. -/
def weight (p : HPrime) := rr (r/8) * rr (p.log/p.num)

@[legal] theorem legal_weight : Legal (weight z r) := by
  change Legal (fun p : HPrime => rr (r/8) * (Z).G.res' (p.log/p.num) (by trop))
  legal

private lemma transfer_near {g G : Scale} {x y d : ℝˢ} (gg : g ≤ G)
    (hx : g.Mod x ∧ 1 ≼ₐ[g.v] x) (hd : g.Tiny d)
    (hy : x ≤ y ∧ y ≤ x + d) :
    G.res x ≤ G.res y ∧ G.res y =ₐ[G.res g.v] G.res x ∧ g.Mod y ∧ 1 ≼ₐ[g.v] y := by
  rtrop

theorem fee_weight (hr : PriceRate r) (hp : InPacket p) :
    let fee := (Z).fare p (shallow r p)
    weight z r p ≤ rr fee ∧ rr fee =ₐ[γ] weight z r p ∧
    pin.Mod fee ∧ 1 ≼ₐ[pin.v] fee := by
  dsimp only [weight]
  have est :
      let fee := (Z).fare p (shallow r p)
      let v := (r/8)*(p.log/p.num)
      v ≤ fee ∧ fee ≤ v + p.log / pencilWidth := by
    let x := r*pencilWidth / (8*p.num)
    have h : x ≤ shallow r p ∧ (shallow r p : ℝˢ) ≤ x + 1 := by dsimp [x]; trop only [hr]
    have k : 0 ≤ p.log / pencilWidth := by trop only
    have pn : pencilWidth ≠ 0 := by trop only
    have eq : r/8*(p.log/p.num) = x*(p.log/pencilWidth) := by
      dsimp [x]
      field_simp
    dsimp only
    rw [Params.fare, z.main_n, pencilWidthN_cast, hintCast_hnatCast, eq, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_right h.1 k, (mul_le_mul_of_nonneg_right h.2 k).trans
      (by rw [add_mul,one_mul])⟩
  rw [← Scale.res_mul (by trop only [hr]) (by trop only)]
  exact transfer_near (by trop only) (by trop only [hp,hr]) (by trop only [hp]) est

theorem vault (hr : PriceRate r) (hs : s.Good gS) (hp : InPacket p) :
    (Z).Vaulted pin s p (shallow r p) := by
  have h := fee_weight z r hr hp
  have gs : s.Good pin := by trop only [hs]
  exact ⟨⟨by trop only,by trop only [gs],hp.has z,by trop only [hp],h.2.2.1,by trop⟩,gs,h.2.2.2⟩

def pot (S) [(Z).G.Light S] := Scale.sumOn S (weight z r)

theorem pot_lower (hr : PriceRate r) (pool : Pool S) [(Z).G.Light S] :
    rr (r/8) * (rr packetLog / 8) ≤ pot z r S := by
  refine (mul_le_mul_of_nonneg_left (pool.sum_weight z) (by rtrop only [hr])).trans ?_
  unfold pot
  refine le_of_eq ?_
  rw [← Scale.sumOn_mul S]
  · rfl
  · change Legal (fun p : HPrime => (Z).G.res' (p.log/p.num) (by trop only))
    legal

theorem card_mod (pool : Pool S) :
    rr (HFinset.card S) ≼ₐ[γ] 1 := by
  have b : (HFinset.card S : ℝˢ) ≤ packetMax+1 :=
    SQ.Setup.prime_count_bound _ (by trop) fun _ hp => (pool.inPacket hp).1.2
  rtrop

theorem canon_on [PlaceAPI] (hp : InPacket p) : z.fixture.base p = .canon := by
  apply z.fixture.off_pool (hp.has z)
  intro bad
  trop only [hp,z.fixture.cap_at bad]

theorem backup (hr : PriceRate r) (hs : s.Good gS) :
    ∃ e : ℕˢ, (Z).Room pin s (Z).q e ∧
      0 + (Z).fare (Z).q e =ₐ[z.main.u.v] widthBill r := by
  let w := widthBill r
  let a := (Z).q.log / (Z).n
  have wp : 0 ≤ w := by unfold w; trop only [hr]
  have ap : 0 < a := by dsimp [a]; trop only
  let e := hnceil (w/a)
  -- following MW/Stage/Belt
  have ce : w ≤ (e : ℝˢ)*a ∧ (e : ℝˢ)*a < w + a := by
    dsimp [e]
    standardize with wp ap
    exact ⟨(div_le_iff₀ ap).mp (Nat.le_ceil _),
      (lt_div_iff₀ ap).mp (by
        rw [add_div,div_self ap.ne']
        exact Nat.ceil_lt_add_one (by positivity))⟩
  have eq : (Z).fare (Z).q e = (e : ℝˢ) * a := by
    rw [Params.fare,hintCast_hnatCast,mul_div_assoc]
  have wm : pin.Mod w := by unfold w; trop only [hr]
  have small : (Z).q.log = std (Real.log z.E.ell.val) := by
    change HPrime.log (std _) = _
    standardize; rfl
  have tiny : (Z).u.Tiny a := by dsimp [a]; trop only [small]
  have pe : pin ≤ (Z).u := by trop only
  refine ⟨e,⟨pe,by trop only [hs],(Z).q_mem,by trop only [small],?_,by trop⟩,?_⟩
  · rw [eq]
    trop -triggers only [ce,wm,tiny,pe]
  rw [eq,zero_add]
  change _ =ₐ[_] w
  trop -triggers only [ce,tiny]

end

variable (z) in
def err := 2 * (5 * rr D) * (4 * |rr amplitude|)^2

/-- The twist's fee is negligible next to the pool bankruptcy scale.
Slot errors (including the dial amplitude) are far smaller still. -/
theorem negligible (hs : s.Good gS) (hr : PriceRate r) (pool : Pool S)
    [(Z).G.Light S] {qfee}
    (hf : 0 + qfee =ₐ[z.main.u.v] widthBill r) :
    let P := pot z r S
    0 < rr s.nu ∧ 1 < P * rr s.nu ∧
    err z ≺ P * rr s.nu ∧ rr qfee ≺ P := by
  have vp : 0 < rr s.nu ∧ 1 ≺ rr D * rr s.nu := by rtrop only [hs]
  have cost : err z ≺ rr D ^ 2 := by unfold err; rtrop only
  have q : rr qfee ≺ rr (r/8) * rr packetLog := by rtrop only [hf,hr]
  have g : (1 < rr D) ∧ rr D ^ 4 < rr (r/8) := by rtrop only [hr]
  have l : (1 : z.main.G.R) ≺ rr packetLog ∧ 0 < rr packetLog := by rtrop only
  dsimp only
  trop -triggers only [vp,cost,q,g,l,pot_lower z r hr pool]

private theorem via {G : Scale} {x : ℝˢ} (hx : x =ₐ[2] 1) : G.res x =ₐ[2] 1 := by rtrop

variable (z) in
theorem squeeze (hs : s.Good gS) (thin : s.ell ≺ 1) {v}
    (va : s.a ≤ v) (vb : v ≤ s.b) :
    rr v⁻¹ * rr s.mu / rr s.nu =ₐ[2] 1 := by
  -- squeeze as in MW/Stage/Belt
  obtain ⟨vm,mm,nm,pos⟩ :
      (Z).G.Mod v⁻¹ ∧ (Z).G.Mod s.mu ∧ (Z).G.Mod s.nu ∧ ¬(Z).G.Tiny s.nu := by trop
  rw [← Scale.res_mul vm mm, ← Scale.res_div (vm.mul mm) nm pos, ← div_eq_inv_mul]
  apply via
  have a := s.a_pos
  have l := s.nu_bounds
  have n := s.nu_pos
  have m := s.mu_pos
  have eq : (s.mu / s.a - s.mu / s.b) / s.nu = s.ell := by
    apply (div_eq_iff n.ne').mpr
    rw [Slot.mu,Slot.nu]
    ring
  have bd : |s.mu / v / s.nu - 1| ≤ s.ell := by
    have av : s.mu / v ≤ s.mu / s.a := div_le_div_of_nonneg_left m.le a va
    have bv : s.mu / s.b ≤ s.mu / v := div_le_div_of_nonneg_left m.le (a.trans_le va) vb
    rw [←eq,← div_self n.ne', ←sub_div, abs_div, abs_of_pos n]
    refine div_le_div_of_nonneg_right ?_ n.le
    cash only [av,bv,l]
  trop -triggers only [bd,thin]


end OAI.NumberTheory.RankCircuits.Glissando
