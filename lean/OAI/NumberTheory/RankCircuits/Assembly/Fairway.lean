/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Stock
public import OAI.NumberTheory.RankCircuits.VF.Match

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq Param SQ Eng Filter St

variable {s : Slot}

section
omit [PlaceAPI]

lemma fair_site {I} {Q : Board z.main I} {ε} (p : Pace ε) (f : Q.Fair ε)
    (i : I) : (Q.s i).Good deskScale := by
  trop only [p,f.freq i,f.thickness i,f.broad i]

lemma clear_site (h : s.Good deskScale) : deskScale.Tiny (HitSide.lo.error boot s) := by
  unfold HitSide.error
  change deskScale.Tiny (boot.ell / s.ell + _ + _ + _ / boot.ell)
  trop only [boot_spec,h]

lemma cross_site (h : s.Good deskScale) : z.main.PoolCross boot s :=
  z.main.poolCross_of z.effective (by trop only [boot_good]) (by trop only [h])
    (by trop only [clear_site h])
    (fun p e => (z.main_primes p).mpr (by trop only [boot_spec,h,e.num]))

end


lemma y_energy [Passage] {o : Output z} (d : Dawn o) (h : s.Good deskScale) :
    deskScale.Mod (z.torque.energy s (o.Y s)).val := by
  have cut (t) : deskScale.Mod ((z.torque.body s 0).d ((o.Y s).cut t)).val := by
    have i := d.base_mod (by trop only) (by trop only) h t
    have e := d.post_budget_eq (torquePost z) (s:=s) (by trop only [h]) t
    rw [(torquePost z).base] at e
    trop only [i,e]
  have hot := (z.torque.body s 0).legal_hot
  have c : deskScale.Mod ((z.torque.body s 0).dg (o.Y s)).val :=
    ((d.boxY _).fits (by trop only)).mod_lift _ cut
  unfold Setup.energy
  rtrop only [c,h]

lemma global_cost {o : Output z} (d : Dawn o) :
    deskScale.Mod (z.torque.height (o.K z.torque.len)).val := by
  have l := z.torque.height_nonneg (o.K z.torque.len)
  rtrop only [l,d.post_height (torquePost z)]

namespace Cab
variable [Soundness] {I : Type}

/-- Lamp packet. -/
abbrev lamps (F : Cab z) (q : Param) (Q : Board z.main I) : Q.Flags :=
  fun i => F.lamp (Q.s i) (std q)

lemma alignment (F : Cab z) (q) {Q : Board z.main I} (h : ∀ i, (Q.s i).Good deskScale) :
    Q.Alignment z.torque deskScale boot (F.head q) (F.lamp boot (std q)) (F.lamps q Q) := by
  have b : amplitude ≤ deskScale.v := by trop only
  have d := F.dawn_ret (ns_std q)
  unfold head land lamps lamp
  refine ⟨(d.boxK _).mono b,(d.boxY _).mono b,fun _ => (d.boxY _).mono b,
    d.portrait (by trop only [boot_good]), fun i => d.portrait (by trop only [h i]),
    global_cost d, fun i => y_energy d (h i), ?_⟩
  intro i
  have e := d.joint_nd₁ (by trop only [boot_good]) (by trop only [h i]) (cross_site (h i))
  rtrop only [e]

theorem Hoard.valid {F : Cab z} {G : Gear z.rankR} {v : ℝ} {ε b}
    (h : F.Hoard G v ε)
    {Q : Board z.main I} (fair : Q.Fair ε)
    (slow : 0 < b ∧ 1 ≺ b ∧ b * ε ≺ 1) :
    Q.Valid z.torque deskScale ε (std G.m) b boot
      (F.head (G.east v)) (F.head (y v))
      (F.lamp boot (std (G.east v))) (F.lamp boot (std (y v)))
      (F.lamps (G.east v) Q) (F.lamps (y v) Q) where
  weather := ⟨by trop only,h.pace,by
    have t := G.hm
    shadow_part ℝˢ at t
    trop only [t], slow⟩
  anchor := boot_anchor
  fair := fair
  clear i := clear_site (fair_site h.pace fair i)
  cross i := cross_site (fair_site h.pace fair i)
  first := F.alignment _ (fair_site h.pace fair)
  second := F.alignment _ (fair_site h.pace fair)
  prox := h.sectionFloor.prox
