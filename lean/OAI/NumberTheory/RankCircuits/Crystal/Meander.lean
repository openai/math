module
public import OAI.NumberTheory.RankCircuits.Crystal.Spray
public import OAI.NumberTheory.RankCircuits.Crystal.Log
public import OAI.NumberTheory.RankCircuits.Crystal.Merge
public import OAI.NumberTheory.RankCircuits.Crystal.SumMist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Multiset
local notation "G" => Grid J.d

open scoped SumMist

def Span (U : ℕ) :=
  100 ≤ U ∧ r.q.val ≤ U ∧ U^10000 < J.d^2

scoped macro &"spade" "[" xs:term,* "]" : tactic =>
  `(tactic| mist only [$xs,*] unfold [Span])

/-- Input depth-16 sparse trajectory whose points differ by grid translations
(and hence in the same off-grid pole coset). -/
structure Path (U : ℕ) where
  a : r.page.Pole
  A : G → Pt
  full : ∀ t, A t ∈ grid J.fullN
  outer : ∀ t, A t ∉ grid J.d
  orbit : ∀ g : G, g ≠ 0 → ∃ C, r.Star C ∧ ∀ t, A t - A (t+g) = C
  seen : r.Seen (r.sparse a 16) (U^3) A
  slope : ∀ g : G, g ≠ 0 → (r.spray a g 1).At (U^3)
    (fun t => E.T.slope (A t) (-A (t+g)))

structure River (U : ℕ) extends Path r U where
  span : Span r U
  P : G → Pt
  near : ∀ t, r.Deep (A t - P t)
  lift : r.Seen (r.sparse a (U^4)) (U^16) P

variable {r} {U : ℕ}

lemma Path.dry (R : Path r U) (t) : ρ (R.A t) = 1 :=
  r.dry (R.full t) (fun e => R.outer t (by rw [e]; exact (grid _).zero_mem))

lemma Path.dry_shift (R : Path r U) (t) {Q} (hq : Q ∈ grid J.d) :
    ρ (R.A t + Q) = 1 :=
  r.dry ((grid _).add_mem (R.full t) (gridL ⟨_,hq⟩))
    (fun e => R.outer t (by rw [eq_neg_of_add_eq_zero_left e]; exact (grid _).neg_mem hq))

theorem spring (p : Path r U) (h : Span r U) :
    ∃ R : River r U, R.toPath = p := by
  obtain ⟨P,n,x,y⟩ := r.basin (n:=U^4) (by spade [h]) p.dry p.seen.x p.seen.y
  have l : (U^4)^3*U^3 ≤ U^16 := by spade [h]
  exact ⟨⟨p,h,P,n,x.inflate l,y.inflate l⟩,rfl⟩

namespace River
variable (R : River r U)

def e (t) := R.A t - R.P t
def D (g t) := R.e (t+g) - R.e t
def m (g t) := E.T.slope (R.P t) (-R.P (t+g))

lemma deep (t) : r.Deep (R.e t) := R.near t
lemma deep_D (g t) : r.Deep (R.D g t) := (R.deep _).sub (R.deep _)
lemma dryP (t) : ρ (R.P t) = 1 := (R.near t).transfer (R.dry t)

variable {g : Grid J.d}

lemma m_spray (hg : g ≠ 0) : (r.spray R.a g (U^4)).At (U^22) (R.m g) := by
  obtain ⟨C,hc,k⟩ := R.orbit g hg
  have l : U^16 < J.d^2 := by spade [R.span]
  refine (merge (S:=linear {R.a,R.a.shift g}) (n:=U^4) (d:=U^16) R.dry
    (b:=fun t => -R.A (t+g)) (q:=fun t => -R.P (t+g))
    (fun t => by rw [E.rho_neg]; exact R.dry _)
    (fun t => by rw [←sub_eq_add_neg,k]; exact hc.dry)
    R.near
    (fun t => by rw [neg_sub_neg,← neg_sub]; exact (R.near _).neg)
    ?_ ?_ ?_ ?_).inflate ?_
  · exact ⟨spray_left R.lift.x,spray_left R.lift.y⟩
  · have x := spray_right (g:=g) R.lift.x l
    have y := spray_right (g:=g) R.lift.y l
    exact Seen.neg ⟨x,y⟩
  · spade [R.span]
  · exact (R.slope g hg).inflate (by spade [R.span])
  · spade [R.span]

lemma D_add (g t) : R.D g t + (R.A t - R.A (t+g)) = R.P t + -R.P (t+g) := by
  unfold D e
  abel

lemma spray_D (hg : g ≠ 0) {f} (hf : r.Drop f) :
    (r.spray R.a g (U^3)).At (U^30) (fun t => f (R.D g t)) := by
  obtain ⟨C,hc,k⟩ := R.orbit g hg
  have eq t : R.D g t + C = R.P t + -R.P (t+g) := by
    rw [← k t, D_add]
  have m := R.m_spray hg
  have x := spray_left (g:=g) R.lift.x
  have y := spray_right (g:=g) R.lift.x (by spade [R.span])
  have l : (r.spray R.a g (U^4)).At (U^24) (fun t => r.l C (R.D g t)) := by
    refine At.sub ?_ (at_c (r.p.ble.mpr (E.xy_int _ hc.dry).1))
    refine ((((m.pow 2).minus x).minus y).inflate
      (by simp only [smul_eq_mul]; spade [R.span])).congr fun t => ?_
    rw [eq,(chord' (R.dryP t) (Q:= -R.P (t+g)) (by simp [R.dryP])
      (by rw [← eq]; exact r.dry_plus (R.deep_D _ _).small hc.dry)).sum,
      E.T.x_neg]
    rfl
  have bd t : r.p.B 8 (r.l C (R.D g t)) := by
    have h := R.deep_D g t
    have v' := hc.l_eq h.small
    unfold Deep at h
    misty [v',h,r.small]
  have key := spray_div (n:=U^3) (i:=8) (l.haze (by spade [R.span])) bd
  exact (hc.key.at_drop hf (R.deep_D g) key).inflate (by spade [R.span])

local notation "Rim" => r.beacon

lemma e_fr {f} (hf : r.Drop f) :
    (r.soft (U^2)).Fr (U^36) (fun t => f (R.e t)) := by
  have tap := r.ice_tap (U^3)
  refine (tap.fr hf R.deep
    (collect_small R.a (d:=U^30) (by spade [R.span])
      (by spade [R.span]) (fun t => ?_) (fun g hg => ?_))).inflate
      (by spade [R.span])
  · misty [tap.small (R.deep t),r.small]
  · refine At.haze ((R.spray_D hg tap.drop).near (fun t => ?_))
      (by spade [R.span])
    have e := r.ice_add (R.deep_D g t).wet (R.deep t).wet (U^3)
    rw [show R.D g t + R.e t = R.e (t+g) from sub_add_cancel ..] at e
    rw [Fog.Same,sub_right_comm,←sub_add_eq_sub_sub]
    exact Fog.B.mono e (by omega)

def char (t) := E.T.zeta (R.P t) + r.fire (U^3) (R.e t)
def tailP (t) := R.e t + Rim
def tail (t) := E.T.slope (R.P t) (R.tailP t)

lemma add_tail (t) : R.P t + R.tailP t = R.A t + Rim := by
  unfold tailP e; abel

lemma recover (t) :
    E.T.zeta (R.A t + Rim) =
    R.char t + E.T.zeta Rim - r.smoke (U^3) Rim (R.e t) + R.tail t := by
  unfold char smoke heat tail Theta.slope
  rw [add_tail]; unfold tailP; ring

lemma dry_tailP (t) : ρ (R.tailP t) = 1 :=
  r.dry_plus (R.deep t).small r.beacon_star.dry

lemma dry_out (t) : ρ (R.P t + R.tailP t) = 1 := by
  rw [add_tail]
  exact R.dry_shift t r.beacon_star.1

lemma char_bd (t) : r.p.B 0 (R.char t) := by
  have tail' : v (R.tail t) ≤ 1 :=
    r.slope (R.dryP t) (R.dry_tailP t) (R.dry_out t)
  have mem := gridL ⟨_,r.beacon_star.1⟩
  change Rim ∈ grid J.fullN at mem
  have fin := r.zeta ((grid _).add_mem (R.full t) mem)
  rw [R.recover] at fin
  misty [fin,tail',r.zeta mem,(r.beacon_star.smoke (U^3)).bd _ (R.deep t).wet]

lemma char_fr : (r.soft (U^2)).Fr (U^36) (fun t => r.s * R.char t) := by
  refine (collect R.a (d:=U^32) (by spade [R.span])
    (by spade [R.span]) R.char_bd (fun g hg => ?_)).inflate (by spade [R.span])
  obtain ⟨C,hc,k⟩ := R.orbit g hg
  have zc := r.zeta (show C ∈ grid J.fullN from gridL ⟨_,hc.1⟩)
  have m := (R.m_spray hg).haze (m:=U^3) (by spade [R.span])
  have D := R.spray_D hg (hc.smoke (U^3))
  refine (At.haze ((m.sub (at_c (r.p.ble.mpr zc))).plus D)
    (by spade [R.span])).inflate (by spade [R.span]) |>.near fun t => ?_
  have eq := fire_add (R.deep_D g t).wet (R.deep t).wet (U^3)
  rw [show R.D g t + R.e t = R.e (t+g) from sub_add_cancel .., Fog.Same] at eq
  rw [Fog.Same, Pi.sub_apply]
  refine Fog.B.mono ?_ (show _ ≤ (16:ℤ)*↑(U^3) by spade [R.span])
  convert eq using 1
  unfold char smoke heat River.m Theta.slope
  rw [← k t,D_add,E.T.zeta_neg]
  ring

lemma x_gap (t) : r.p.Tight 0 (E.T.x (R.P t) - E.T.x (R.tailP t)) := by
  rw [Fog.teq]
  change v _ = 1
  rw [r.chord (R.dryP t) (R.dry_tailP t),R.dry_out,one_mul]
  refine Deep.transfer ?_ (R.dry_shift t ((grid _).neg_mem r.beacon_star.1))
  rw [show R.A t + -Rim - (R.P t - R.tailP t) = R.e t + R.e t by
    unfold tailP e; abel]
  exact (R.deep t).add (R.deep t)

lemma reduced :
    (r.soft (U^2)).Fr (U^50) (fun t => E.T.x (R.A t + Rim)) ∧
    (r.soft (U^2)).Fr (U^50) (fun t => E.T.y (R.A t + Rim)) ∧
    (r.soft (U^2)).Fr (U^50) (fun t => r.s * E.T.zeta (R.A t + Rim)) := by
  have haz : U^2 ≤ U^4 := by spade [R.span]
  have x := (sparse_fr R.lift.x).haze haz
  have y := (sparse_fr R.lift.y).haze haz
  have dx := R.e_fr (dry_xy r.beacon_star.dry).1
  have dy := R.e_fr (dry_xy r.beacon_star.dry).2
  have c (t) := chord' (R.dryP t) (R.dry_tailP t) (R.dry_out t)
  have tail' : (r.soft (U^2)).Fr (U^40) R.tail :=
    (((y.sub dy).div (x.sub dx) R.x_gap).inflate (by spade [R.span])).congr
      fun t => (eq_div_iff (R.x_gap t).ne).mpr (c t).slope
  have xx : (r.soft (U^2)).Fr (U^45) (fun t => E.T.x (R.A t + Rim)) :=
    ((((tail'.pow 2).sub x).sub dx).inflate
      (by simp only [smul_eq_mul]; spade [R.span])).congr fun t =>
        by rw [← R.add_tail]; exact (c t).sum
  refine ⟨xx.inflate (by spade [R.span]),
    (((tail'.mul (x.sub xx)).sub y).inflate (by spade [R.span])).congr ?_, ?_⟩
  · intro t
    simp only [Pi.mul_apply,Pi.sub_apply]
    rw [← R.add_tail]
    exact (c t).last
  · have z : r.p.B 0 (E.T.zeta Rim) :=
      r.p.ble.mpr (r.zeta (gridL ⟨_,r.beacon_star.1⟩))
    have f := R.e_fr (r.beacon_star.smoke (U^3))
    refine ((R.char_fr.add ((((fr_c z).sub f).add tail').smul
      (r.p.ts.down.mono (by decide)))).inflate (by spade [R.span])).congr fun t => ?_
    change _ = r.s * R.char t + r.s * (_ - _ + R.tail t)
    rw [R.recover]
    ring

end River
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
