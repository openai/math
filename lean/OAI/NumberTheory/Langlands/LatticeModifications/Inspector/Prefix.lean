module

import OAI.CategoryTheory.Langlands.GenRedGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vacancy
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Limit

/-!
# Prefix price bound and exhaustion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open CategoryTheory.Langlands


open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {I : Type} {U : UFrame I}

open Emolument
variable {y : ℕ → S.QuakeShape} (v : Vigil h.tape U y)

/-- Synthetic page from horizontal order. -/
abbrev foil (o : I → Ribbon m.outpost S) (z : ℚ) : v.Copy :=
  fun _ _ i => genRed _ (o i z _)

abbrev frame (i : I) (A : Tokens) := shade (v.a.back i) A.pay

/-- Wageable domain at a year. -/
structure Rolled (i : I) (A : Tokens) (n : Marker) : Prop where
  seen : v.Seen i A
  number : v.Numbered i A.pay n
  wide : v.W ≤ (v.gear i).c.W
  support : ∃ j q, v.Backed j i q
  plain : A.Plain
  sub : A ⊆ (v.a.m i).tray.kit.tokens
  present : (wordAt (v.a.m i) A).Nonempty
  sound : (v.a.m i).Sound
  tray : (v.a.m i).tray = (v.a.back i).tray

variable {v}

theorem Rolled.frame {i A n} (r : Rolled v i A n) :
    frame v i A = wordAt (v.a.m i) A := by
  rw [wordAt,r.plain.base,r.tray]

theorem Rolled.align {i A n} (r : Rolled v i A n) {d}
    (wd : (Cloud.normalize d : ℝ) ≤ v.W) :
    Aligns v d i A :=
  ⟨r.frame, wd.trans r.wide⟩


variable (v)

abbrev Hues := Shades v.a.lamps ((h.plate.film.years (fun _ => v.W)).lamp v.a.m)
abbrev inked (u : Hues v) (c : v.Copy) (i : I) (A : Tokens) :=
  ((u i).reduce _).push ((v.raw c).cut i A)

/-- Synthetic foil matches year-wide earned high coupon at full slit. -/
def Issuer (u : Hues v) (o : I → Ribbon m.outpost S) (z : ℚ) :=
  ∀ ⦃i A n⦄, Rolled v i A n → (u i).Sound →
    inked v u (foil v o z) i A = (u i).incl.sub ((plateAt h v.a.m v.W o z).cut i A)

/-- Physical prefix clipped. -/
abbrev strip (c : v.Copy) (i : I) (A : Tokens) (w : v.W ≤ (v.gear i).c.W) :=
  (up _ w).pull (c (v.year i) A.pay i ⊓ native v.k A.pay i)

/-- Price letter. -/
def CutPrice (u : Hues v) :=
  ∀ ⦃i A n⦄ (r : Rolled v i A n), (u i).Sound → ∀ c d,
    (v.a.lamps i).gap (inked v u c i A) (inked v u d i A) /
        (v.s₀.s i).unit n =
      gap (strip v d i A r.wide) (strip v c i A r.wide) / (v.W * v.dA A.pay i)



omit [VelocityKit] [Wires.ExtensionKit] in
private lemma slit_contract {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] {X : FB C}
    {d w D : ℝ} (dp : 0 < d) (p : d ≤ w) (q : w ≤ D)
    (s t : Sb (gen C X)) (x : Sb (win D X)) (inside : x ≤ genRed D t) :
    rdist ((up _ (p.trans q)).pull x) (genRed d s) ≤
      rdist ((up _ q).pull (x ⊓ genRed D t))
        ((up _ q).pull (genRed D s ⊓ genRed D t)) + d * gap s t := by
  rw [inf_of_le_left inside]
  apply (rdist_triangle _ (genRed d s ⊓ genRed d t) _).trans
  apply add_le_add
  · rw [← genRed_up s (p.trans q), ← genRed_up t (p.trans q),
        ← Mor.pull_inf, ← up_trans _ p q, Mor.seq_pull, Mor.seq_pull]
    exact add_le_add (Mor.gap_pull ..) (Mor.gap_pull ..)
  · rw [rdist_of_le inf_le_left]
    have : gap (genRed d s) (genRed d t) ≤ max d 0 * gap s t :=
      (genRedMono d X).gap_le s t
    rwa [max_eq_left dp.le] at this


variable {v} {u : Hues v} {o : I → Ribbon m.outpost S} {z : ℚ} {i : I} {A : Tokens} {n : Marker}

private lemma Rolled.unit (r : Rolled v i A n) :
    (v.s₀.s i).unit n = (B.fuel S).ribbon (wordAt (v.a.m i) A) * v.dA A.pay i := by
  rw [← r.frame]
  refine r.number.trans (congrArg (· * v.dA A.pay i) ?_)
  exact m.stamp_factor ..

private lemma Rolled.contract (r : Rolled v i A n) {d : ℝ}
    (wd : (Cloud.normalize d : ℝ) ≤ v.W)
    (c : v.Copy) (inside : c (v.year i) A.pay i ≤ native v.k A.pay i) :
    rdist (vacancy v d c i A) (window v.a.m o z i A) ≤
      rdist (strip v c i A r.wide) (strip v (foil v o z) i A r.wide) +
      (Cloud.normalize d) * gap (o i z (wordAt (v.a.m i) A)) ((v.a.m i).plan _) := by
  have key (w : Sigils) (e : shade (v.a.back i) A.pay = w) :
      rdist (e ▸ pane v _ c i A.pay (wd.trans r.wide)) (genRed (Cloud.normalize d) (o i z w)) ≤
      rdist (strip v c i A r.wide) (strip v (foil v o z) i A r.wide) +
      (Cloud.normalize d) * gap (o i z w) ((v.a.m i).plan _) := by
    subst w
    exact slit_contract (Cloud.normalize d).property wd r.wide _ _ _ inside
  rw [vacancy,dite_eq_left (r.align wd)]
  exact key _ r.frame


omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma estimates {got stamp plan unit d w rib money ε : ℝ}
    (dp : 0 < d) (le : d ≤ w) (up : 0 < unit) (rp : 0 < rib)
    (eq : unit = rib * money)
    (step : got ≤ stamp + d * plan)
    (small : plan * rib / unit ≤ ε/2)
    (cheap : stamp / (w * money) ≤ ε * d / w / 4 + ε * d / w / 4) :
    got * rib / d / unit ≤ ε := by
  have wp := dp.trans_le le
  have mp : 0 < money := pos_of_mul_pos_right (eq ▸ up) rp.le
  calc
    _ ≤ (stamp + d * plan) * rib / d / unit := by gcongr
    _ = stamp / (w * money) * w / d + plan * rib / unit := by
      rw [eq]
      field_simp
    _ ≤ (ε*d/w/4 + ε*d/w/4)*w/d + ε/2 := by gcongr
    _ = _ := by field_simp; ring


theorem prefix_limit (cost : CutPrice v u) (iss : Issuer v u o z)
    (su : ∀ᶠ i in U.f, (u i).Sound)
    {x : Qty} (hs : Shown h U v.g v.a.m x o z)
    {c : ℕ+ → v.Copy}
    (bona : ∀ A n, OrdMark v.s₀ x A n → ∀ j, ∀ᶠ i in U.f,
      Rolled v i (A i) (n i) ∧
      c j (v.year i) (A i).pay i ≤ native v.k (A i).pay i)
    (lim : Limit v.s₀ u (fun _ => AT.id _) (fun j => v.raw (c j)) x
      (plateAt h v.a.m v.W o z))
    {d} (wd : (Cloud.normalize d : ℝ) ≤ v.W) :
    Approaches v.a.m U v.g x (fun j => vacancy v d (c j)) (window v.a.m o z) := by
  have dp := (Cloud.normalize d).property
  have wp := dp.trans_le wd
  intro A n hm ε ep
  filter_upwards [lim A n hm (ε * (Cloud.normalize d) / v.W / 4)
    (div_pos (div_pos (mul_pos ep dp) wp) (by norm_num))] with j hj
  filter_upwards [hj,(hs.2 hm).eventually (ge_mem_nhds (half_pos ep)),su,bona A n hm j]
    with i cl small sound year
  obtain ⟨r, inside⟩ := year
  have eq (X) :
      slitMap u (fun _ => AT.id _) i X = (u i).reduce X := by
    change (u i).reduce X ≫ₐ (u i).incl.map (aid _) = _
    rw [AF.map_aid,Mor.seq_aid]
  rw [eq, ← iss r sound] at cl
  refine estimates dp wd (Scale.unit_pos ..) ((B.fuel S).ribbon_pos _) r.unit
    (r.contract wd _ inside) small ?_
  rw [rdist,add_div,← cost r sound,← cost r sound]
  exact add_le_add cl.2 cl.1

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
