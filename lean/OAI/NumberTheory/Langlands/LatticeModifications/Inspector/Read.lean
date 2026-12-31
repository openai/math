module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Assay
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel

/-!
# From physical assay to slit claim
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

open scoped WindowOp
open Low

omit [GenericKit] [VelocityKit] in
private lemma widen_rdist (d : Podium B) (v : Size) {X : d.armor.B.N}
    (a b : Sb ((d.armor.eye v).eval X)) :
    rdist (d.widen v a) (d.widen v b) / v = rdist a b := by
  have g (a b : Sb ((d.armor.eye v).eval X)) :
      gap (d.widen v a) (d.widen v b) / v = gap a b := by
    have rk' (a : Sb ((d.armor.eye v).eval X)) : rk (d.widen v a) / v = rk a := by
      have e := (d.A.op.widen v).rk_app a
      change rk (d.widen v a) / v = rk a / (d.armor.port v).W at e
      rw [show (d.armor.port v).W = 1 from d.armor.w v, div_one] at e
      exact e
    have i : d.widen v (a ⊓ b) = d.widen v a ⊓ d.widen v b := (d.A.op.widen v).app_inf a b
    rw [gap, gap, ← i, sub_div, rk', rk']
  rw [rdist, rdist, add_div, g, g]

theorem Deciphers.certify (h : m.Warranty s l H) {d : ℝ} {w : Sigils}
    (x : m.outpost.Cuts S w) {M a u ε}
    (hx : rdist a (m.ticket h.polished b (Cloud.normalize d) w x) / u ≤ ε)
    (hv : rdist M (genRed (Cloud.normalize d) x) *
      (B.fuel S).ribbon w / Cloud.normalize d / u ≤ ε) :
    Deciphers h d w M a u ε := by
  let t := Cloud.normalize d
  let σ := m.stamp h.polished.back h.tuned t.property w
  refine ⟨σ.red x, m.widen t (m.ticket h.polished b t w x), ?_, ?_, ?_⟩
  · rw [m.widen_ticket]
    exact m.pair_coin _ _ _ _ _ ((m.issuer h.polished).pair t.property x).on
  · change rdist (σ.sp (genRed t x)) (σ.sp M) / t / u ≤ ε
    rw [rdist, σ.gap_sp, σ.gap_sp, ← mul_add,
      show σ.factor = (B.fuel S).ribbon w from m.stamp_factor .., mul_comm]
    exact hv
  · erw [rdist_comm, widen_rdist m.toPodium t a]
    exact hx

variable {r : ((m.script S).theme I).Records} {g : Face} {x : Qty}
  {o : I → Ribbon m.outpost S} {z : ℚ}

theorem Approaches.attests (c : Cuff h U g r)
    (hs : Shown h U g r x o z)
    {d : ℝ} {v : ℕ+ → Matter r d}
    (ap : Approaches r U g x v (window r o z)) :
    Attests h r U g x v (plateAt h r d o z) := by
  intro A n hm ε ep
  filter_upwards [ap _ _ hm ε ep] with j hv
  filter_upwards [hv, (c.pre hs hm d).eventually (ge_mem_nhds ep)] with i hv hx
  exact Deciphers.certify h (o i z _) hx hv

/-- Gate test pins the preimage. -/
theorem Deciphers.pin {d w M a b u ε}
    (P : Deciphers h d w M a u (ε/4))
    (Q : Deciphers h d w M b u (ε/4)) (hu : 0 < u) :
    rdist a b / u ≤ ε := by
  obtain ⟨x,p,cp,xl,pl⟩ := P
  obtain ⟨y,q,cq,yl,ql⟩ := Q
  let v := Cloud.normalize d
  have tri {α : Type} [Lattice α] [Ranked α] (x y z : α) :
      rdist x z / v / u ≤ rdist x y / v / u + rdist y z / v / u := by
    rw [← add_div, ← add_div]
    gcongr
    · exact v.property.le
    · exact rdist_triangle x y z
  have g : rdist p q = rdist x y := by
    rw [rdist,rdist,cp.gap cq,cq.gap cp]
  erw [rdist_comm] at pl yl
  have k : rdist p q / v / u ≤ ε/4 + ε/4 :=
    g ▸ ((tri _ _ _).trans (add_le_add xl yl))
  erw [← widen_rdist m.toPodium v a b]
  exact (tri _ _ _).trans <|
    (add_le_add pl ((tri ..).trans (add_le_add k ql))).trans (by linarith)


omit [GenericKit] [VelocityKit] in
lemma deciphers_wind_gap (A : Cloud) [QLinear A.C] [A.Central]
    {d e : {x : ℝ // 0 < x}} (le : d ≤ e) {X : A.armor.B.N}
    (x y : Sb ((A.armor.eye d).eval X)) :
    gap (A.wind le x) (A.wind le y) ≤ gap x y := by
  have l : Monotone (A.wind le (X := X)) :=
    fun _ _ l => (A.thread le X).push_mono ((A.broaden le).sub_mono l)
  rw [gap]
  calc
    _ ≤ rk (A.wind le x) - rk (A.wind le (x ⊓ y)) :=
      sub_le_sub_left (rk_mono (le_inf (l inf_le_left) (l inf_le_right))) _
    _ = (d : ℝ) / e * gap x y := by
      change (len _).sb _ - (len _).sb _ = _
      rw [A.wind_rk,A.wind_rk,← mul_sub]
      rfl
    _ ≤ _ := mul_le_of_le_one_left (gap_nonneg ..)
      ((div_le_one e.property).mpr le)


omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private theorem pit_gap {B : Bench} (p : Lamp B) (f : p.factor = 1)
    {X : p.C} (x y : Sb X) :
    0 ≤ p.ν (x.defect y) ∧ p.ν (x.defect y) ≤ gap x y := by
  rw [Lamp.ν, f, one_mul, Sb.gap_eq_rk,Length.rk_incl_seq]
  exact ⟨(len _).nonneg _, (len _).epic_le (Sb.proj_epic (p.deep (x.defect y)))⟩

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private lemma epi_gap {C : Ac.{0}} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (hf : f.Epic) (a b : Sb Y) : gap a b ≤ rdist (f.pull a) (f.pull b) := by
  refine le_trans ?_ (gap_le_rdist ..)
  rw [← f.gap_gc, hf.push_pull]

theorem Attests.pin {W d : ℝ} (pos : 0 < d) (le : d ≤ W)
    {v : ℕ+ → Matter r d} {k k' : Claim h r d}
    (a : Attests h r U g x v k) (a' : Attests h r U g x v k')
    (epi : ∀ A n, OrdMark (r.station U g) x A n →
      ∀ᶠ i in U.f,
        ((m.armor.eye (Cloud.normalize d)).eval.map
          (h.plate.actor.bill (r i) (A i))).Epic) :
    OrdLE (r.station U g) x (expand h r pos le k) (expand h r pos le k') := by
  intro A n hm
  have money (i) : 0 < (r.station U g).unit n i := Scale.unit_pos ..
  let P i := (h.plate.film.years (fun _ => W)).lamp r i
  let w i := expand h r pos le k i (A i)
  let z i := expand h r pos le k' i (A i)
  have g₀ i := pit_gap (P i) rfl (w i) (z i)
  change Tendsto (fun i =>
    (P i).ν ((w i).defect (z i)) / (r.station U g).unit n i) U.f (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun e he => .of_forall fun i =>
    he.trans_le (div_nonneg (g₀ i).1 (money i).le), fun e he => ?_⟩
  obtain ⟨ε, ep, lt⟩ := exists_between he
  have ep' : 0 < ε / 4 := by positivity
  obtain ⟨j,u,u'⟩ := ((a A n hm _ ep').and (a' A n hm _ ep')).exists
  filter_upwards [u,u',epi A n hm] with i l l' G
  apply lt_of_le_of_lt _ lt
  apply le_trans _ (l.pin l' (money _))
  refine div_le_div_of_nonneg_right ((g₀ i).2.trans ?_) (money i).le
  refine (deciphers_wind_gap m.A.op (wn_le pos le) (X := yearWire h r i (A i)) _ _).trans ?_
  exact epi_gap G _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
