module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Pass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gear
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bath
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Console
import OAI.NumberTheory.Langlands.EN.CapBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of the passage step

Take a finite voucher from the pulse. At each target adjoining
the voucher seed to the tile candidate supplies ramp readings of
both voucher output z and tile x. Buy a scalar tap of z−x at the
full width; the cost is discounted by the *already available*
ramp reading, by a fresh-register argument.

Send to zoom and redeem the voucher. This ensures the ramp on z
in zoom; and thus on x, since the tap also transferred. In this
geometry this implies reading the prefix at the ramp.

Grade to the requested prefix; this pays for a candidate reading
the prefix and preserving outgoing displacements. In the kernel,
the scalar tap offsets its full width of cost again, by splitting:

* The part on the voucher tape reads z at voucher precision, so
  realizes that width of cost per the polarization estimate.
* The remaining part on tail digits (between tested prefix and
  tile precision) also yields that many digits of cost.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab NumberField ArithmeticIntersections Real
open scoped Network

variable {K : GField} {H w : ℝ} {J : Band K.G}
  {n k r a b e : ℕ}

section Target

variable {W : Web}

private lemma resolve {u v : 𝓞 K}
    (hu : SmallAt u (exp w + (exp w + exp w)))
    (hv : SmallAt v (exp w + (exp w + exp w))) (hw : w + 2 ≤ b * W.L)
    (h : red K W.p b u = red K W.p b v) : u = v := by
  refine hu.red_sep hv ?_ h
  have e2 : 6 < exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  have hpos : 0 < ((W.p:ℕ):ℝ) := by exact_mod_cast W.p.property.pos
  have g := exp_le_exp.mpr hw
  rw [exp_add,Web.L,exp_nat_mul,exp_log hpos] at g
  change _ < (((W.p:ℕ)^b : ℕ) : ℝ)
  rw [Nat.cast_pow]
  linarith only [g,mul_lt_mul_of_pos_left e2 (exp_pos w)]

/-- The bath is discounted because the value is already read at ramp.
Although the ramp needn't fit the bath in this geometry, we have a
small literal and can use a fresh small literal to measure the discount. -/
private lemma discount [Gear] [FineWeb W] {S : Desk W K}
    (rdy : S.Ready) (hH : 0 < H) (short : J.span ≤ 1/2)
    {i} {X : L} {x : State (W.B i).geo X} {u : X → 𝓞 K} (lo : LowAll x 0)
    (rd : (S.ramp J k H i).Reads x u)
    (sz : ∀ a, SmallAt (u a) (exp w + exp w)) (hw : w+2 ≤ b*W.L)
    (fresh : Fits (OKMod.rep : Word K (S.p i) k → 𝓞 K) w) :
    ∃ y, Maintains y x ∧ Bath W.p b H y u ∧
      cost W.δ y ≤ cost W.δ x + bill W K H b - J.mass * k * H / 2 := by
  let L := (word K (S.p i) k).lab
  let sum := fun a : L.prod X => OKMod.rep a.1 + u a.2
  have link := Flow.right x id (low_origin (X := L))
  obtain ⟨z,m,t,p⟩ := pay_bath hH.le b (link.low lo) sum
  have path := link.post m
  have low := path.low lo
  refine ⟨_,(path.trans (Flow.snd z id)).maint,t.extract low,?_⟩
  -- The sum bath gives a reading of the sum; recover the fresh ramp.
  have read : (S.ramp J k H i).Reads z sum := by
    have bound (a : L.prod X) : SmallAt (sum a) (exp w + (exp w + exp w)) :=
      (fresh a.1).add (sz _)
    exact post_echo t (rdy.ramp_bound _ _ hH.le _) fun a b =>
      resolve (bound a) (bound b) hw
  have letter : (S.ramp J k H i).Reads z (fun a => OKMod.rep a.1) := by
    have old : (S.ramp J k H i).Reads z (fun a => u a.2) := (path.map u).reads lo rd
    simpa only [sum,add_sub_cancel_right] using read.sub old
  have fst := Flow.fst z OKMod.rep
  have gain := cash_ramp (rdy.active i).toGeometry short hH W.nonneg (fst.low low)
    (fst.reads low letter)
  rw [cost_prod,cost_origin,zero_add] at p
  exact le_sub_iff_add_le'.mpr
    ((add_le_add gain le_rfl).trans ((Gear.grade_cost W.nonneg z).trans p))

end Target

section Split

variable {W : Web} {T : L} {p : Nat.Primes}

private def Mode (n r a b : ℕ) : Prop :=
  (a = r ∧ b = n) ∨ (a = b ∧ r = n ∧ r ≤ a)

private abbrev rest (a : ℕ) (y : Word K p n) :=
  (p : 𝓞 K)^a * y.rep

private lemma concat_rep (h : Mode n r a b) (x : Word K p r) (y : Word K p (b-a)) :
    red K p b (concatWord n x y).rep = red K p b x.rep + red K p b (rest a y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩
  · rw [red_rep]; rfl
  · have zero (i) : red K p i (rest i y) = 0 :=
      red_eq_zero.mpr (dvd_mul_right _ _)
    have e : concatWord r x y = x := by rw [concatWord,red_rep,insertWord,zero,add_zero]
    rw [e,zero,add_zero]

private abbrev stage (K : GField) (p : Nat.Primes) (n : ℕ) (T : L) :=
  (word K p n).lab.prod T

/-- Gate for changing the tile to prefix × (voucher × tail). -/
private lemma leaf_gate (K : GField) (p : Nat.Primes) (T : L) {l : ℕ} (h : r+l=n) :
    ∃ g : Gate (stage K p r (T.prod (word K p l).lab)) (stage K p n T),
      ∀ x, g x = (concatWord n x.1 x.2.2,x.2.1) := by
  let swap := Equiv.prodComm T (Word K p l)
  let cat := Equiv.ofBijective _ (concatWord_bij (K := K) (p := p) h)

  let e := ((Equiv.refl (Word K p r)).prodCongr swap).trans
    ((Equiv.prodAssoc ..).symm.trans (cat.prodCongr (Equiv.refl T)))
  exact ⟨⟨e,trivial⟩,fun _ => rfl⟩

private lemma change_flow {G : Geo finiteKit} {X Y : L} (x : State G X)
    (g : Gate Y X) {R : Type} (u : X → R) :
    Flow x u (push g.symm x) (u ∘ g) := by
  have e : (u ∘ g) ∘ g.symm = u :=
    funext fun a => congrArg u (g.toEquiv.apply_symm_apply a)
  simpa only [e] using Flow.gate x g.symm (u ∘ g)

private lemma split_tile [Gear] [FineWeb W] {i} (hH : 0 ≤ H)
    (mode : Mode n r a b) (hr : r ≤ n)
    {x : State (W.B i).geo (stage K W.p n T)}
    {z : T → 𝓞 K} (lo : LowAll x 0)
    (bath : Bath W.p b H x (fun u => z u.2 - OKMod.rep u.1)) :
    ∃ (q : State (W.B i).geo (word K W.p r).lab) (t : State (W.B i).geo T),
      Flow x (fun u => shorten hr u.1) q id ∧ Flow x Prod.snd t id ∧
      Bath W.p a H t z ∧
      cost W.δ q + cost W.δ t + bill W K H (b-a) ≤ cost W.δ x := by
  have ab : a ≤ b := by unfold Mode at mode; omega
  let tail := (word K W.p (b-a)).lab
  obtain ⟨g,eq⟩ := leaf_gate K W.p T (show r+(b-a)=n by unfold Mode at mode; omega)
  let y := push g.symm x
  let k := (grade y).2
  -- Flows in both registers.
  have fp : Flow x (fun u => shorten hr u.1) y Prod.fst := by
    simpa only [Function.comp_def,eq,shorten_concatWord] using
      change_flow x g (fun u => shorten hr u.1)
  have ft : Flow x Prod.snd y (fun u => u.2.1) := by
    simpa only [Function.comp_def,eq] using change_flow x g Prod.snd
  have ly := fp.low lo
  -- Bath through kernel k.
  let v := fun t : tail => -rest a t
  have whole : Bath W.p b H y (fun u => -OKMod.rep u.1 + (z u.2.1 + v u.2.2)) := by
    let test := red K W.p b ∘ (fun u : stage K W.p n T => z u.2 - OKMod.rep u.1)
    rw [Bath, show red K W.p b ∘ _ = test ∘ g from ?_]
    · exact (change_flow x g test).sees bath
    · funext u
      simp only [test,Function.comp_apply,eq,map_add,v,map_neg,map_sub,concat_rep mode]; abel
  have ker : Bath W.p b H k (fun u => z u.1 + v u.2) :=
    whole.extract (X := (word K W.p r).lab) (Y := T.prod tail)
      (u := fun i => -OKMod.rep i) (v := fun u => z u.1 + v u.2) ly
  refine ⟨_,_,fp.trans (Flow.fst y id),
    (ft.trans (Flow.snd y Prod.fst)).trans (Flow.fst k id),?_,?_⟩
  · have zero (i) : red K W.p a (v i) = 0 :=
      red_eq_zero.mpr (dvd_neg.mpr (dvd_mul_right _ _))
    refine (Flow.fst k (red K W.p a ∘ z)).sees (r := Em.c _ (word ..) H) ?_
    simpa only [Bath,Function.comp_def,map_add,zero,add_zero] using ker.shorten ab
  · have e := ker.extract (u := z) (v := v) ((Flow.snd y id).low ly)
    have inj : Function.Injective (red K W.p b ∘ v) := by
      intro u t h
      simp only [Function.comp_apply,v,map_neg,neg_inj] at h
      exact insertWord_inj (K := K) (p := W.p) (Nat.add_sub_of_le ab) h
    have earn := cash_word (W := W) (n := b-a) hH e inj
    rw [add_assoc]
    exact (add_le_add le_rfl ((add_le_add le_rfl earn).trans
      (Gear.grade_cost W.nonneg k))).trans
        ((Gear.grade_cost W.nonneg y).trans_eq (cost_gate g.symm x))

end Split

variable {ι : Type} {N : Network ι} [Gear] [FineWeb N.web] {S : Desk N.web K}
  {loss : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
private lemma at_target
    (V : Voucher N (S.ramp J k H) H a w loss)
    (rdy : S.Ready) (hH : 0 < H) (short : J.span ≤ 1/2)
    (hw : w+2 ≤ (b+e:ℝ)*N.web.L) (fit : Fits (OKMod.rep : Word K N.p n → 𝓞 K) w)
    {i : ι} (fresh : Fits (OKMod.rep : Word K (S.p (some i)) k → 𝓞 K) w)
    (y : State (N.src i).geo (word K N.p n).lab)
    (lo : LowAll y 0) (read : (S.ramp J k H (some i)).Reads y OKMod.rep) :
    ∃ x : State (N.src i).geo (stage K N.p n V.T.lab),
      Flow y id x Prod.fst ∧ Flow (V.seed i) id x Prod.snd ∧
      Bath N.p b H x (fun u => V.z u.2 - OKMod.rep u.1) ∧
      cost N.δ x ≤ cost N.δ y + V.allowance + bill N.web K H (b+e) - J.mass*k*H/2 := by
  have f := Flow.left y id (V.low i)
  have g := Flow.right (V.seed i) id lo
  let R := S.ramp J k H (some i)
  have read' : R.Reads (y ⊗ₑ V.seed i) (fun u => V.z u.2 - OKMod.rep u.1) :=
    ((g.map _).reads (V.low i) (V.read i)).sub ((f.map OKMod.rep).reads lo read)

  obtain ⟨x,m,t,p⟩ := discount rdy hH short (i := some i) (b := b+e) (w := w)
    (f.low lo) read' (fun u => (V.fits _).sub (fit _)) (by simpa using hw) fresh
  refine ⟨x,f.post m,g.post m,t.shorten (Nat.le_add_right ..),p.trans ?_⟩
  change cost N.δ (y ⊗ₑ V.seed i) + bill N.web K H (b+e) - _ ≤ _
  rw [cost_prod]
  exact sub_le_sub_right (add_le_add (add_le_add le_rfl (V.price i)) le_rfl) _

set_option backward.isDefEq.respectTransparency.types false in
omit [Gear] in
private lemma prefix_read {T : L} {x : State N.dst.geo (stage K N.p n T)}
    {z : T → 𝓞 K} (rdy : S.Ready) (short : J.span ≤ 1/2) (hH : 0 < H)
    (kr : k ≤ r) (hr : r ≤ n)
    (tap : Bath N.p r H x (fun u => z u.2 - OKMod.rep u.1))
    (read : (S.ramp J k H none).Reads x (z ∘ Prod.snd)) :
    (S.ramp J k H none).Reads x (fun u => OKMod.rep (shorten hr u.1)) := by
  have bath : Bath N.p r H x (fun u => z u.2 - OKMod.rep (shorten hr u.1)) := by
    have eq (u : Word K N.p n) : red K N.p r u.rep = shorten hr u := by
      rw [← shorten_red hr,red_rep]
    simpa only [Bath, Function.comp_def, map_sub, red_rep, eq] using tap
  have le : S.ramp J k H none ≤ depth N.dst K N.p r H :=
    le_trans (rdy.ramp_depth (short.trans (log_half _)) _ hH.le)
      (depth_mono kr hH.le le_rfl)
  simpa only [Function.comp_apply,sub_sub_cancel] using
    read.sub ((bath.depth (B := N.dst)).mono le)

omit [Gear] in
private lemma ledger {send allow rate cap ea eb gap extra loss priceZ P err pq pt : ℝ}
    (bd : loss + extra ≤ cap + err) (hi : send ≤ P + allow + (eb+extra) - cap)
    (spent : priceZ ≤ send + rate)
    (low : allow + rate + ea - loss ≤ pt)
    (eq : eb = ea + gap) (sum : pq + pt + gap ≤ priceZ) :
    pq ≤ P + err := by linarith

private lemma estimate (l : N.Law)
    (V : Voucher N (S.ramp J k H) H a w loss)
    (mode : Mode n r a b) (hr : r ≤ n) (kr : k ≤ r)
    (rdy : S.Ready) (short : J.span ≤ 1/2) (hH : 0 < H)
    (fit : Fits (OKMod.rep : Word K N.p n → 𝓞 K) w)
    (fresh : ∀ i, Fits (OKMod.rep : Word K (S.p i) k → 𝓞 K) w)
    (hw : w+2 ≤ (b+e:ℝ)*N.web.L)
    {E : ℝ} (bd : loss + bill N.web K H e ≤ J.mass*k*H/2 + k^2*E/N.c) :
    Estimate (L := N.relay) S.s N.p J H N.δ k n r hr E := by
  have ab : a ≤ b := by unfold Mode at mode; omega
  have rb : r ≤ b := by unfold Mode at mode; omega
  let X := word K N.p n
  let A := X.prod V.T
  let C := word K N.p r
  intro y P ρ low read cheap disp_self
  change N.Candidates X.lab at y
  choose x tile tape tap cost_x using fun i =>
    at_target V rdy hH short hw fit (i := i) (fresh _) (y i) (low i) (read i)
  obtain ⟨z,lo,m,rd,p,bdTape⟩ := V.redeem A Prod.snd x tape
  have bath : Bath N.p b H z (fun u => V.z u.2 - OKMod.rep u.1) :=
    m.sees (l.constant (A := word K N.p b) tap)
  have pref := prefix_read (T := V.T.lab) (x := z) (z := V.z) rdy short hH kr hr (bath.shorten rb) rd

  obtain ⟨q,t,f,g,reading,sum⟩ :=
    split_tile (T := V.T.lab) (x := z) (z := V.z)
      (W := N.web) (i := none) hH.le mode hr lo bath
  refine ⟨q,f.low lo,(f.map OKMod.rep).reads lo pref,?_,?_⟩
  · have lim : cost N.δ (N.send x) ≤
        P + V.allowance + bill N.web K H (b+e) - J.mass * k * H / 2 := by
      refine l.cost_le x (fun i => (cost_x i).trans ?_)
      exact sub_le_sub_right (add_le_add (add_le_add (cheap i) le_rfl) le_rfl) _
    rw [bill_add] at lim
    have paid := bdTape t g reading
    have add := bill_add N.web K H a (b-a)
    rw [Nat.add_sub_of_le ab] at add
    exact ledger bd lim p paid add sum
  · intro u
    let fst : Map A.lab X.lab := ⟨Prod.fst,trivial⟩
    let sh : X.Hom C := ⟨(shorten hr).toAddMonoidHom,trivial⟩
    have h : disp X fst z (N.send y) ≤ ρ := by
      apply (m _ _ _).trans
      exact l.disp_le x _ _ y (fun i => ((tile i).disp X id _).trans (disp_self i))
    exact (f.disp C id u).trans ((disp_comp_le X C fst sh z (N.send y) u).trans
      (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by norm_num)))


public theorem passage : Pass := by
  rintro ι fi N fine l K S J H k n r hr E rdy hH kr short
    ⟨a,b,e,w,loss,mode,seg,fit,fresh,hw,bd⟩
  change loss + bill N.web K H e < J.mass*k*H/2 + k^2*E/N.c at bd
  have he := half_pos (sub_pos.mpr bd)
  obtain ⟨V⟩ := issue l seg he
  exact estimate l V mode hr kr rdy short hH fit fresh hw (by linarith only)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
