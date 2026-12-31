module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractSpec
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FrobLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TwoEnds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI

/-!
# Applying the prime-field test
-/

@[expose] public section

noncomputable section

/-! ## Prime-field test from bridge -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections

lemma phi_ne {K : Type} [Field K] {q : ℕ} (hq : q ≠ 1) :
    phi (R := K) q ≠ 0 := by
  intro h
  have g := congrArg (fun f => AddMonoidAlgebra.coeff f (q, 1)) h
  simp [phi_eq, hq, Ne.symm hq] at g

variable [RawAPI] [WinAPI] [Arith.HaveCanSpec]

section

variable {s : Scale} {B : Base} [B.Valid] (r : Realization s B)
  (q : Nat.Primes)

def phiPkt (a t : ℝ) : (shelf r a).Cut :=
  let b := a - ((q.val + 1 : ℕ) : ℝ) * t
  (r.map (F := ⊥) (bin s a) (bin s b) (phiM s a b q.val t)).ker

lemma v_phi {F : LField} (v : FinPlace F) (l u : ℝ) {a t : ℝ} (ht : 0 ≤ t) :
    (B.place F v.toPlace).canSpec.sp l u (r.obj (bin s a)) (phiPkt r q a t) =
      ((vView r v l u).phiChop a q.val t).ker := by
  let b := a - ((q.val + 1 : ℕ) : ℝ) * t
  unfold phiPkt
  dsimp only
  rw [← r.full.incl (bot_le (a := F)) (paid_phi _ ht).adm, phiM_map]
  refine sp_ker r v l u _ (bin s a) (bin s b) (paid_phi _ ht).adm
    ((phiM_map _).trans (phiM_map _).symm) ((vView r v l u).onto _ _ rfl ?_)
  rw [phiM_map]
  exact (phi_code ht rfl).rank (.of_forall fun _ => pow_ne_zero _ (phi_ne q.prop.ne_one))


variable [SideAPI]

lemma phi_pair {a b d e t ρ : ℝ}
    (hl : 0 ≤ ρ) (hd : 0 ≤ d) (he : 0 ≤ e) (ht : e + (d + ρ) ≤ t)
    (hb : ((2 * q.val : ℕ) : ℝ) * t < b) :
    let f := sp (B.prime q) (ρ * Real.log q.val) (r.obj (pair s a b))
    f (brackets r a b q.val e) ⊓ f (brackets r a b 1 (q.val * d)) ≤
      f (.tensor (phiPkt r q a t) ⊤) := by
  dsimp only [sp, Base.prime]
  change
    (B.place ⊥ (botPrime q).toPlace).canSpec.sp _ _ _ _ ⊓
    (B.place ⊥ (botPrime q).toPlace).canSpec.sp _ _ _ _ ≤
    (B.place ⊥ (botPrime q).toPlace).canSpec.sp _ _ _ _
  rw [v_br r _ _ _ _ he, v_br r _ _ _ _ (mul_nonneg (by positivity) hd),
    v_lft r (botPrime q) _ _ (bin s a) (bin s b), v_phi r q _ _ _ (by linarith)]
  exact Screen.phi_pair _ q.prop hl hd he ht hb
    (silence_prime r _ _ _ _ (p_botPrime q) hl (by simp)) rfl

end


variable [SideAPI] [CrossAPI]

lemma test_close (D : Desk) {n : ℕ} (hn : 1000 ≤ n) {ρ : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4)
    {q : Nat.Primes} (hq : D.Compare n ρ q)
    {N a : ℝ} (hw : q.val * (n : ℝ) ≤ N)
    {J : D.Cut a} (rat : (D.E a).Rational J)
    (jp : 0 < D.rk J) (bond : D.Bond n N a J) :
    CloseTo (D.B.prime q) (ρ * Real.log q.val) (D.E a)
      J (phiPkt D.r q a (0.05 * n)) 0.02 := by
  let b : ℝ := q.val * n
  let v := D.B.prime q
  let τ := ρ * Real.log q.val
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have qq : (2 : ℝ) ≤ q.val := by exact_mod_cast q.prop.two_le
  have nb : n ≤ b := by dsimp [b]; nlinarith
  obtain ⟨T,ht,rt,al,_⟩ := bond n le_rfl (nb.trans hw)
  obtain ⟨Y,hy,ry,_,al'⟩ := bond b nb hw
  have c : CloseTo v τ ((D.E n).tensor (D.E b)) (T.tensor Y)
      (brackets D.r n b q.val (0.03 * n)) 0.02 := by
    unfold Desk.Compare Compared at hq
    dsimp only at hq
    rw [Nat.cast_mul] at hq
    exact hq T Y ht hy

  have s : CloseTo v τ ((D.E a).tensor (D.E b)) (J.tensor Y)
      (brackets D.r a b q.val (0.031 * n)) 0.02 := by
    rw [← zero_add (0.02 : ℝ)]
    unfold Desk.align at al
    exact close_bridge (D.E n) (D.E a) (D.E b) T J Y rt rat ry ht.pos jp hy.pos
      (close_le al) c
      (bridge D.r (botPrime q) (-τ) 0 n a b q.val
        (by positivity) (by positivity) (by linarith) (by linarith))
  unfold Desk.align at al'
  rw [show b / 1000 = q.val * ((n : ℝ) / 1000) from mul_div_assoc ..] at al'
  refine (CrossAPI.left (D.E a) (D.E b) _ _ _ ry hy.pos).mp ?_
  rw [← add_zero (0.02 : ℝ)]
  exact close_inf s (close_le al')
    (phi_pair D.r q hp.le (by positivity) (by positivity) (by linarith)
      (by dsimp [b]; push_cast; nlinarith))


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

/-! ## Prime-field test and mass of fixed reductions -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections

variable [RawAPI] [WinAPI] [Arith.HaveCanSpec]

section

variable {s : Scale} {B : Base} [B.Valid] (r : Realization s B)

lemma bad_end (q : Nat.Primes) {a t d : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : t + ((q.val + 1 : ℕ) : ℝ) * (t + d) ≤ a)
    {F : LField} (v : FinPlace F) (x : F) (hx : v.toPlace.abv x ≤ 1)
    (h : 1 ≤ v.toPlace.abv (x - x^q.val)) (l u : ℝ) :
    let f := (B.place F v.toPlace).canSpec.sp l u (shelf r a)
    f (jet r a (1, x) t) ⊓ f (phiPkt r q a d) = ⊥ := by
  let y : RingV v := ⟨_, (v.toPlace.norm_algebraMap _).le.trans hx⟩
  have e : pairMap (castV v) (1, y) = pairMap (algebraMap F v.Comp) (1, x) :=
    Prod.ext (show castV v 1 = algebraMap F v.Comp 1 by simp) rfl
  have hy : IsUnit (y - y^q.val) := by
    apply integers.isUnit_iff.mpr
    refine le_antisymm (norm_castV (y - y^q.val)) (h.trans ?_)
    rw [← v.toPlace.norm_algebraMap, map_sub, map_pow]
    exact le_rfl
  dsimp only
  rw [sp_jet r v l u e (irr_eq_top.mpr ⟨1,0,by simp⟩), v_phi r q v l u hd]
  exact (vView r v l u).phi_bad rfl hy ht hd he rfl

end


variable [GroupGapAPI]

def crossAt {R : Arith} (v : R.Place) (τ : ℝ) (A : R.Bundle) (X Y : A.Cut) : ℝ :=
  rk (sp v τ A X ⊓ sp v τ A Y)

omit [RawAPI] [WinAPI] in
lemma cross_split (B : Base) [B.Valid] (q : Nat.Primes) (F : LField)
    (τ : ℝ) (A : B.R.Bundle) (X Y : A.Cut) :
    crossAt (B.prime q) τ A X Y =
      ∑ v : AbovePrime F q, crossAt (B.place F v.1.toPlace) τ A X Y := by
  have e (w : B.R.Place) : crossAt w τ A X Y =
      gapAt w (-τ) 0 A X ⊥ - gapAt w (-τ) 0 A X Y := by
    simp only [crossAt, sp, gapAt, gap, w.canSpec.sp_bot, inf_bot_eq, Arith.rk_sb_bot]
    abel
  let : Fintype {v : FinPlace F // v.p = q} := inferInstanceAs (Fintype (AbovePrime F q))
  simp_rw [e]
  rw [GroupGapAPI.split B q F, GroupGapAPI.split B q F, Finset.sum_sub_distrib]


open PointCount
variable [SideAPI] [CrossAPI]

lemma mass_bound (D : Desk) {n : ℕ} (hn : 1000 ≤ n) {ρ : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4)
    {q : Nat.Primes} (hq : D.Compare n ρ q)
    {N m : ℝ} (hw : q.val * (n : ℝ) ≤ N) (hm : 3 * N < m) {U : D.Cut m}
    (rat : (D.E m).Rational U) (pos : 0 < D.rk U) (bond : D.Bond n N m U)
    (K : GField) (x : K) (hx : D.atJet m U K (some x))
    (unit : ∀ v : AbovePrime K q, v.1.toPlace.abv x = 1) :
    0.98 ≤ mass q x := by
  let τ := ρ * Real.log q.val
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have qq : (2 : ℝ) ≤ q.val := by exact_mod_cast q.prop.two_le
  have tp : 0 < τ := mul_pos hp (Real.log_pos (by linarith))
  have e (w : D.B.R.Place) :
      rk (sp w τ (D.E m) U) = w.weight * (τ * D.rk U) := by
    rw [sp, w.canSpec.rk_sp, Arith.width, sub_neg_eq_add, zero_add,
      max_eq_left tp.le, mul_assoc]
    rfl
  let P := phiPkt D.r q m (0.05 * n)
  have h : (1 - 0.02) * rk (sp (D.B.prime q) τ (D.E m) U) ≤
      crossAt (D.B.prime q) τ (D.E m) U P :=
    (close_iff ..).mp (test_close D hn hp hs hq hw rat pos bond)

  rw [e, D.B.weight_prime, one_mul, show (1 - 0.02 : ℝ) = 0.98 by norm_num,
    cross_split D.B q K.toLField] at h
  refine (mul_le_mul_iff_left₀ (mul_pos tp pos)).mp (h.trans ?_)
  rw [mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [ok]
  split
  · rw [mul_one, ← Base.Regular.weight (B := D.B), ← e]
    exact rk_mono inf_le_left
  · rename_i hb
    rw [mul_zero, zero_mul, crossAt]
    refine (rk_mono ?_).trans_eq Arith.rk_sb_bot
    have k := bad_end D.r q (a := m) (t := 2) (d := 0.05 * n)
      (by norm_num) (by positivity) (by push_cast; nlinarith)
      v.1 x (unit v).le (not_lt.mp hb) (-τ) 0
    exact (inf_le_inf ((D.B.place _ v.1.toPlace).canSpec.sp_mono _ _ _ hx) le_rfl).trans_eq k

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

/-! ## Flight losses -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections AddMonoidAlgebra
open scoped Ac

section

variable [Arith.HaveCanSpec] {B : Base} [B.Valid] [B.R.Excess]

lemma cost_ker {A C : B.R.Bundle} (g : Mor A.obj C.obj)
    {U : A.Cut} (h : A.Rational U)
    (hr : rk ((A.map C g).push U) = rk U)
    (P : Finset Nat.Primes) (t : Nat.Primes → ℝ) :
    ∑ q ∈ P, rk (sp (B.prime q) (t q) A U ⊓ (((B.prime q).reduce (-(t q)) 0).map g).ker) ≤
      (C.d ((A.map C g).push U)).toReal - (A.d U).toReal := by
  have e : U ⊓ (A.map C g).ker = ⊥ := by
    have k : rk ((A.map C g).push U) + rk (U ⊓ (A.map C g).ker) = rk U :=
      (len B.R.G).sb_push_add _ _
    exact (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; linarith)).symm
  have s := Arith.sum_weight_mul_excessMap_le B.coprime_prime
    (fun q => (B.prime q).canSpec) P (fun q => -(t q)) (fun _ => 0) g h C.rational_bot
  simp only [sup_bot_eq, Mor.pull_bot, e, A.d_bot, C.d_bot, EReal.toReal_zero, add_zero,
    sub_zero] at s
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) s
  rw [Arith.Specialization.excessMap, Arith.Specialization.sp_bot,
    Mor.pull_bot, Mor.pull_bot, e]

  rw [show B.R.rank (⊥ : A.Cut).obj = 0 from Sb.rk_bot A.gen, mul_zero, sub_zero,
    (B.prime q).weight_mul_len]
  exact le_rfl

lemma cost_lift {A C : B.R.Bundle} {f : Mor A.gen C.gen} {E : B.R.Twist}
    (hf : A.Budget C f E)
    {U : A.Cut} (h : A.Rational U) (hr : rk (f.push U) = rk U)
    (P : Finset Nat.Primes) (t : Nat.Primes → ℝ) :
    ∑ q ∈ P, rk (sp (B.prime q) (t q) A U ⊓
      (((B.prime q).reduce (-(t q)) 0).map hf.lift).ker) ≤
      (C.d (f.push U)).toReal - (A.d U).toReal + E.deg * rk U := by
  refine (cost_ker hf.lift h (by rw [hf.map_lift]; exact hr) P t).trans ?_
  rw [hf.map_lift, C.d_twist, (hf.rational_push h).d_eq, ← EReal.coe_add,
    EReal.toReal_coe, EReal.toReal_coe,
    show B.R.rank (f.push U).obj = rk U from hr]
  exact le_of_eq (add_sub_right_comm ..)

end

def dur (ρ : ℝ) (q : Nat.Primes) : ℝ := ρ * Real.log q.val

variable [RawAPI] [WinAPI] (D : Desk)

@[implicit_reducible]
def radar (ρ : ℝ) (q : Nat.Primes) :=
  vView D.r (botPrime q) (-dur ρ q) 0

def loss (F : ℤ[PairN]) (h : ℕ) (ρ : ℝ) (q : Nat.Primes)
    (j : ℕ) (a b : ℝ) (U : D.Cut a) : ℝ :=
  rk (sp (D.B.prime q) (dur ρ q) (D.E a) U ⊓ ((radar D ρ q).hop F h j a b).ker)


lemma ker_le_lift {s : Scale} {B : Base} [B.Valid] (r : Realization s B)
    {F : LField} (v : FinPlace F) (l u : ℝ) (X Y : Wire s)
    {N : Mat X.space Y.space F} (hn : N.Admissible)
    (M : Mat X.space Y.space (RingV v)) (e : M.map (castV v) = N.atPlace v.toPlace)
    {E : B.R.Twist} (he : 0 ≤ E)
    (h : (r.obj X).Budget (r.obj Y) (r.map X Y N) E) :
    ((vView r v l u).mp X Y M).ker ≤ (((B.place F v.toPlace).reduce l u).map h.lift).ker := by
  have j := (r.win_law _ l u).spec X Y (Mat.admission.grade hn) (cast_bound M) N hn
    (by rw [e, sub_self]; exact Mat.atMost_zero _)
    ((r.obj Y).twist E) ((r.obj Y).grow he) h.lift
    (by rw [h.map_lift, Arith.Bundle.map_grow, Mor.seq_aid])
  rw [← j, Mor.ker_seq]
  exact Mor.ker_le_pull _ _

variable {F : ℤ[PairN]} {h : ℕ} {ρ a b c : ℝ} {q : Nat.Primes}

lemma loss_zero (J : D.Cut a) : loss D F h ρ q 0 a a J = 0 := by
  rw [loss, Screen.hop, Auxiliary.hop_zero, (radar D ρ q).id, Mor.ker_aid]
  change rk (sp (D.B.prime q) (dur ρ q) (D.E a) J ⊓ ⊥) = _
  rw [inf_bot_eq, Arith.rk_sb_bot]


omit [RawAPI] [WinAPI] in
lemma chain_ker {s : Scale} {R : Type} [CommRing R] {C : Ac} [Abel C]
    (P : Lectern s R C) {X Y Z : Wire s}
    (f : Mor (P.obj X) (P.obj Y)) (g : Mor (P.obj Y) (P.obj Z))
    {U : Sb (P.obj X)} {V : Sb (P.obj Y)} (h : f.push U ≤ V) :
    P.len X (U ⊓ (f ≫ₐ g).ker) ≤ P.len X (U ⊓ f.ker) + P.len Y (V ⊓ g.ker) := by
  rw [Mor.ker_seq, ← P.push f, add_comm, Mor.push_inf_pull]
  exact add_le_add ((P.strictly X).monotone (inf_le_inf_right _ inf_le_left))
    ((P.strictly Y).monotone (inf_le_inf_right _ h))

variable [Arith.HaveCanSpec]


lemma loss_chain (hf : Auxiliary h F) {j : ℕ}
    (hb : a - 1 = b) (hc : b - j = c) (J : D.Cut a) :
    loss D F h ρ q (j + 1) a c J ≤ loss D F h ρ q 1 a b J +
      loss D F h ρ q j b c ((D.hop F h 1 a b).push J) := by
  let P := radar D ρ q
  have e : P.hop F h (j + 1) a c = P.hop F h 1 a b ≫ₐ P.hop F h j b c := by
    rw [Nat.add_comm]
    unfold Screen.hop
    rw [← P.seq (bin D.s a) (bin D.s b) (bin D.s c) rfl rfl]
    exact (P.congr (bin D.s a) (bin D.s c) rfl (hf.hop_seq (j := 1) (by simpa) hc)).symm
  rw [loss, e]
  exact chain_ker P.toLectern _ _ (push_v_le D.r (botPrime q) _ _
    (D.B.place ⊥ (botPrime q).toPlace).canSpec
    (bin D.s a) (bin D.s b) (hf.hop_paid (j := 1)).adm
    ((hop_map _).trans (hop_map _).symm) J)


lemma loss_step [D.B.R.Excess] (ρ) (hf : Auxiliary h F)
    {J : D.Cut a} (rat : (D.E a).Rational J) (V : D.Cut b)
    (hv : V = (D.hop F h 1 a b).push J) (hr : D.rk V = D.rk J) :
    (D.E b).Rational V ∧
      ∀ P : Finset Nat.Primes, (∑ q ∈ P, loss D F h ρ q 1 a b J) ≤
        D.ht b V - D.ht a J + 4 * D.rk J := by
  have p : Paid (hopM (R := (⊥ : LField)) D.s F h 1 a b) (archFee 4) := by
    rw [show (4 : ℝ) = 4 * (1 : ℕ) by simp]
    exact hf.hop_paid
  have g := p.arch D.r (bin D.s a) (bin D.s b)
  subst V
  refine ⟨g.rational_push rat, fun P => ?_⟩
  have k := cost_lift g rat hr P (dur ρ)
  rw [Arith.Place.deg_twist, roof_weight, one_mul] at k
  refine le_trans (Finset.sum_le_sum fun q _ => rk_mono (inf_le_inf le_rfl ?_)) k
  exact ker_le_lift D.r (botPrime q) (-dur ρ q) 0 (bin D.s a) (bin D.s b)
    p.adm (hopM D.s F h 1 a b) ((hop_map _).trans (hop_map _).symm)
    ((roof D.B).twist_nonneg (by norm_num)) g


variable [SideAPI] [CrossAPI]

lemma loss_hit (hf : Auxiliary h F)
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4) {n : ℕ} (hn : 1000 ≤ n)
    (hq : D.Compare n ρ q) {N : ℝ} (hw : q.val * (n : ℝ) ≤ N) {J : D.Cut a}
    (rat : (D.E a).Rational J) (bond : D.Bond n N a J)
    {d : ℕ} (hb : a - d = b) (ok : BlockOK n F h q d) :
    reward ρ q * D.rk J ≤ loss D F h ρ q d a b J := by
  have tp : 0 < dur ρ q := mul_pos hp (Real.log_pos (by exact_mod_cast q.prop.one_lt))
  rcases le_or_gt (D.rk J) 0 with hz|hz
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) tp.le) hz).trans
      (show 0 ≤ loss .. from (Arith.rk_sb_bot.symm.trans_le (rk_mono bot_le)))
  have k := (close_iff ..).mp (test_close D hn hp hs hq hw rat hz bond)
  have e (U : D.Cut a) :
      rk (sp (D.B.prime q) (dur ρ q) (D.E a) U) = dur ρ q * D.rk U := by
    rw [sp, Arith.Specialization.rk_sp, D.B.weight_prime, one_mul,
      Arith.width, zero_sub, neg_neg, max_eq_left tp.le]
    rfl
  rw [reward, mul_assoc, show (0.98 : ℝ) = 1 - 0.02 by norm_num]
  refine le_trans (le_of_eq (congrArg (_ * ·) (e J).symm) |>.trans k) (rk_mono (inf_le_inf le_rfl ?_))
  obtain ⟨r,hr,hm⟩ := ok.power
  refine le_trans (v_phi D.r q (botPrime q) (-dur ρ q) 0 (by positivity)).le ?_
  have nn : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  exact Screen.phi_le_hop _ hf hm (by positivity) hp.le (by rw [hr]; linarith)
    hb (silence_prime D.r _ _ _ _ (p_botPrime q) hp.le (by simp [dur])) rfl rfl


theorem flight [D.B.R.Excess] (hf : Auxiliary h F)
    (hp : 0 < ρ) (hs : ρ < 1 / 10^4) : Nonempty (Flight D F h ρ) :=
  ⟨{ loss := loss D F h ρ
     step := by
       intro a' b' _ J rat V hv hr
       exact loss_step D ρ hf rat V hv hr
     zero := fun _ _ J => loss_zero D J
     chain := by
       intro a' b' c' q' j hb hc J _
       exact loss_chain D hf hb hc J
     hit := by
       intro q' n N a' b' hn hq hw _ J rat bond d hb ok
       exact loss_hit D hf hp hs hn hq hw rat bond hb ok }⟩

theorem openAPI [GroupGapAPI] (h : ∀ R : Arith, R.Excess) : OpenAPI where
  flight D' _ _ hf _ hp hs :=
    letI := h D'.B.R
    flight D' hf hp hs
  mass := mass_bound

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
