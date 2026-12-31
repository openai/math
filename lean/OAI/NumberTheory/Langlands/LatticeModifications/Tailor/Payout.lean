module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Payer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.DoorPay
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Coverage through a vacancy square

Flow:

* Ordinary currency along an increment. Square commutes at chip, gear, and along
  paying-in (chute). Tap square: even after tensoring in spectator.
* Pure gap inequality (Estimate.pair) through any square with split-epi bills.
* Applying even across specialization. You don't need preimage to specialize
  losslessly: one-sided inclusion and knowing the deficit (hole) in advance
  suffice.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tailor

open scoped Ac
open Supply

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {g : Foundry B S} {W : WireSys B.N}
  {x : Tailor W} {s : g.Shop} (v : x.a.View) {r : (B.script S W).Record}

variable {A D H : Tokens}

public structure InvoiceRow (r : (B.script S W).Record) (A D H : Tokens) : Prop where
  sound : r.Sound
  cat : CatWords A D H
  lo : A.Plain
  add : D.Plain
  hi : H.Plain
  stock : H ⊆ r.tray.kit.tokens

public theorem InvoiceRow.base (i : InvoiceRow r A D H) :
    CatWords (r.tray.base A) (r.tray.base D) (r.tray.base H) := by
  rw [i.lo.base, i.add.base, i.hi.base]
  exact i.cat.pay

public lemma bill_mul (q : x.Quotes s r) (i : InvoiceRow r A D H) :
    (x.wire.mul _ _).hom ≫ₐ
      x.wire.map (g.lib.mul (r.tray.currencyWord A) (r.tray.currencyWord D)
        (r.tray.currencyWord H)) ≫ₐ
        (x.actor s).bill r H =
    (x.actor s).bill r A ⊗ₐ (x.actor s).bill r D ≫ₐ
      ((x.actor s).gear r).book.mul A D H := by
  have m := q.written.book_mul i.cat i.stock i.hi
  rw [← i.lo.base r.tray, ← i.add.base r.tray, ← i.hi.base r.tray] at m
  have z := ((q.bill (i.cat.left.trans i.stock) i.lo).2.tensor
    (q.bill (i.cat.right.trans i.stock) i.add).2).seq m
  rw [← q.chips.quotient.mul i.base (by
    rw [i.hi.base]
    exact i.hi.badges i.sound.names i.stock)] at z
  erw [← Mor.seq_assoc]
  exact (z.trans (ArrowEq.rfl.seq (q.bill i.stock i.hi).2.symm)).eq.symm

section
variable {K N : Ac.{0}} [Tensor K] [Tensor N] (G : TFun K N)

private theorem reassoc (X Y E : K) :
    (tAssoc ..).inv ≫ₐ (G.mul X Y).hom ▷ₐ G E ≫ₐ (G.mul ..).hom =
    G X ◁ₐ (G.mul Y E).hom ≫ₐ (G.mul ..).hom ≫ₐ G.map (tAssoc X Y E).inv := by
  apply (G.toAF.map_isIso (tAssoc X Y E).hom_isIso).cancel_right.mp
  simp only [Mor.seq_assoc, G.assoc, IsoA.inv_hom_seq, ← G.map_seq, IsoA.inv_hom,
    G.map_aid, Mor.seq_aid]

private theorem map_plug {X Y Z : K} (m : Mor (X ⊗ₒ Y) Z) (p : Spigot Y) :
    Palet.plug (p.map G.toSTFun).val ((G.mul ..).hom ≫ₐ G.map m) ≫ₐ
      (G.mul ..).hom =
    (G.mul ..).hom ≫ₐ G.map (Palet.plug p.val m) := by
  simp only [Palet.plug, Spigot.map, wr_seq, Mor.seq_assoc, G.mul_nat_right]
  rw [raₐ% reassoc, ← raₐ% wl_seq, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    raₐ% G.mul_nat_left, ← G.map_seq, ← G.map_seq]

private theorem square_plug {X Y Z X' Y' Z' : N}
    (x : Mor X X') (y : Mor Y Y') (z : Mor Z Z')
    {m : Mor (X ⊗ₒ Y) Z} {m' : Mor (X' ⊗ₒ Y') Z'}
    (h : m ≫ₐ z = x ⊗ₐ y ≫ₐ m') (p : Spigot Y) :
    Palet.plug p.val m ≫ₐ z ▷ₐ _ =
      x ▷ₐ _ ≫ₐ Palet.plug (p.post y).val m' := by
  simp only [Palet.plug, Spigot.post, Mor.seq_assoc]
  rw [← wr_seq, h, wr_seq, ← raₐ% tAssoc_inv_nat, raₐ% tMap_seq_tMap, Mor.aid_seq, raₐ% wr_seq_wl]

private theorem map_square_plug {X Y Z : K} {X' Y' Z' : N}
    (x : Mor (G X) X') (y : Mor (G Y) Y') (z : Mor (G Z) Z')
    {m : Mor (X ⊗ₒ Y) Z} {m' : Mor (X' ⊗ₒ Y') Z'}
    (h : (G.mul ..).hom ≫ₐ G.map m ≫ₐ z = x ⊗ₐ y ≫ₐ m') (p : Spigot Y) :
    G.map (Palet.plug p.val m) ≫ₐ (G.mul ..).inv ≫ₐ z ▷ₐ _ =
      ((G.mul ..).inv ≫ₐ x ▷ₐ _) ≫ₐ Palet.plug ((p.map G.toSTFun).post y).val m' := by
  apply (G.mul ..).hom_isIso.cancel_left.mp
  rw [← raₐ% map_plug, IsoA.hom_inv_seq, Mor.seq_assoc, IsoA.hom_inv_seq]
  rw [← Mor.seq_assoc] at h
  exact square_plug x y z h _

end

variable (x s r)

abbrev tapBill (A D : Tokens) :=
  (x.wire.mul _ (g.tap (r.tray.currencyWord D))).inv ≫ₐ (x.actor s).bill r A ▷ₐ _

abbrev tapVac (A D H : Tokens) :=
  Palet.plug (x.chipTap s r D).val (((x.actor s).gear r).book.mul A D H)

variable {x s r}

theorem tap_square (q : x.Quotes s r) (i : InvoiceRow r A D H) :
    x.wire.map (g.chute _ _ _) ≫ₐ x.tapBill s r H D =
      x.tapBill s r A D ≫ₐ x.tapVac s r A D H :=
  map_square_plug x.wire _ _ _ (bill_mul q i) (g.src _)

lemma tap_split (q : x.Quotes s r) (a : A.Plain) (h : A ⊆ r.tray.kit.tokens) (D : Tokens) :
    (x.tapBill s r A D).SplitEpi := by
  obtain ⟨u, hu⟩ := (q.bill h a).1.split
  refine ⟨u ▷ₐ _ ≫ₐ (x.wire.mul ..).hom, ?_⟩
  rw [tapBill, Mor.seq_assoc, IsoA.hom_inv_seq, ← wr_seq, hu, tMap_aid]

lemma tap_pre (q : x.ReceiptCut s v r A) (D : Tokens) :
    (x.a.port v).sys.pre (x.tapBill s r A D) ((x.a.port v).tag (x.chipWr s v r A D q)) =
      (x.port v).sys.ten.cyl (g.tap (r.tray.currencyWord D)) (x.creditTag s v r A q) := by
  rw [tapBill, (x.a.port v).sys.pre_seq, ← (x.a.port v).sys.map_hom,
    chipWr, PIT.Lamp.wr_eq_fitted _ (x.a.socket v).fit (x.a.rich v)]
  change (x.a.port v).sys.map _ ((x.a.port v).sys.pre _
    ((x.a.port v).sys.ten.cyl (x.wire (g.tap _)) ((x.a.port v).tag q))) = _
  erw [← (x.a.port v).sys.ten.cyl_pre]
  rfl

-- Compare CatWords.zoom_in
public theorem InvoiceRow.words (i : InvoiceRow r A D H) :
    CatWords (r.tray.currencyWord A) (r.tray.currencyWord D) (r.tray.currencyWord H) :=
  ⟨Finset.disjoint_left.mpr (by
    rintro ⟨_, _⟩ a b
    exact Finset.disjoint_left.mp i.base.disj
      (Badges.mem_withZoom.mp a).1 (Badges.mem_withZoom.mp b).1), by
    unfold Tray.currencyWord
    rw [← i.base.eq]
    ext ⟨_, _⟩
    simp only [Finset.mem_union, Badges.mem_withZoom, or_and_right]⟩

lemma debt_plan (q : x.Quotes s r) (a : A.Plain) (h : A ⊆ r.tray.kit.tokens) :
    x.debt s v r A ⊥ (r.plan (r.tray.currencyWord A)) = 0 := by
  unfold debt creditTag
  exact rdist_eq_zero.mpr (by
    erw [Mor.pull_bot]
    exact (q.bill h a).1.ker v)

namespace Estimate

open Ranked

variable {C : Ac} [Tensor C] (S : WireSys C)
  {X Y : C}

lemma gap_pre (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    gap p (S.pre f q) = gap (S.map f p) q := by
  rw [gap, gap_eq]
  simp only [S.rk_eq]
  linarith [S.len.exchange f p q]

lemma col_pre {f : Mor X Y} (hf : f.SplitEpi) (q : S.pred Y) :
    gap ⊤ (S.pre f q) = gap ⊤ q := by
  obtain ⟨t, ht⟩ := hf
  have top : ⊤ ≤ S.map f ⊤ :=
    calc
      _ = S.map (t ≫ₐ f) ⊤ := by rw [ht, S.map_aid]
      _ ≤ _ := by rw [S.map_seq]; exact S.map_mono _ le_top
  rw [gap_pre, top.antisymm' le_top]

lemma dist_pre (f : Mor X Y) (p q : S.pred Y) :
    rdist (S.pre f p) (S.pre f q) ≤ rdist p q := by
  unfold rdist
  exact add_le_add (S.gap_pre ..) (S.gap_pre ..)

lemma dist_vac (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    rdist p (S.pre f q) ≤ rk (S.pre f ⊥) + rdist (S.map f p) q := by
  apply (rdist_triangle _ (S.pre f (S.map f p)) _).trans
  refine add_le_add ?_ (dist_pre ..)
  let k := S.pre f ⊥
  rw [S.pre_map]
  have e : rk k = gap k (⊥ : S.pred _) := by simp [gap]
  rw [rdist_of_le le_sup_right, ← gap_eq]
  exact le_trans (gap_anti_right bot_le _) e.ge

lemma cost_identity {L : Type*} [Lattice L] [OrderTop L] [Ranked L] (x y : L) :
    rdist x y = 2 * gap y x + gap ⊤ y - gap ⊤ x := by
  simp only [rdist, gap, top_inf_eq, inf_comm y x]
  ring

variable {T U : C} {g : Mor T U} {f : Mor X Y} {l : Mor X T} {r : Mor Y U}

lemma below (sq : f ≫ₐ r = l ≫ₐ g) (hl : l.SplitEpi) (hr : r.SplitEpi)
    {c : S.pred X} {a : S.pred Y} (sub : c ≤ S.pre f a)
    {e : ℝ} (col : gap ⊤ a = gap ⊤ c + e)
    (q : S.pred U) :
    e + rdist (S.pre l (S.pre g q)) c ≤
      rdist (S.pre r q) a + gap ⊤ (S.map g ⊤) := by
  have one : gap c (S.pre l (S.pre g q)) ≤ gap a (S.pre r q) := by
    rw [← S.pre_seq, ← sq, S.pre_seq]
    exact (gap_mono_left sub _).trans (S.gap_pre ..)
  rw [cost_identity, cost_identity, col_pre S hl, col_pre S hr, gap_pre S g]
  linarith only [one, col, gap_triangle ⊤ (S.map g ⊤) q]

lemma pair (sq : f ≫ₐ r = l ≫ₐ g) (hl : l.SplitEpi) (hr : r.SplitEpi)
    {c : S.pred X} {a : S.pred Y} (sub : c ≤ S.pre f a)
    {e : ℝ} (nonneg : 0 ≤ e) (col : gap ⊤ a = gap ⊤ c + e)
    (p : S.pred T) (q : S.pred U) :
    e ≤ rdist (S.pre r q) a + gap ⊤ (S.map g ⊤) ∧
    rdist (S.pre l p) c ≤
      rdist (S.pre r q) a + gap ⊤ (S.map g ⊤) +
        rk (S.pre g ⊥) + rdist (S.map g p) q := by
  have h := below S sq hl hr sub col q
  refine ⟨(le_add_of_nonneg_right (rdist_nonneg ..)).trans h, ?_⟩
  rw [add_assoc]
  refine le_trans (rdist_triangle _ (S.pre l (S.pre g q)) _) ?_
  rw [add_comm]
  exact add_le_add ((le_add_of_nonneg_left nonneg).trans h)
    ((dist_pre ..).trans (dist_vac S g p q))

end Estimate

-- identification with lamp rank at scale one

section
variable (a : Armor) (w : a.View) {X Y : a.B.N} (f : Mor X Y)

lemma rk_tag (s : Sb ((a.eye w).eval X)) :
    rk ((a.port w).tag s) = rk s := by
  rw [(a.port w).rk_tag, a.w, div_one]
  rfl

lemma gap_tag (s t : Sb ((a.eye w).eval X)) :
    gap ((a.port w).tag s) ((a.port w).tag t) = gap s t := by
  unfold gap
  rw [rk_tag]
  rw [← rk_tag a w (s ⊓ t)]
  rfl

lemma ker_len :
    rk ((a.port w).sys.pre f ⊥) = len _ (((a.eye w).eval.map f).ker.obj) := by
  change rk ((a.port w).tag (((a.eye w).eval.map f).pull ⊥)) = _
  rw [Mor.pull_bot, rk_tag]
  rfl

lemma coker_len :
    gap ⊤ ((a.port w).sys.map f ⊤) = len _ (((a.eye w).eval.map f).range.quot) := by
  change gap ((a.port w).tag ⊤) ((a.port w).tag (((a.eye w).eval.map f).push ⊤)) = _
  rw [Mor.push_top, gap_tag, gap, top_inf_eq]
  let s := ((a.eye w).eval.map f).range
  change (len _).sb (⊤ : Sb _) - (len _).sb s = _
  rw [Length.sb_top]
  exact sub_eq_of_eq_add' ((len _).sb_add_quot s).symm

lemma error_eq (s : Sb ((a.eye w).eval X)) (t : Sb ((a.eye w).eval Y)) :
    rdist ((a.port w).sys.map f ((a.port w).tag s)) ((a.port w).tag t) =
      rdist (((a.eye w).eval.map f).push s) t :=
  congrArg₂ (· + ·) (gap_tag ..) (gap_tag ..)

end

lemma sp_col {C : Ac} [Tensor C] {S T : WireSys C} (f : S.Spec T)
    {X} (p : S.pred X) :
    gap ⊤ (f.sp p) = gap ⊤ p := by
  simp only [gap, top_inf_eq]
  rw [← f.sp_top, f.rk_sp, f.rk_sp]

lemma amp_debt (h : g.Stable W) (q : x.ReceiptCut s v r A)
    (k : B.Cuts S W (r.tray.currencyWord A)) (d : Sigils) :
    rdist ((x.port v).sys.ten.cyl _ (x.creditTag s v r A q))
      ((x.special v).sp (g.pad d k)) = x.debt s v r A q k := by
  have e : (x.port v).sys.mass (g.tap d) = 1 := by
    have z := (x.special v).rk_sp (⊤ : W.op.pred (g.tap d))
    rw [(x.special v).sp_top] at z
    exact z.trans (h.mass_tap d)
  unfold Foundry.pad rdist
  erw [(x.special v).sp_cyl, (x.port v).sys.gap_cyl, (x.port v).sys.gap_cyl, e,
    mul_one, mul_one]
  rfl

lemma payout (h : g.Stable W) (qm : x.Quotes s r) (i : InvoiceRow r A D H)
    (q : x.ReceiptCut s v r A) (p : x.ReceiptCut s v r H)
    (k : B.Cuts S W (r.tray.currencyWord H)) :
    g.hole (r.tray.currencyWord A) (r.tray.currencyWord D) k ≤
        x.debt s v r H p k + len _ (x.chipVac s v r A D H).range.quot ∧
    x.cashDebt s v r A D H q k ≤ x.debt s v r H p k +
      len _ (x.chipVac s v r A D H).range.quot +
      len _ (x.chipVac s v r A D H).ker.obj +
      x.chipError s v r A D H q p := by
  let a := r.tray.currencyWord A
  let d := r.tray.currencyWord D
  let b := r.tray.currencyWord H
  let s₀ := x.special v
  have sub : s₀.sp (g.cash a d k) ≤ (x.port v).sys.pre (g.chute a d b)
      (s₀.sp (g.pad d k)) :=
    (x.port v).sys.map_le_iff.mp (s₀.inc _ (W.op.map_pre_le ..))
  have eq : gap ⊤ (s₀.sp (g.pad d k)) =
      gap ⊤ (s₀.sp (g.cash a d k)) + g.hole a d k := by
    rw [sp_col, sp_col, h.col_pad, h.hole_eq a d k]
  have z := Estimate.pair (x.a.port v).sys (tap_square qm i)
    (tap_split qm i.lo (i.cat.left.trans i.stock) _)
    (tap_split qm i.hi i.stock _) sub (gap_nonneg ..) eq
    ((x.a.port v).tag (x.chipWr s v r A D q)) ((x.a.port v).tag (x.chipWr s v r H D p))
  erw [ker_len, coker_len, error_eq, tap_pre, tap_pre, amp_debt v h] at z
  exact z

public theorem paymentLaw (x : Tailor W) (s : g.Shop) (v : x.a.View)
    (r : (B.script S W).Record) (A D H : Tokens) :
    x.PaymentLaw s v r A D H := by
  intro ready qm sound staffed cat pl pd ph high
  have i : InvoiceRow r A D H := ⟨sound, cat, pl, pd, ph, high⟩
  have h : g.Stable W := ⟨ready, Backdrop.Opals.annual_mass staffed⟩
  refine ⟨i.words, h, ?_, fun q p k => (payout v h qm i q p k).2, ?_⟩
  · have z := (payout v h qm i ⊥ ⊥ (r.plan (r.tray.currencyWord H))).1
    rw [debt_plan v qm ph high, zero_add] at z
    exact z
  · intro q k z
    rw [← amp_debt v h q z (r.tray.currencyWord D), rdist_comm (g.pad ..)]
    exact (rdist_triangle ..).trans (add_le_add (le_refl (x.cashDebt ..))
      ((x.special v).dist_sp_le ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Tailor
