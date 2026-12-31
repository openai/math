module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Nova
public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.ModelProperties
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.PiCat
import OAI.NumberTheory.Langlands.FullSub.FullRestrict
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose

/-!
# Expanding the Nova

* Use tensor law to upgrade the kit to a PP system.
* Sequence category consisting only of constant-*mass* sequences.
* Upgrade to exact transverse projections there (CI ultraproduct).
* Reduce again to generated predicates.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open Probability.Langlands.Amal ActionA Filter
open scoped Topology

variable {Λ : Type} {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C]
variable [Abel A] [Measured A] [Abel B] [Measured B]

variable {j : TFun A B} {x : Tuple Λ B} {y : Tuple Λ A} {J : TFun A C}


lemma ofKit [TensorLawAPI]
    {M : Ac.{0}} [Abel M] [Measured M] {F : AF C M}
    (k : Kit j x y J F) :
    ∃ P : WireSys C, P.Independent ∧ Nonempty (Nova j x y J P) := by
  obtain ⟨D,_,_,_,_,i,_,hi⟩ := TensorLawAPI.realize F k.pure
  have h {X Y} (f : Mor X Y) :
      i.wireSys.len.rank f = (len M).rk (F.map f) :=
    (i.toAF.ppLength_rank (len D) f).trans (hi f)
  have e (X) : i.wireSys.mass X = len M (F X) := by
    have t := h (aid X)
    rw [RawPP.Length.rank_aid, F.map_aid, Length.rk_aid] at t
    exact t
  exact ⟨i.wireSys, inferInstance, ⟨{
    base f := by rw [h, k.base]
    len_y := k.len_y
    z := k.z
    battery c := (e _).trans (k.battery c)
    test_y := k.test_y
    test c _ _ _ := by intros; rw [h, k.test]
    act := k.act
    act_one := k.act_one
    act_seq := k.act_seq
    act_base := k.act_base
    act_tuple := k.act_tuple
    act_rk σ _ _ f := by rw [h, h]; exact k.act_rk σ f
    I := k.I
    U := ⟨k.U⟩
    pin := k.pin
    pin_limit f := by rw [h]; exact k.pin_limit f
    pin_len a X := (k.pin_len a X).trans (e X).symm
    filtered a c S := by rw [e]; exact k.filtered a c S
  }⟩⟩


variable {P : WireSys C}

lemma mass_base (k : Nova j x y J P) (X : A) :
    P.mass (J X) = len A X := by
  have e := k.base (aid X)
  rw [J.map_aid, RawPP.Length.rank_aid, Length.rk_aid] at e
  exact e

lemma mass_act (k : Nova j x y J P) (σ) (X : C) :
    P.mass (k.act σ X) = P.mass X := by
  have e := k.act_rk σ (aid X)
  rw [AF.map_aid, RawPP.Length.rank_aid, RawPP.Length.rank_aid] at e
  exact e

namespace Repeat

variable (P)

@[instance_reducible]
def sub : FullSub (Ac.pi fun _ : ℕ => C) where
  mem X := ∀ m n, P.mass (X m) = P.mass (X n)
  zero _ _ := rfl
  add {X Y} hx hy m n := by
    change P.mass (bip (X m) (Y m)) = P.mass (bip (X n) (Y n))
    rw [P.weighting.bip, P.weighting.bip, hx m n, hy m n]

instance : (sub P).UnitClosed := ⟨fun _ _ => rfl⟩
instance : (sub P).MulClosed where
  mul {X Y} hx hy m n := by
    change P.mass (X m ⊗ₒ Y m) = P.mass (X n ⊗ₒ Y n)
    rw [P.mass_tensor, P.mass_tensor, hx m n, hy m n]

abbrev Seqn : Ac := (sub P).cat

@[instance_reducible]
def ev (n : ℕ) : TFun (Seqn P) C := (sub P).restrictT (Ac.evalT _ n)


@[instance_reducible]
def diag {H : Ac.{0}} [Tensor H] (G : TFun H C) : TFun H (Seqn P) :=
  (sub P).liftT (.pi fun _ => G) (fun _ _ _ => rfl)

@[instance_reducible]
def perm (G : TFun C C) (h : ∀ X, P.mass (G X) = P.mass X) :
    TFun (Seqn P) (Seqn P) :=
  (sub P).liftT ((sub P).restrictT (.piMap (fun _ => G))) fun X m n => by
    change P.mass (G (X.1 m)) = P.mass (G (X.1 n))
    rw [h, h]; exact X.2 m n

lemma perm_congr {G G' : TFun C C} {h h'} (e : G = G') :
    perm P G h = perm P G' h' := by subst e; rfl

lemma perm_one : perm P (.id C) (fun _ => rfl) = TFun.id (Seqn P) := rfl

lemma perm_mul (G G' : TFun C C) (h h') :
    (perm P G h).seq (perm P G' h') =
      perm P (G.seq G') (fun X => (h' (G X)).trans (h X)) := rfl

omit [Abel A] [Measured A] in
lemma diag_perm (G) (h) :
    (diag P J).seq (perm P G h) = diag P (J.seq G) := rfl

abbrev SeqUL (S) := WireSys.UL UFrame.omega (fun n => P.pull (ev P n)) S


lemma exists_seq [RankQuotients.{0}] : ∃ S, Nonempty (SeqUL P S) :=
  WireSys.exists_ul _ _ (fun X => ⟨P.mass (X.1 0),
    Eventually.of_forall fun n => (X.2 n 0).le⟩)

variable {P} {S : WireSys (Seqn P)} (u : SeqUL P S)

include u in
lemma seq_mass (X : Seqn P) (n) :
    S.mass X = P.mass (X.1 n) :=
  tendsto_nhds_unique (u.tendsto_mass X) (tendsto_const_nhds.congr (X.2 n))

include u in
lemma rank {X Y} (f : Mor X Y) :
    Tendsto (fun n => P.len.rank ((ev P n).map f)) UFrame.omega.f (𝓝 (S.len.rank f)) := by
  have e := u.tendsto_len (fun n => (P.pull (ev P n)).map f ⊤)
  rw [u.cls_map, u.cls_top] at e
  exact e

lemma cyl (X Y : Seqn P) {n} (p : P.pred (X.1 n)) :
    ((P.pull (ev P n)).ten.cyl Y (X := X) p : P.pred _) =
      P.ten.cyl (Y.1 n) p :=
  P.toPP.map_aid _

include u in
lemma transverse [P.Independent] [QLinear C] [Transverse.ApproxAPI]
    (rich : ∀ r, 0 ≤ r → ∃ X, P.mass X = r) :
    S.HasTransverse where
  all_sizes r hr := by
    obtain ⟨X, h⟩ := rich r hr
    exact ⟨diag P (.id C) X, (seq_mass u _ 0).trans h⟩
  projection X Y := by
    have a := Transverse.ApproxAPI.approx P.weighting rich
    let eps (n : ℕ) := 1 / ((n:ℝ) + 1)
    have pos (n) : 0 < eps n := one_div_pos.mpr (by positivity)

    have lim : Tendsto eps UFrame.omega.f (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop
    choose W g hg pg using fun n => a (X.1 n) (Y.1 n) 1 (eps n) one_pos (pos n)
    let Z : Seqn P := ⟨Ac.piObj W, fun m n => (hg m).trans (hg n).symm⟩
    let f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
      Ac.piMor (X := (X ⊗ₒ Z).1) (Y := (Y ⊗ₒ Z).1) g
    have h : S.mass Z = 1 := (seq_mass u Z 0).trans (hg 0)
    refine ⟨Z, f, h, fun p => le_antisymm ?_ ?_⟩
    · apply le_min
      · have e := S.eval_mass.map_le f (S.ten.cyl Z p)
        rw [S.len_cyl, show S.len (⊤ : S.pred Z) = 1 from h, mul_one] at e
        exact e
      · exact (S.rk_le_mass _).trans (by rw [S.mass_tensor, h, mul_one])
    obtain ⟨p, rfl⟩ := u.surj p
    rw [← u.cls_cyl, ← u.cls_map, ← sub_zero (min _ _)]
    refine le_of_tendsto_of_tendsto' (((u.tendsto_rk p).min
      (u.tendsto_mass Y)).sub lim) (u.tendsto_rk _) fun n => ?_
    change min (rk (p n : P.pred (X.1 n))) (P.mass (Y.1 n)) - eps n ≤
      rk (P.map (g n) ((P.pull (ev P n)).ten.cyl Z (p n)))
    erw [cyl]
    simpa only [hg, mul_one] using!
      (pg n).image_flat rfl (P.flat_of_independent (X := X.1 n) (p n))


variable (k : Nova j x y J P)

abbrev zz (c) := (k.z c).map (diag P (.id C)).toAF

lemma word (n c) (w : List Λ) :
    (ev P n).map ((zz k c).word w) = (k.z c).word w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [Tuple.word, Tuple.word, (ev P n).map_seq, ih]; rfl

include u in
lemma test (c) {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) :
    S.len.rank ((zz k c).test (diag P J) w f) = (len B).rk (x.test j w f) := by
  have e (n) :
      (ev P n).map ((zz k c).test (diag P J) w f) =
        (k.z c).test J w f := by
    rw [Tuple.test, Tuple.test]
    refine (map_sum ((ev P n).mapHom _ _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    change (ev P n).map ((zz k c).word (w i)) ⊗ₐ J.map (f i) = _
    rw [word]; rfl
  rw [← k.test c w f]
  exact tendsto_nhds_unique (rank u _) (tendsto_const_nhds.congr fun n =>
    congrArg P.len.rank (e n).symm)


def pin (n : ℕ) (i : k.I) : ModFun ((regular (Seqn P)).restrict (diag P J)) ((regular B).restrict j) where
  toAF := (ev P n).toAF.seq (k.pin i).toAF
  move X a := (k.pin i).move (X.1 n) a
  natural f g := (k.pin i).natural ((ev P n).map f) g
  assoc X a b := (k.pin i).assoc (X.1 n) a b
  unit X := (k.pin i).unit (X.1 n)

include u in
lemma pin_limit {X Y} (f : Mor X Y) :
    Tendsto (fun a : ℕ × k.I => (len B).rk ((pin k a.1 a.2).map f))
      (UFrame.omega.prod k.U).f (𝓝 (S.len.rank f)) := by
  intro s hs
  apply (UFrame.omega.eventually_prod).mpr
  filter_upwards [(rank u f).eventually (eventually_eventually_nhds.mpr hs)]
    with n hn
  exact k.pin_limit ((ev P n).map f) hn

lemma same (σ) (c) :
    ((zz k c).map (perm P (k.act σ) (mass_act k σ)).toAF).Same (zz k (σ c)) := by
  obtain ⟨e, he⟩ := k.act_tuple σ c
  change (((k.z c).map (k.act σ).toAF).map (diag P (.id C)).toAF).Same _
  let d := (diag P (.id C)).toAF
  refine ⟨d.iso e, fun l => ?_⟩
  change d.map _ ≫ₐ d.map e.hom = d.map e.hom ≫ₐ d.map _
  rw [← d.map_seq, ← d.map_seq, he]


include u in
lemma action (σ) {X Y} (f : Mor X Y) :
    S.len.rank ((perm P (k.act σ) (mass_act k σ)).map f) = S.len.rank f :=
  tendsto_nhds_unique (rank u _) ((rank u f).congr (fun n =>
    (k.act_rk σ ((ev P n).map f)).symm))

def upgrade (u : SeqUL P S) (k : Nova j x y J P) : Nova j x y (diag P J) S where
  base f :=
    tendsto_nhds_unique (rank u _) (tendsto_const_nhds.congr fun _ => (k.base f).symm)
  len_y := k.len_y
  z := zz k
  battery c := (seq_mass u _ 0).trans (k.battery c)
  test_y := k.test_y
  test := test u k
  act σ := perm P (k.act σ) (mass_act k σ)
  act_one := (perm_congr P k.act_one).trans (perm_one P)
  act_seq σ τ := (perm_mul ..).trans (perm_congr P (k.act_seq σ τ))
  act_base σ := (diag_perm ..).trans (congrArg _ (k.act_base σ))
  act_tuple := same k
  act_rk σ := action u k σ
  I := ℕ × k.I
  U := UFrame.omega.prod k.U
  pin a := pin k a.1 a.2
  pin_limit := pin_limit u k
  pin_len a X := (k.pin_len a.2 (X.1 a.1)).trans (seq_mass u X a.1).symm
  filtered a c X := by
    rw [seq_mass u X a.1]
    exact k.filtered a.2 c (X.1 a.1)

end Repeat


def core (P : WireSys C) : P.Sub where
  toClosed := P.coreClosed
  cyl Y {X} := by
    rintro _ ⟨_, _, f, g, rfl⟩
    exact ⟨_, _, f ▷ₐ Y, g ▷ₐ Y, ((P.ten.cylHom Y).app_ppair f g).symm⟩

def trim (k : Nova j x y J P) (D : P.Sub) : Nova j x y J D.sys :=
  { k with }

public theorem expand
    [QLinear A] (rich : ∀ r, 0 ≤ r → ∃ X, len A X = r)
    [RankQuotients.{0}] [Transverse.ApproxAPI] [TensorLawAPI]
    (k : Supply j x) :
    ∃ (y : Tuple Λ A) (C : Ac.{0}) (_ : Tensor C)
      (J : TFun A C) (P : WireSys C) (k : Nova j x y J P),
      P.Free ∧ P.Independent ∧ P.HasTransverse ∧ k.U.CI := by
  obtain ⟨y,N,M,_,_,_,J,F,⟨k⟩⟩ := k
  obtain ⟨P, _, ⟨k⟩⟩ := ofKit k
  have : QLinear N := J.qLinear_target
  obtain ⟨S, ⟨u⟩⟩ := Repeat.exists_seq P
  have : S.Independent := u.independent
  have : S.HasTransverse := Repeat.transverse u (fun r hr => by
    obtain ⟨X, h⟩ := rich r hr
    exact ⟨J X, (mass_base k X).trans h⟩)
  exact ⟨y, _, _, _, _, trim (Repeat.upgrade u k) (core S),
    S.corePP_free, inferInstance, inferInstance, UFrame.ci_prod_left _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
