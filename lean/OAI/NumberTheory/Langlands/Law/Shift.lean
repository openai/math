module

public import OAI.NumberTheory.Langlands.Law.Multiply
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Shifts and local balance

As in Paper 4 we use a shift of a law by precomposing
with a coefficient action. Even without assuming coherence,
shifts commute. For a compatible law every shift of positive factor,
after normalizing, gives back the original law. Also the restriction
to each one-object orbit of the action is fixed by the mass.

These two properties together, in the presence of the seed hypothesis,
will be used for a converse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C A} {L : TLaw C A}

/-- Law is invariant up to scale under each positive-length shift. -/
def InvariantShift (S : ActionA C A) (L : TLaw C A) : Prop :=
  ∀ a, 0 < len A a → L.pull (S.right a) = len A a • L

/-- Law on the orbit of x agrees with the regular law times the mass at x. -/
def BalancedAt (S : ActionA C A) (L : TLaw C A) (x : C) : Prop :=
  L.pull (S.left x) = L.mass x • own (AF.id A)

/-- Compatibility upgrade principle, at fixed coefficients. -/
def ShiftBalance (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ {C : Ac.{0}} {S : ActionA C A} {L : TLaw C A},
    Realizable L → InvariantShift S L → (∀ x, BalancedAt S L x) → Compatible S L

section
omit [Abel A] [Measured A]

/-- Commute a shift past the action. -/
def shiftComm (S : ActionA C A) (a : A) :
    BiAI (S.pre (S.right a) (AF.id A)) (S.post (S.right a)) where
  app x b :=
    ((S.assoc x a b).trans (S.iso (.refl x) (tBraid _ _))).trans
      (S.assoc x b a).symm
  natural {x y b c} f g := by
    dsimp only [BiAF.pre, BiAF.post, BiAF.right, AF.id, IsoA.trans, IsoA.symm, BiAF.iso,
      IsoA.refl]
    rw [← (S.assoc y c a).hom_isIso.cancel_right]
    simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rw [← Mor.seq_assoc, S.assoc_nat f (aid _) g, Mor.seq_assoc,
      S.assoc_nat f g (aid _), ← Mor.seq_assoc (S.assoc x b a).inv,
      IsoA.inv_hom, Mor.aid_seq, ← S.map_seq, tBraid_nat, ← S.map_seq,
      Mor.seq_aid, Mor.aid_seq]

def shiftCommAI (S : ActionA C A) (a b : A) :
    AI ((S.right a).seq (S.right b)) ((S.right b).seq (S.right a)) :=
  ⟨fun x => (shiftComm S a).app x b, fun f => (shiftComm S a).natural f (aid b)⟩

end

variable [TensorMeasured A] [Calc]

namespace Compatible

theorem pull_shift (h : Compatible S L) (a : A) :
    Compatible S (L.pull (S.right a)) :=
  h.pull _ (shiftComm S a)

theorem shift (h : Compatible S L) (a : A) :
    L.pull (S.right a) = len A a • L := by
  funext t
  rw [(h.pull_shift a).balanced, TLaw.pull_rk]
  change L.rk (S.map _ (aid a)) = len A a * L t
  rw [h.rk_map, Length.rk_aid, h.balanced, mul_comm]

theorem invariantShift (h : Compatible S L) : InvariantShift S L :=
  fun a _ => h.shift a

theorem orbit (h : Compatible S L) (x : C) :
    Compatible (regular A) (L.pull (S.left x)) :=
  h.pull _ ⟨S.assoc x, fun f g => S.assoc_nat (aid x) f g⟩

theorem balancedAt (h : Compatible S L) (x : C) : BalancedAt S L x := by
  funext t
  rw [(h.orbit x).balanced, TLaw.pull_rk]
  exact h.rk_map (aid x) _

end Compatible


namespace Realizable

open CategoryTheory.Langlands

theorem mass_iso (h : Realizable L) {x y : C} (e : IsoA x y) :
    L.mass x = L.mass y :=
  h.respectsSplit.sq e e (by simp)

theorem mass_bip (h : Realizable L) (x y : C) :
    L.mass (bip x y) = L.mass x + L.mass y := by
  obtain ⟨B, _, _, _, _, _, F, _, rfl⟩ := Calc.represent h
  simp only [observe_mass]
  rw [(len B).iso (F.bipIso x y), Length.bip]

/-- As the parameter `x` varies, the law is additive. -/
theorem sum_param (h : Realizable L) (H : BiAF B D C) (x y : B) :
    L.pull (H.left (bip x y)) = L.pull (H.left x) + L.pull (H.left y) := by
  funext t
  obtain ⟨K, _, _, _, _, j, F, _, rfl⟩ := Calc.represent h
  let p := t.left
  let q := t.right.map j.toAF
  let P := H.post F
  let functor (Z : D) (b : K) := (P.right Z).seq (tRight b)
  let M : AT (functor p.src q.src) (functor p.tgt q.tgt) :=
    { app := fun x => Fmt.pair (tensorBi K) (p.map (P.left x)) q
      natural := by
        intro x y f
        let i := P.leftAT f
        have hi : Fmt.Intertwine (p.map (P.left x)) (p.map (P.left y))
            (i.app p.src) (i.app p.tgt) :=
          fun _ => i.natural _
        exact (hi.pair (tensorBi K) (.refl q)).symm }
  change (len K).rk (M.app (bip x y)) = (len K).rk (M.app x) + (len K).rk (M.app y)
  exact ((len K).respectsSplit.sq _ _ (M.app_bip x y)).trans ((len K).rk_map ..)

end Realizable

namespace BalancedAt

theorem bip {x y : C} (hx : BalancedAt S L x) (hy : BalancedAt S L y)
    (h : Realizable L) : BalancedAt S L (bip x y) := by
  rw [BalancedAt, h.sum_param, hx, hy, h.mass_bip]
  exact funext fun t => (add_mul _ _ _).symm

theorem iso {x y : C} (hx : BalancedAt S L x) (e : IsoA x y) (h : Realizable L) :
    BalancedAt S L y := by
  let d : AI (S.left x) (S.left y) :=
    ⟨fun a => S.iso e (.refl a), fun g => (S.leftAT e.hom).natural g⟩
  rwa [BalancedAt, ← h.pull_iso d, ← h.mass_iso e]

theorem modFun (h : Realizable L) {T : ActionA D A} (F : ModFun T S) {x : D}
    (hx : BalancedAt T (L.pull F) x) : BalancedAt S L (F x) := by
  let d : AI (S.left (F x)) ((T.left x).seq F.toAF) :=
    ⟨F.move x, fun g => by simpa only [AF.map_aid] using! F.natural (aid x) g⟩
  rw [BalancedAt, TLaw.pull_mass] at hx
  exact (h.pull_iso d).trans hx

end BalancedAt

end OAI.NumberTheory.Langlands.Law


namespace OAI.NumberTheory.Langlands.Law

class Conic : Prop where
  plus {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {L M : TLaw C A} : Realizable L → Realizable M → Realizable (L+M)
  mul {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] {L : TLaw C A} : Realizable L → ∀ {r : ℝ}, 0 ≤ r → Realizable (r • L)

variable {A C D : Ac.{0}}

theorem continuous_pull (F : AF C D) :
    Continuous (fun L : TLaw D A => L.pull F) :=
  continuous_pi fun _ => continuous_apply _

variable [Tensor A]

theorem continuous_rk {x y : C} (f : Mor x y) :
    Continuous (fun L : TLaw C A => L.rk f) :=
  continuous_apply _

theorem continuous_mass (x : C) :
    Continuous (fun L : TLaw C A => L.mass x) :=
  continuous_rk _

/-- Any closed set of realizable laws with each mass bounded is compact. -/
theorem laws_compact [Abel A] [Measured A] [TensorMeasured A] [Calc]
    {s : Set (TLaw C A)} (hc : IsClosed s) (h : ∀ L ∈ s, Realizable L)
    (hb : ∀ x, ∃ m, ∀ L ∈ s, TLaw.mass L x ≤ m) :
    IsCompact s := by
  choose m hm using hb
  let hi (t : Test C A) := m t.left.src * len A t.right.src
  apply (show IsCompact (Set.Icc (0 : TLaw C A) hi) from isCompact_Icc).of_isClosed_subset hc
  exact fun L hL => ⟨(h L hL).nonneg, fun t =>
    ((h L hL).le_src t).trans (mul_le_mul_of_nonneg_right (hm _ L hL) ((len A).nonneg _))⟩

end OAI.NumberTheory.Langlands.Law

