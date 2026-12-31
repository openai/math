module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord.Diagonal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Normalize a joint test

Scale the auxiliary ranks by a common constant to make the total limiting
rank one. Diagonal resolutions work, and are syntactically allowed,
in both directions.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord

open _root_.CategoryTheory Emission PIT Supply FullTest

variable {I : Type}

open Filter Topology

private theorem normalize {M : Machine I} {U : UFrame I} {r : Region M}
    (bank : BankZone U r)
    (p : Batch M.N) {s : ℝ} (hs : 0 < s)
    (t : Tendsto (weight M p) U.f (𝓝 s)) :
    ∃ x, rank M U (withAux p x) = 1 ∧
      (∃ c, ∀ᶠ i in U.f, weight M (withAux p x) i ≤ c) ∧
      Resolution U r p (withAux p x) ∧ Resolution U r (withAux p x) p := by
  let a i k := ((p i).term k).aux
  let w i k := (M.bench i).rank (a i k)
  choose x hx using fun i k =>
    (M.bench i).has_rank (s⁻¹ * w i k)
      (mul_nonneg (inv_nonneg.mpr hs.le) ((M.bench i).rank_nonneg _))
  have wt : weight M (withAux p x) = fun i => s⁻¹ * weight M p i := by
    funext i
    unfold weight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => hx i k)
  have one : Tendsto (weight M (withAux p x)) U.f (𝓝 1) := by
    rw [wt]
    exact inv_mul_cancel₀ hs.ne' ▸ t.const_mul s⁻¹
  refine ⟨x, one.limUnder_eq, ⟨2, one.eventually (ge_mem_nhds one_lt_two)⟩,
    diagonal bank p a x ⌈s⌉₊ ?_, diagonal bank p x a ⌈s⁻¹⌉₊ ?_⟩
  · intro i k
    calc
      _ = s * (M.bench i).rank (x i k) := by rw [hx, mul_inv_cancel_left₀ hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) ((M.bench i).rank_nonneg _)
  · intro i k
    rw [hx]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) ((M.bench i).rank_nonneg _)

/-- Matrix resolutions give actual resolutions in the quotient Hom groups. -/
private theorem in_quotient {D ι : Type} [AddCommGroup D] {M : Machine I} {U : UFrame I}
    (l : Program M U D ι) (p q : l.Packet) {n : ℕ}
    (a : Fin n → MX M p.val.box q.val.box) (b : Fin n → MX M q.val.box p.val.box)
    (ha : ∀ i, l.Go false p.val q.val (a i)) (hb : ∀ i, l.Go false q.val p.val (b i))
    (hs : (∑ i, (a i).seq (b i)).Same U (MX.id _ _)) :
    (∑ i, l.arrow p q (a i) ≫ l.arrow q p (b i)) = 𝟙 p := by
  calc
    _ = ∑ i, l.arrow p p ((a i).seq (b i)) :=
      Finset.sum_congr rfl (fun i _ => l.arrow_comp (ha i) (hb i))
    _ = _ := by
      rw [← map_sum]
      exact l.arrow_congr p p hs

variable {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {π : (I → Tokens) → Prop}
variable {j : P.seed.Obj} {p q : Joint P π}

/-- A matrix allowed in both testers. -/
private def AllowedHere (p q : Joint P π) (f : MX P.M p.sheet.box q.sheet.box) : Prop :=
  P.bill.edict.program.Go false p.sheet q.sheet f ∧ (stock P π).book.Go false p.sheet q.sheet f

/-- On a common matrix representative, the two systems read the same raw arrow
(when live). Needed because the system's own chosen representative
needn't be the given one. -/
private theorem common_map (c : P.bill.Cast) (hp : p.live j) (hq : q.live j)
    {f} (h : AllowedHere p q f) :
    P.roll.map j (P.bill.edict.program.arrow p.left q.left f) =
      (roll P π).map j ((stock P π).book.arrow p.right q.right f) :=
  (c.map (P.key j) (p := p.left) (q := q.left) h.1 hp hq).trans
    (Stock.arrow_of (p := p.right) (q := q.right) h.2 (P.bill.context (P.key j)).sheet).symm

private theorem allowed_static (tag : p.sheet.tag = q.sheet.tag)
    {f : MX P.M p.sheet.box q.sheet.box}
    (h : f.Uses P.U P.bill.edict.region ∧ f.Static P.U) :
    AllowedHere p q f :=
  ⟨.invited ⟨.static tag h.2, h.1, .of_forall fun _ _ _ _ => trivial⟩,
   .invited ⟨by rw [tag], h.1, by simp⟩⟩

/-- Use the same matrix resolution in both testers. -/
private theorem resolves_of_static (cast : P.bill.Cast)
    (hp : p.live j) (hq : q.live j)
    (tag : p.sheet.tag = q.sheet.tag)
    (h : Resolution P.U P.bill.edict.region p.sheet.box q.sheet.box) :
    Resolves j p q := by
  obtain ⟨_, a, b, ha, hb, total⟩ := h
  have ga i := allowed_static (p := p) (q := q) tag (ha i)
  have gb i := allowed_static (p := q) (q := p) tag.symm (hb i)
  exact ⟨_, _, _, _, _,
    in_quotient P.bill.edict.program p.left q.left a b
      (fun i => (ga i).1) (fun i => (gb i).1) total,
    in_quotient (stock P π).book p.right q.right a b
      (fun i => (ga i).2) (fun i => (gb i).2) total,
    fun i => common_map cast hp hq (ga i), fun i => common_map cast hq hp (gb i)⟩

public theorem rank_bridge (bank : BankZone P.U P.bill.edict.region)
    (cast : P.bill.Cast) : RankBridge P π := by
  intro p hp j live
  have d : P.bill.edict.loom.OK p.sheet := p.domestic
  have o := p.official
  obtain ⟨x, one, bounded, forth, back⟩ :=
    normalize bank p.sheet.box hp d.toParcel.tends
  -- All syntax conditions except boundedness are unchanged.
  let q : Joint P π := {
    sheet := ⟨withAux p.sheet.box x, p.sheet.tag⟩
    domestic := ⟨⟨⟨d.approaches, d.allowed, d.term⟩, d.usage, bounded⟩, d.admits⟩
    official := ⟨⟨⟨o.approaches, o.allowed, o.term⟩, o.usage, bounded⟩, o.policy⟩
  }
  have live' : q.live j := live
  exact ⟨q, one, live', resolves_of_static cast live live' rfl forth,
    resolves_of_static cast live' live rfl back⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord
