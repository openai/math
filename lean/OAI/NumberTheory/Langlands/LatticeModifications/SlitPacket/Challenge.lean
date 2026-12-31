module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Slit challenge

For interpreting positive evaluations, including independence of splitting.

Use `Halo.Answers` at a wide lamp, via placement of
slit cuts. Then challenge even with a tape at the slit
(i.e., with damage tested at the slit). This still represents
the wage, thus discrepancy vanishes at the slit between readings.
Also in the case of catalyst, discrepancy vanishes at the slit
(in the catalyst currency).

* `challenge`
* `Represents.discrepancy`
* `battery_challenge`
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Filter PIT WhFull.FairCut WhFull.Halo
open scoped Ac Topology

variable {I : Type} {c : ℝ}

section
variable {M : Machine I} {a b : Batch M.N} {q p : Lamps M}
    (w : ∀ i, Placement c (q i) (p i))
    {U : UFrame I}

include w

private theorem harmless_tape {u} (hu : ∀ i, 0 ≤ u i) (f : Tape M a b) :
    HarmlessIn U u q (f.map q) ↔ HarmlessIn U u p (f.map p) :=
  harmless_iff _ w hu (fun i => M.fire i (f.val i))

private theorem neutral {s : Station I} (f : Tape M a b) :
    f.Neutral s q ↔ f.Neutral s p :=
  (harmless_unit _ _).symm.trans
    ((harmless_tape w (fun _ => zero_le_one) f).trans (harmless_unit _ _))

variable {E : Battery M}

private theorem normalized (f : Tape M (amp E a) (amp E b)) :
    Normalized U q E f ↔ Normalized U p E f :=
  and_congr_right' (harmless_tape w (fun i => (M.bench i).rank_nonneg _) f)

private theorem tiny {X : ∀ i, M.N i} (L H : ∀ i, (q i).Cut (X i))
    (t : Tiny U p E (fun i => ((w i).cut (L i)).defect ((w i).cut (H i)))) :
    Tiny U q E (fun i => (L i).defect (H i)) := by
  have g := Tendsto.const_mul c t
  rw [mul_zero] at g
  exact g.congr fun i => by rw [(w i).defect, mul_div_assoc]

variable {Q : Plate q} {P : Plate p}
    (cuts : ∀ i j, (w i).cut (Q.cut i (a.words i j)) = P.cut i (a.words i j))

include cuts

set_option backward.isDefEq.respectTransparency.types false in
private theorem pay (i : I) :
    (w i).cut ((payin q a i).push (plan q a i Q)) =
      (payin p a i).push (plan p a i P) := by
  have h := (w i).deliver (X := fun j => M.V i (a.words i j) ⊗ₒ a.termAux i j)
    (fun j => (M.bench i).F.map (M.orient i ((a i).term j) ≫ₐ M.into i (a i) j))
    (fun j => (q i).wr (Q.cut i (a.words i j)) (a.termAux i j))
  simp only [Bench.Eye.map_passive, AF.map_seq, Bench.Eye.map_seq, (w i).wr, cuts] at h
  exact h

private theorem redeemed (f : Tape M a b) (i : I) :
    (w i).cut ((redeem q i f).push (plan q a i Q)) =
      (redeem p i f).push (plan p a i P) := by
  unfold redeem Tape.map
  rw [Mor.seq_push, Mor.seq_push, (w i).push, pay w cuts]

private theorem collected (f : Tape M (amp E a) (amp E b)) (i : I) :
    (w i).cut ((collect q E f i).push (plan q _ i Q)) =
      (collect p E f i).push (plan p _ i P) := by
  unfold collect
  rw [Mor.seq_push, Mor.seq_push, ← redeemed w (a := amp E a) cuts f]
  exact (w i).passive (wireAmp E b i).inv _

end

open Supply Emission Oriel

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {a b : Batch (x.machine m).N} {F : Face} {q : Lamps (x.machine m)}
    {w : ∀ i, Placement c (q i) (x.lamp m i)}
    {ok : Ok U m b} {wage : Sb (vault U m ok)} {ξ η : ∀ i, Sb (glow q b i)}

/-- Vanishing slit discrepancy between representatives of the same wage.
(One direction of defect; apply also exchanging.) -/
theorem Represents.discrepancy
    (h : Represents w ok ξ wage) (k : Represents w ok η wage) :
    Tendsto (fun i => len _ ((ξ i).defect (η i))) U.f (𝓝 0) := by
  have t := ((step x U).sub_le_iff ..).mp (h.le.trans k.ge)
  have r := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_mul c
  rw [ENNReal.toReal_zero, mul_zero] at r
  refine r.congr fun i => ?_
  rw [Function.comp_apply, ← (w i).narrow, (w i).defect, (w i).wide,
    Length.eGap, Length.rk, Mor.range_seq, Sb.range_incl]
  exact congrArg _ (ENNReal.toReal_ofReal (Length.nonneg ..))

variable {P : Plate (x.lamp m)}
    (w) (Q : Plate q)
    (cuts : ∀ i j, (w i).cut (Q.cut i (a.words i j)) = P.cut i (a.words i j))
    (ans : Answers F ok P a wage)

include cuts ans

/-- Challenging at the slit gives the same wage. -/
theorem challenge
    (f : Tape (x.machine m) a b) (n : f.Neutral (m.station U F) q) :
    Represents w ok (fun i => (redeem q i f).push (plan _ a i Q)) wage := by
  have h := ans.honors f ((neutral w f).mp n)
  rw [Represents, funext (redeemed w cuts f)]
  exact ((step x U).sub_push ..).trans h.intact

/-- Challenge comparison at the slit in battery units. -/
theorem battery_challenge
    (E : Battery (x.machine m)) (f : Tape (x.machine m) (amp E a) (amp E b))
    (n : Normalized U q E f)
    (rep : Represents w ok ξ wage) :
    Coincide U q E
      (fun i => (collect q E f i).push (plan _ _ i Q))
      (fun i => (q i).wr (ξ i) (E i)) := by
  have h := (ans.ratifies E f ((normalized w f).mp n)).intact _ rep
  constructor
  · refine tiny w _ _ ?_
    simp only [collected w cuts f, (w _).wr]
    exact h.1
  · refine tiny w _ _ ?_
    simp only [collected w cuts f, (w _).wr]
    exact h.2

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket
