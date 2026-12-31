module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cablecut

/-!
# Packet delivery

Lemmas for interpreting positive evaluations.
Compatibility of cut placement with packet pricing, on plates respecting
placement at the roots actually used. More generally, compatibility when
delivering a biproduct of cuts on different wires via active arrows into
one common wire; and this delivery map is again active (via the canonical
biproduct iso).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket

open Supply PIT
open scoped Ac

variable {B : Bench} {I : Type}

/-- Placing cuts from a narrow lamp to a wider one. Compatibility
with packet operations. Quantitative bounds, using full length for cost;
for cloud slit d in e the constant c is e/d. -/
structure Placement (c : ℝ) (q p : Lamp B) where
  cut {X} : q.Cut X → p.Cut X
  scalar : Scalar p.C
  whole (X) : cut (⊤ : q.Cut X) = (scalar.app _).push ⊤
  compat : p.Compatible scalar
  full : p.Full → q.Full

  push {X Y} (f : B.Arr X Y) (U : q.Cut X) :
    cut ((q.eye.map f).push U) = (p.eye.map f).push (cut U)
  wr {X} (U : q.Cut X) (Y) : cut (q.wr U Y) = p.wr (cut U) Y
  join {X} {J : Type} [Fintype J] (U : J → q.Cut X) :
    cut (Finset.univ.sup U) = Finset.univ.sup fun j => cut (U j)

  narrow (X) : q.ν X = len _ X
  wide (X) : p.ν X = len _ X
  defect {X} (U V : q.Cut X) :
    q.ν (U.defect V) = c * p.ν ((cut U).defect (cut V))
  kernel {X Y} (f : B.Arr X Y) :
    let x := q.ν (q.eye.map f).ker.obj
    let y := p.ν (p.eye.map f).ker.obj
    y ≤ x ∧ x ≤ c * y
  cokernel {X Y} (f : B.Arr X Y) :
    let x := q.ν (q.eye.map f).range.quot
    let y := p.ν (p.eye.map f).range.quot
    y ≤ x ∧ x ≤ c * y

/-- A plate placed in wider lamps. -/
@[expose] noncomputable def placedPlate {c} {M : Machine I} {q p : Lamps M}
    (w : ∀ i, Placement c (q i) (p i)) (Q : Plate q) : Plate p :=
  fun i A => (w i).cut (Q.cut i A)

variable {c : ℝ}

theorem Placement.passive {q p : Lamp B} (h : Placement c q p)
    {X Y : B.N} (f : Mor X Y) (U : q.Cut X) :
    h.cut ((q.eval.map f).push U) = (p.eval.map f).push (h.cut U) :=
  h.push (B.F.map f) U

/-- Placement commutes with receipt valuation, year by year. No credential
requirements on packets or receipts. -/
theorem Placement.claim
    {M : Machine I} {q p : Lamps M} {a : Batch M.N}
    (Q : Plate q) (P : Plate p) (r : Receipts M a) (i : I)
    (h : Placement c (q i) (p i))
    (cuts : ∀ j, h.cut (Q.cut i (r i j).root) = P.cut i (r i j).root) :
    h.cut (Q.claim r i) = P.claim r i := by
  unfold Plate.claim Plate.packet
  rw [h.join]
  refine Finset.sup_congr rfl (fun j _ => ?_)
  unfold Plate.atom Plate.signed
  rw [h.passive, h.passive, h.wr, h.push, cuts]

variable [Fintype I]

private theorem delivered {C : Ac.{0}} [Abel C] {X : I → C} {Y : C}
    (g : ∀ i, Mor (X i) Y) (U : ∀ i, Sb (X i)) :
    (bipro.desc g).push ((Cable.bp X).cut U) =
      Finset.univ.sup fun i => (g i).push (U i) := by
  refine eq_of_forall_ge_iff fun S => ?_
  rw [Cable.push_cut_le, Finset.sup_le_iff]
  simp only [Cable.bp, bipro.incl_desc, Finset.mem_univ, forall_true_left]

variable {X : I → B.N} {Y : B.N}

/-- Placement commutes with delivery via active columns. -/
theorem Placement.deliver {q p : Lamp B} (h : Placement c q p)
    (f : ∀ i, B.Arr (X i) Y) (U : ∀ i, q.Cut (X i)) :
    h.cut ((bipro.desc (fun i => q.eye.map (f i))).push ((Cable.bp _).cut U)) =
      (bipro.desc (fun i => p.eye.map (f i))).push ((Cable.bp _).cut (fun i => h.cut (U i))) := by
  rw [delivered, delivered, h.join]
  exact Finset.sup_congr rfl fun i _ => h.push (f i) (U i)

/-- Delivery via active columns is active after identifying the BP on the
source. Thus e.g. damage comparisons across lamps on active arrows apply
equally to these deliveries. -/
theorem active_delivery (f : ∀ i, B.Arr (X i) Y) :
    ∃ g : B.Arr (bipro X) Y, ∀ p : Lamp B,
      (p.eval.biproIso X).inv ≫ₐ p.eye.map g =
        bipro.desc (fun i => p.eye.map (f i)) := by
  let g : B.Arr (bipro X) Y := (B.F.biproIso X).hom ≫ₐ bipro.desc f
  refine ⟨g, fun p => bipro.ext_out fun i => ?_⟩
  rw [AF.incl_biproIso_inv_seq, bipro.incl_desc]
  change p.eye.map (B.F.map _) ≫ₐ _ = _
  rw [← Bench.Eye.map_seq]
  unfold g
  rw [AF.incl_biproIso_hom_seq, bipro.incl_desc]

end OAI.NumberTheory.Langlands.LatticeModifications.SlitPacket
