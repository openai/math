module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Porous
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WideFeeDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air

/-!
# Ocular width relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Filter
open scoped Ac

namespace PrefixLens

structure Cell {B : Bench} (p q : Lamp B) where
  F : AF p.C q.C
  π (X) : Mor (q.eval X) (F (p.eval X))
  exact : F.Exact


instance {B : Bench} (p q : Lamp B) : Nonempty (Cell p q) := by
  let F : AF p.C q.C :=
    ⟨fun _ => 0, fun _ => aid 0, fun _ => rfl, by simp, by simp [Mor.aid_zero]⟩
  refine ⟨F, fun _ => 0, ?_⟩
  intro _ _ _ _ _ _
  refine ⟨(Mor.IsIso.aid _).monic, ?_, (Mor.IsIso.aid _).epic⟩
  change ExactA (aid (0 : q.C)) (aid _)
  rw [ExactA.iff_range, Mor.ker_aid, Mor.aid_zero, Mor.range_zero]
end PrefixLens

abbrev Lamp.Prefix.cell {B : Bench} {p q : Lamp B} {r K : ℝ} (t : Prefix p q r K) :
    PrefixLens.Cell p q := ⟨t.inc,t.π,t.exact⟩

variable {I : Type} {M : Machine I}

structure PrefixLens (s : Station I) (p q : Lamps M) (r K : ℝ) where
  cell i : PrefixLens.Cell (p i) (q i)
  ae : ∀ᶠ i in s.U.f, ∃ t : Lamp.Prefix (p i) (q i) r K, cell i = t.cell
  nonneg : 0 ≤ r

namespace PrefixLens
variable {s : Station I} {p q : Lamps M} {r K : ℝ} (L : PrefixLens s p q r K)

def porous : Porous s.U (fun i => (p i).film) (fun i => (q i).film) r where
  year i := (L.cell i).F
  exact i := (L.cell i).exact
  bound := by
    refine ⟨K,L.ae.mono ?_⟩
    rintro i ⟨t,e⟩
    rw [e]
    exact t.bound
  scales := by
    filter_upwards [L.ae] with i h
    obtain ⟨t,e⟩ := h
    rw [e]
    exact t.clear
  nonneg := L.nonneg

variable [Serre.Available.{0}]

def reduction (a : Batch M.N) :
    Mor (airObj s q a) (L.porous.relay.af (airObj s p a)) :=
  (air s q).fuse.map (Y := fun i => (L.porous.year i) (glow p a i)) (fun i => (L.cell i).π _)

lemma epic (a) : (L.reduction a).Epic := by
  apply Fog.map_epic
  filter_upwards [L.ae] with i h
  obtain ⟨t,e⟩ := h
  change ((L.cell i).π _).Epic
  rw [e]
  exact t.epic _

lemma natural {a b : Batch M.N} (f : Tape M a b) :
    L.reduction a ≫ₐ L.porous.relay.af.map (f.airMap s p) = f.airMap s q ≫ₐ L.reduction b := by
  unfold Tape.airMap reduction
  rw [L.porous.map]
  erw [← Fuse.map_seq, ← Fuse.map_seq]
  apply Fog.map_congr
  filter_upwards [L.ae] with i h
  obtain ⟨t,e⟩ := h
  change (L.cell i).π _ ≫ₐ (L.cell i).F.map _ = (q i).eye.map _ ≫ₐ (L.cell i).π _
  rw [e]
  exact t.natural _

lemma claim {a} (P : Plate p) (Q : Plate q)
    (h : ∀ᶠ i in s.U.f, ∃ t : Lamp.Prefix (p i) (q i) r K, L.cell i = t.cell ∧
      ∀ A, t.dial.copy t.eq (P.cut i A) = Q.cut i A)
    (b : Receipts M a) :
    (L.reduction a).pull (L.porous.relay.af.sub (P.airClaim s b)) = Q.airClaim s b := by
  unfold Plate.airClaim reduction
  rw [L.porous.cut]
  erw [← Fuse.cut_pull]
  apply Fog.cut_congr
  filter_upwards [h] with i g
  obtain ⟨t,e,w⟩ := g
  change ((L.cell i).π _).pull ((L.cell i).F.sub _) = _
  rw [e]
  exact P.dial_claim Q t.eq w b

end PrefixLens

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
