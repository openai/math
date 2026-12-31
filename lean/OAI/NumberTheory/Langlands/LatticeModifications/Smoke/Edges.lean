module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Trace

/-! Annual simulations through the spectator action -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A
local notation "S" => e.z.act
local notation "Δ" => U.rankedDiagT f.H

variable {X Y Z : (U.ranked (fun _ => f.W.C)).cat}

variable {e}

private lemma slot (w : Window e X) (a) :
    (w.add a).slot.hom = (S).map w.slot.hom (aid a) ≫ₐ (e.q.zip ..).hom := rfl

lemma Trace.act {w : Window e X} {v : Window e Y} {g r} (t : Trace w v g r)
    {a b} (q : PYear a b) :
    Trace (w.add a) (v.add b) ((S).map g ((P).map a b q)) (fun i => r i ⊗ₐ q i) := by
  unfold Trace at *
  have u : (P).map (w.add a).x (v.add b).x (fun i => r i ⊗ₐ q i) =
      (P).map _ _ r ⊗ₐ (P).map _ _ q := (P).map_tensor ..
  erw [u,slot,slot,Mor.seq_assoc,← e.q.zip_natural,
    ← raₐ% (S).map_seq,← raₐ% (S).map_seq,t,Mor.seq_aid,Mor.aid_seq]

variable (w : Window e X)

lemma trace_unit :
    Trace (w.add (tUnit _)) w ((S).unit X).hom (fun i => (tRUnit (w.x.rep i)).hom) := by
  erw [Trace, slot]
  change _ = _ ≫ₐ (F).map (tRUnit w.x).hom
  rw [Mor.seq_assoc,e.q.zip_unit,(S).unit_nat]

lemma trace_assoc (a b) :
    Trace ((w.add a).add b) (w.add (a ⊗ₒ b)) ((S).assoc X a b).hom
      (fun i => (tAssoc (w.x.rep i) (a.rep i) (b.rep i)).hom) := by
  erw [Trace,slot,slot,slot]
  change _ = _ ≫ₐ (F).map (tAssoc w.x a b).hom
  erw [← Mor.aid_seq (aid b),(S).map_seq,Mor.seq_assoc,Mor.seq_assoc,e.q.zip_assoc,
    raₐ% (S).assoc_nat]
  simp
  rfl

abbrev Window.external (x : f.H) : Window e (outside e X x) := w.add (Δ x)

lemma Trace.coeff {w : Window e X} {v : Window e Y} {g r} (t : Trace w v g r)
    {a b : f.H} (q : Mor a b) :
    Trace (w.external a) (v.external b) ((outside e).map g q) (fun i => r i ⊗ₐ q) :=
  t.act (a := Δ a) (b := Δ b) (fun _ => q)

lemma trace_coeff_unit :
    Trace (w.external (tUnit _)) w ((outside e).unit X).hom
      (fun i => (tRUnit (w.x.rep i)).hom) := by
  have : ((outside e).unit X).hom = ((S).unit X).hom := by
    change (S).map (aid X) (aid (tUnit _)) ≫ₐ _ = _
    simp
  rw [this]
  exact trace_unit w

lemma trace_coeff_assoc (a b : f.H) :
    Trace ((w.external a).external b) (w.external (a ⊗ₒ b))
      ((outside e).assoc X a b).hom (fun i => (tAssoc (w.x.rep i) a b).hom) := by
  have : ((outside e).assoc X a b).hom = ((S).assoc X (Δ a) (Δ b)).hom := by
    change _ ≫ₐ (S).map (aid X) (aid (Δ a ⊗ₒ Δ b)) = _
    simp
  rw [this]
  exact trace_assoc w _ _

lemma Trace.inv {w : Window e X} {v : Window e Y} {g : IsoA X Y}
    {r : ∀ i, IsoA (w.x.rep i) (v.x.rep i)}
    (t : Trace w v g.hom (fun i => (r i).hom)) :
    Trace v w g.inv (fun i => (r i).inv) := by
  unfold Trace at *
  apply g.hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq,raₐ% t,← AF.map_seq,← (P).map_seq]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
