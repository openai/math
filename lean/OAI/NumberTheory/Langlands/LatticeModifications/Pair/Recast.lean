module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Player
import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.ULPlan.Map

/-!
# In a step, commute columns via commuting scalars

A nested comparison on amplitudes will be known to commute with
scalar arrows, whereas we will have to use columns (playing a key).
Use fresh columns componentwise. This avoids any condition that
data imported from a factor along the diagonal are automatically
fresh for a nested comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

lemma map_sum_keys {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) (X Y : P.cat) {n : ℕ}
    (f : Fin n → ∀ i, Mor (X.rep i) (Y.rep i)) :
    ∑ j, P.map X Y (f j) = P.map X Y (fun i => ∑ j, f j i) := by
  classical
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s h ih =>
    simp only [Finset.sum_insert h, ih, ULPlan.map_add]

namespace Pocket

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} (d : Stored T A) (r : T.Region)

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] in
lemma recut (bank : T.Bank r) {n : ℕ} (v : Pocket d r)
    (f : Fin n → Mor v (unit d r)) (g : Fin n → Mor (unit d r) v)
    (k : Mor (unit d r) v) {X Y : S} (p : Mor (F X) (F Y)) :
    ∃ (s : Fin n → Mor (unit d r) (unit d r)) (b : Fin n → Mor (unit d r) v),
      (∑ j, (f j ≫ₐ g j) = aid v → ∑ j, (s j ≫ₐ b j) = k) ∧
      ∀ j, A.Commute p ((forget d r).map (b j)) := by
  obtain ⟨q,hq,hp⟩ := d.exists_tiny p
  obtain ⟨m,hm⟩ := bank.sdiff hq
  rw [sdiff_eq, le_inf_iff] at hm
  let t {u v : Pocket d r} (a : Mor u v) : Mor u v :=
    ⟨d.move m a.1, (d.supports_move ..).mono hm.1⟩
  refine ⟨fun j => k ≫ₐ t (f j), fun j => t (g j), fun ha => ?_, fun _ => ?_⟩
  · have eq : ∑ j, (t (f j) ≫ₐ t (g j)) = aid v := by
      have e := congrArg ((forget d r).map) ha
      rw [AF.map_sum, AF.map_aid] at e
      apply forget_inj
      rw [AF.map_sum, AF.map_aid]
      change (∑ j, (d.move m (f j).1 ≫ₐ d.move m (g j).1)) = _
      simp_rw [← d.move_seq]
      change (∑ j, d.moveAdd m _ _ ((forget d r).map (f j ≫ₐ g j))) = _
      erw [← map_sum, e]
      exact d.move_aid ..
    simp only [Mor.seq_assoc, ← Mor.seq_sum, eq, Mor.seq_aid]
  · exact hp.commute ((d.supports_move ..).mono hm.2) disjoint_compl_right

variable [Abel E] (P : ULPlan U (fun _ => E))

/-- Repeated wires. -/
structure Track (_d : Stored T A) (_r : T.Region) where
  line : I → S
  ok : P.ok (fun i => F (line i))

variable {d r P}
namespace Track
variable (x y : Track P d r)

abbrev get := P.obj _ x.ok

def play (s : I → Mor (unit d r) (unit d r)) : Mor x.get x.get :=
  P.map _ _ fun i => (spool d r (x.line i)).play (s i)

def Central (p : Mor x.get y.get) : Prop :=
  ∀ s, x.play s ≫ₐ p = p ≫ₐ y.play s

def path (p : ∀ i, Mor (F (x.line i)) (F (y.line i))) : Mor x.get y.get :=
  P.map _ _ p

lemma passive (f : ∀ i, Mor (x.line i) (y.line i)) :
    x.Central y (x.path y (fun i => F.map (f i))) := by
  intro s
  unfold play path
  rw [← P.map_seq, ← P.map_seq]
  exact P.map_congr _ _ fun _ => (play_nat d r _ _).symm

abbrev Ok (v : I → Pocket d r) :=
  P.ok (fun i => F (x.line i ⊗ₒ wire d r (v i)))

variable {v : I → Pocket d r} (hx : x.Ok v) (hy : y.Ok v)

abbrev act := P.obj _ hx

def col (k : ∀ i, Mor (unit d r) (v i)) : Mor x.get (x.act hx) :=
  P.map _ _ fun i => (spool d r (x.line i)).col (k i)

def wr (p : ∀ i, Mor (F (x.line i)) (F (y.line i))) : Mor (x.act hx) (y.act hy) :=
  P.map _ _ fun i => A.wr (p i) (wire d r (v i))

set_option backward.isDefEq.respectTransparency.types false in
lemma col_split (k : ∀ i, Mor (unit d r) (v i)) {n : ℕ}
    (s : I → Fin n → Mor (unit d r) (unit d r))
    (b : ∀ i, Fin n → Mor (unit d r) (v i))
    (h : ∀ᶠ i in U.f, ∑ j, (s i j ≫ₐ b i j) = k i) :
    x.col hx k = ∑ j, (x.play (fun i => s i j) ≫ₐ x.col hx (fun i => b i j)) := by
  unfold col play
  simp only [← P.map_seq, map_sum_keys]
  exact P.map_congr_ae _ _ (h.mono fun i hi => by
    simp_rw [← hi, Player.col_sum, Player.play_col]
    rfl)

theorem central_col (bank : T.Bank r) {n : ℕ}
    (f : ∀ i, Fin n → Mor (v i) (unit d r)) (g : ∀ i, Fin n → Mor (unit d r) (v i))
    (h : ∀ᶠ i in U.f, ∑ j, (f i j ≫ₐ g i j) = aid (v i))
    (p : ∀ i, Mor (F (x.line i)) (F (y.line i)))
    (c : x.Central y (x.path y p))
    (k : ∀ i, Mor (unit d r) (v i)) :
    x.col hx k ≫ₐ x.wr y hx hy p = x.path y p ≫ₐ y.col hy k := by
  choose s b cut fresh using fun i => recut d r bank (v i) (f i) (g i) (k i) (p i)
  rw [x.col_split hx k s b (h.mono cut), y.col_split hy k s b (h.mono cut),
    Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Mor.seq_assoc, ← Mor.seq_assoc (x.path y p), ← c, Mor.seq_assoc]
  refine congrArg (fun a => _ ≫ₐ a) ?_
  unfold col wr path
  erw [← P.map_seq, ← P.map_seq]
  exact P.map_congr _ _ fun i => col_wr d r _ _ (fresh i j)

end Track
end Pocket
end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
# Recast

Coefficient ABI for repeating a spectrum for acceleration.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Pocket Filter

variable [Serre.Available.{0}] {I : Type} (U : UFrame I)
variable (H : Ac.{0}) [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {E : Ac.{0}} [Abel E] [Measured E]

namespace Recast

abbrev plan := U.ranked (fun _ => H)

abbrev world := (plan U H).cat

variable {H} in
abbrev diagonal (v : H) : world U H :=
  (plan U H).obj (fun _ => v) ⟨_,Eventually.of_forall fun _ => le_rfl⟩

variable {H} in
abbrev diagonalMap {X Y : H} (f : Mor X Y) : Mor (diagonal U X) (diagonal U Y) :=
  (plan U H).map _ _ (fun _ => f)

end Recast

open Recast

variable {U H}

/-- The coefficient-category map. -/
structure Recast (F : AF (world U H) E) where
  loc : AF E (world U E)
  ok (v : world U H) : (plan U E).ok (fun i => F (diagonal U (v.rep i)))
  push (v : world U H) :
    IsoA (loc (F v)) ((plan U E).obj _ (ok v))

variable {F : AF (world U H) E} {A : Active F}
variable (z : Recast F) {T : Store.{0}} (d : Stored T A) (r : T.Region)

namespace Recast

abbrev lift (v : world U H) := (plan U E).obj _ (z.ok v)

abbrev source (X : world U H) : Track (plan U E) d r :=
  ⟨_,z.ok X⟩

abbrev target (X : world U H) : Track (plan U E) d r :=
  ⟨fun _ => X, ⟨_, Eventually.of_forall fun _ => le_rfl⟩⟩

abbrev row (v : world U H) (i : I) : Pocket d r := passive d r (diagonal U (v.rep i))

abbrev ok_src (X v : world U H) : (z.source d r X).Ok (row d r v) :=
  z.ok (X ⊗ₒ v)

def Amplifiable (X : world U H) : Prop :=
  ∀ v : world U H, (plan U E).ok (fun i => F (X ⊗ₒ diagonal U (v.rep i)))

abbrev ok_tgt {X : world U H} (h : Amplifiable (F := F) X) (v : world U H) :
    (target d r X).Ok (row d r v) := h v

structure Legal : Prop where
  bank : T.Bank r
  scale : z.loc.Scales 1
  natural (X Y : world U H) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    z.loc.map (F.map ((plan U H).map X Y f)) ≫ₐ (z.push Y).hom =
      (z.push X).hom ≫ₐ (plan U E).map _ (z.lift Y) (fun i => F.map (diagonalMap U (f i)))
  amp : ∀ X, Amplifiable (F := F) X
  full {X Y : world U E} (f : Mor X Y) : ∃ g, (plan U E).map X Y g = f

/-- Keys compatible across repetition, typically issued by raw data. -/
structure Teeth (v : world U H) extends Keys (unit d r) (passive d r v) where
  inRow (i) : Fin n → Mor (row d r v i) (unit d r)
  outRow (i) : Fin n → Mor (unit d r) (row d r v i)
  totalRow : ∀ᶠ i in U.f, ∑ j, (inRow i j ≫ₐ outRow i j) = aid (row d r v i)
  compares (j : Fin n) (X : world U H) :
    z.loc.map ((spool d r X).col (outMap j)) ≫ₐ (z.push (X ⊗ₒ v)).hom =
      (z.push X).hom ≫ₐ (z.source d r X).col (z.ok_src d r X v) (fun i => outRow i j)

variable (s : I → Mor (unit d r) (unit d r))

/-- Scalar action on the pushed wire. -/
def scalar (X : world U H) : Mor (z.loc (F X)) (z.loc (F X)) :=
  (z.push X).hom ≫ₐ (z.source d r X).play s ≫ₐ (z.push X).inv

lemma scalar_push (X : world U H) :
    z.scalar d r s X ≫ₐ (z.push X).hom = (z.push X).hom ≫ₐ (z.source d r X).play s := by
  erw [scalar, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma scalar_nat (h : z.Legal r) {X Y : world U H} (f : Mor X Y) :
    z.loc.map (F.map f) ≫ₐ z.scalar d r s Y =
      z.scalar d r s X ≫ₐ z.loc.map (F.map f) := by
  refine (plan U H).natural (F.seq z.loc) (F.seq z.loc) (z.scalar d r s) ?_ f
  intro X Y g
  apply (z.push Y).hom_isIso.cancel_right.mp
  erw [Mor.seq_assoc, scalar_push, ← Mor.seq_assoc, h.natural, Mor.seq_assoc,
    Mor.seq_assoc (z.scalar _ _ _ _), h.natural,
    ← Mor.seq_assoc (z.scalar _ _ _ _), scalar_push, Mor.seq_assoc]
  refine congrArg (_ ≫ₐ ·) ?_
  symm
  exact Track.passive (z.source d r X) (z.source d r Y) (fun i => diagonalMap U (g i)) s

end Recast
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
