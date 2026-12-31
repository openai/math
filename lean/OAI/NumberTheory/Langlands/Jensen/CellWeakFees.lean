module

public import OAI.NumberTheory.Langlands.Jensen.CellWeakOn
public import OAI.NumberTheory.Langlands.Jensen.CellFees
import OAI.NumberTheory.Langlands.CellRdist

/-! Comparison with fees in d₁ closure. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open CategoryTheory.Langlands

open Rack BLine Filter Set Topology LForm
open scoped Ac

universe u v
variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [FBComplement C] [LMS.CompletionTheory.{u}]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A : Row (FB C)}
  {g : Gens (FB.system C) K} {i : Side}
  {x w : K → Cell L} {y : K → Cell M}

variable {d d' : K → ℝ}

lemma CellPaidOn.mono (hx : CellPaidOn U g x d) (h : V ⊆ U) :
    CellPaidOn V g x d :=
  ⟨hx.reg.mono h, hx.fee.mono h, fun hb => hx.paid (hb.trans h)⟩

noncomputable def feeCost {X : Type*} [Lattice X] [Ranked X] (x y : X × ℝ) :=
  rdist x.1 y.1 + |x.2 - y.2|

def CellWeakPaidOn (U : Set (BLine K)) (g : Gens (FB.system C) K)
    (x : K → Cell L) (d : K → ℝ) : Prop :=
  BoxClosure feeCost U
    (fun V v => CellPaidOn V g (fun z => (v z).1) (fun z => (v z).2))
    (fun z => (x z, d z))

lemma CellWeakOn.paid (hx : CellWeakOn U g .pos x) :
    CellWeakPaidOn U g x (fun _ => 0) :=
  hx.map (fun _ s => (s, 0)) (fun _ _ hu => hu.paid) (by simp [feeCost])

namespace CellWeakPaidOn

open Geometry.Langlands

lemma mono (hx : CellWeakPaidOn U g x d) (h : V ⊆ U) :
    CellWeakPaidOn V g x d :=
  BoxClosure.mono hx h


lemma shift [IsAlgClosed K] (hx : CellWeakPaidOn U g x d) {f} (hf : HarmOn U f) :
    CellWeakPaidOn U g (fun z => BT.shift (x z) (f z)) d :=
  hx.map (fun z s => (BT.shift s.1 (f z), s.2))
    (fun h _ hu => hu.shift (hf.mono h)) (by simp [feeCost])

lemma reframe (hx : CellWeakPaidOn U g x d) (e : IsoA P Q) :
    CellWeakPaidOn U g (fun z => Cell.reframe e (x z)) d :=
  hx.map (fun _ s => (Cell.reframe e s.1, s.2)) (fun _ _ hu => hu.reframe e) (by simp [feeCost])

lemma rebase (hx : CellWeakPaidOn U g x d) {N : LForm P}
    (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellWeakPaidOn U g (fun z => EBT.Cell.rebase s (x z)) d :=
  hx.map (fun _ t => (EBT.Cell.rebase s t.1, t.2)) (fun _ _ hu => hu.rebase s) (by simp [feeCost])

lemma project (hx : CellWeakPaidOn U g x d) {f : Mor P Q} (hf : f.Epic) :
    CellWeakPaidOn U g (fun z => Cell.project hf (x z)) d :=
  hx.map (fun _ s => (Cell.project hf s.1, s.2))
    (fun _ _ hu => hu.project hf)
    (fun _ _ _ => add_le_add (Cell.rdist_project ..) le_rfl)

omit [GenericKit] [LMS.CompletionTheory] in
private lemma abs_add_sub_le (a b c d : ℝ) :
    |a + b - (c + d)| ≤ |a - c| + |b - d| := by
  rw [add_sub_add_comm]
  exact abs_add_le ..


lemma sum (hx : CellWeakPaidOn U g x d) (hy : CellWeakPaidOn U g y d') :
    CellWeakPaidOn U g (fun z => Cell.sum (x z) (y z)) (fun z => d z + d' z) :=
  hx.map₂ hy (fun s t => (Cell.sum s.1 t.1, s.2 + t.2))
    (fun _ _ _ hu hv => hu.sum hv)
    (fun _ _ _ _ => (add_le_add (Cell.rdist_sum ..).le (abs_add_sub_le ..)).trans_eq
      (add_add_add_comm ..))

lemma sup (hx : CellWeakPaidOn U g x d) (hw : CellWeakPaidOn U g w d') :
    CellWeakPaidOn U g (fun z => x z ⊔ w z) (fun z => d z + d' z) :=
  hx.map₂ hw (fun s t => (s.1 ⊔ t.1, s.2 + t.2))
    (fun _ _ _ hu hv => hu.sup hv)
    (fun _ _ _ _ => (add_le_add (BoxClosure.rdist_sup_le ..) (abs_add_sub_le ..)).trans_eq
      (add_add_add_comm ..))

lemma restrict (hx : CellWeakPaidOn U g x d) {f : Mor Q P} {k : Mor P R} (s : ShortExactA f k) :
    CellWeakPaidOn U g (fun z => Cell.restrict s.monic (x z))
      (fun z => d z + rk (Cell.project s.epic (x z))) :=
  hx.map (fun _ t => (Cell.restrict s.monic t.1, t.2 + rk (Cell.project s.epic t.1)))
    (fun _ _ hu => hu.restrict s)
    (fun _ t t' => by
      simp only [feeCost]
      refine (add_le_add le_rfl (abs_add_sub_le ..)).trans ?_
      linarith only [Cell.rdist_restrict_project s t.1 t'.1,
        abs_rk_sub_le_rdist (Cell.project s.epic t.1) (Cell.project s.epic t'.1)])


lemma inf (hx : CellWeakPaidOn U g x d) (hw : CellWeakPaidOn U g w d') :
    CellWeakPaidOn U g (fun z => x z ⊓ w z) (fun z => d z + d' z + rk (x z ⊔ w z)) :=
  hx.map₂ hw (fun s t => (s.1 ⊓ t.1, s.2 + t.2 + rk (s.1 ⊔ t.1)))
    (fun _ _ _ hu hv => hu.inf hv)
    (fun s s' t t' => by
      simp only [feeCost]
      refine (add_le_add le_rfl (abs_add_sub_le ..)).trans ?_
      linarith only [rdist_sup_add_rdist_inf s.1 t.1 s'.1 t'.1,
        abs_rk_sub_le_rdist (s.1 ⊔ t.1) (s'.1 ⊔ t'.1),
        abs_add_sub_le s.2 t.2 s'.2 t'.2])

variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{u,v}]

lemma wpsh (hx : CellWeakPaidOn U g x d) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => rk (x z) + d z) :=
  BoxClosure.wpsh hU <| hx.map (fun _ s => rk s.1 + s.2)
    (fun h _ hu => (hu.mono interior_subset).wpsh isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ _ _ => (abs_add_sub_le ..).trans (add_le_add (abs_rk_sub_le_rdist ..) le_rfl))


lemma wpsh_fee (hx : CellWeakPaidOn U g x d) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U d :=
  BoxClosure.wpsh hU <| hx.map (fun _ => Prod.snd)
    (fun h _ hu => (hu.mono interior_subset).wpsh_fee isOpen_interior
      (hg.mono (interior_subset.trans h)))
    (fun _ _ _ => le_add_of_nonneg_left (rdist_nonneg ..))

end CellWeakPaidOn
end OAI.NumberTheory.Langlands.Jensen
