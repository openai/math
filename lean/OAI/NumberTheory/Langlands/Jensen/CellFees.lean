module

public import OAI.NumberTheory.Langlands.Jensen.CellMarks
public import OAI.NumberTheory.Langlands.Rack.CellPaid

/-!
# Comparisons with fees on curves

Paper 1 Lemma calculus:fees in scalar models. Use with
the signed family operations for positive expressions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

namespace Jensen
open Rack BLine

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U V : Set (BLine K)} {g : Gens (FB.system C) K}
  {x x' : K → Cell L} {y : K → Cell M}
  {u : K → FB.system C A} {i : Side}
  {d d' : K → ℝ}

/-- Regular, paying with fee `d`. -/
structure CellPaidOn (U : Set (BLine K)) (g : Gens (FB.system C) K)
    (x : K → Cell L) (d : K → ℝ) : Prop where
  reg : RegOn U x
  fee : RegOn U d
  paid {b : Box K} : b.set ⊆ U → ∀ T : b.Test,
    CellPaid T.test (sample g b) (fun t => x t) (T.source (fun t => d t) - d T.center)

lemma CellSignedOn.paid (hx : CellSignedOn U g .pos x) :
    CellPaidOn U g x (fun _ => 0) :=
  ⟨hx.reg, .const 0, fun hb T => by simpa using (hx.signed hb T).paid⟩

namespace CellPaidOn

open Geometry.Langlands

lemma shift [IsAlgClosed K] (hx : CellPaidOn U g x d) {f} (hf : HarmOn U f) :
    CellPaidOn U g (fun z => BT.shift (x z) (f z)) d :=
  ⟨hx.reg.shift hf.regOn, hx.fee, fun hb T => (hx.paid hb T).shift (T.mem_of_harm hf hb)⟩

lemma reframe (hx : CellPaidOn U g x d) (e : IsoA P Q) :
    CellPaidOn U g (fun z => Cell.reframe e (x z)) d :=
  ⟨hx.reg.map (Cell.isometry_reframe e).lipschitzWith, hx.fee, fun hb T => (hx.paid hb T).reframe e⟩

lemma rebase (hx : CellPaidOn U g x d) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellPaidOn U g (fun z => EBT.Cell.rebase s (x z)) d :=
  ⟨hx.reg.map (EBT.Cell.isometry_rebase s).lipschitzWith, hx.fee,
    fun hb T => (hx.paid hb T).rebase s⟩

lemma project (hx : CellPaidOn U g x d) {f : Mor P Q} (hf : f.Epic) :
    CellPaidOn U g (fun z => Cell.project hf (x z)) d :=
  ⟨hx.reg.map (Cell.lip_project hf), hx.fee, fun hb T => (hx.paid hb T).project hf⟩

lemma sum (hx : CellPaidOn U g x d) (hy : CellPaidOn U g y d') :
    CellPaidOn U g (fun z => Cell.sum (x z) (y z)) (fun z => d z + d' z) :=
  ⟨(hx.reg.prodMk hy.reg).map Cell.lip_sum, hx.fee.add hy.fee, fun hb T => by
    rw [Mean.add, add_sub_add_comm]
    exact (hx.paid hb T).sum (hy.paid hb T)⟩

lemma sup (hx : CellPaidOn U g x d) (hx' : CellPaidOn U g x' d') :
    CellPaidOn U g (fun z => x z ⊔ x' z) (fun z => d z + d' z) :=
  ⟨hx.reg.sup hx'.reg, hx.fee.add hx'.fee, fun hb T => by
    rw [Mean.add, add_sub_add_comm]
    exact (hx.paid hb T).sup (hx'.paid hb T)⟩

lemma restrict (hx : CellPaidOn U g x d) {f : Mor Q P} {k : Mor P R} (s : ShortExactA f k) :
    CellPaidOn U g (fun z => Cell.restrict s.monic (x z))
      (fun z => d z + rk (Cell.project s.epic (x z))) :=
  ⟨hx.reg.map (Cell.lip_restrict s.monic), hx.fee.add (hx.project s.epic).reg.rank, fun hb T => by
    rw [Mean.add, add_sub_add_comm]
    exact (hx.paid hb T).restrict s⟩

lemma inf (hx : CellPaidOn U g x d) (hx' : CellPaidOn U g x' d') :
    CellPaidOn U g (fun z => x z ⊓ x' z) (fun z => d z + d' z + rk (x z ⊔ x' z)) :=
  ⟨hx.reg.inf hx'.reg, (hx.fee.add hx'.fee).add (hx.reg.sup hx'.reg).rank, fun hb T => by
    rw [Mean.add, add_sub_add_comm, Mean.add, add_sub_add_comm]
    exact (hx.paid hb T).inf (hx'.paid hb T)⟩

variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{u,v}]

lemma wpsh (hx : CellPaidOn U g x d) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => rk (x z) + d z) :=
  (hx.reg.rank.add hx.fee).wpsh hU (fun _ hb T => by
    rw [Mean.add, ← le_sub_iff_add_le, add_sub_assoc]
    exact (hx.paid hb T).rank (hg.joint hb T))

lemma wpsh_fee (hx : CellPaidOn U g x d) (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U d :=
  hx.fee.wpsh hU (fun _ hb T => sub_nonneg.mp ((hx.paid hb T).nonneg (hg.joint hb T)))

end CellPaidOn
end Jensen
end OAI.NumberTheory.Langlands
