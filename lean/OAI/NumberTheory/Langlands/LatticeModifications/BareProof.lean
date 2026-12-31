module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Exposure
public import OAI.NumberTheory.Langlands.AG.RefocusProof
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Reducing bare representatives to Lantern
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space

open palette

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {w : List (Step n E)}

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]
variable [FlatBasic k] [CycleAPI k] [ChowModelAPI k] [CarrierAPI k] [BranchExcisionAPI k]

omit [ChowCharge k] in
private lemma bank_focus {X Z X' Z' : Space k} {a : Z ⟶ X} {q : Z' ⟶ X'} {u v}
    (c : Colorable a) (sq : IsPullback v q a u) (w : Wrap a) (w' : Wrap q) (x : Op a) :
    (w.focus x).base (EO.change _ (cap_bank c sq Unit)) = w'.focus (x.base sq) := by
  rw [← Wrap.focus_bank w.classifier.branch.bproper.rep w.carries.closed w'.carries.closed
    c sq w w' x]
  suffices ∀ {s : Set (palette q Unit).Pt}, IsClosed s →
      ∀ (e : ptMap (bank c sq Unit) ⁻¹' cap a Unit = s),
      (w.focus x).base (EO.change _ e) =
        SupOp.enlarge e.subset (SupOp.pull _ rfl (w.focus x))
    from this w'.carries.closed _
  rintro _ hs rfl
  exact (Op.post_id _ (Carries.of_closed hs).rep).symm

variable [ChargeAPI k] [WK.StackAPI k]

lemma Wick.charge_pull {L : SlotLevel w} {a : Op (L.spine p k σ)} (d : Wick L a)
    {Y Z : Space k} {q : Z ⟶ Y} {u v} (sq : IsPullback v q (L.spine p k σ) u)
    (w' : Wrap q) :
    charge (locus.incl _) _ (d.pull sq) = w'.focus (a.base sq) := by
  have h := d.wrap.carries.closed
  rw [← bank_focus d.colorable sq d.wrap w', ← d.exact, EO.op_charge h]
  exact (charge_base' (.of_closed h) _ (cap_bank d.colorable sq Unit) _).symm

lemma Wick.charge_unique [WrapAPI k] {w' : List (Step n E)} {L : SlotLevel w} {L' : SlotLevel w'}
    {a : Op (L.spine p k σ)} {a' : Op (L'.spine p k σ)}
    (d : Wick L a) (d' : Wick L' a')
    {Y Z : Space k} {q : Z ⟶ Y} {u v u' v'}
    (sq : IsPullback v q (L.spine p k σ) u) (sq' : IsPullback v' q (L'.spine p k σ) u')
    (h : charge (locus.incl (cap q Unit)) _ (d.pull sq) = charge (locus.incl _) _ (d'.pull sq')) :
    a.base sq = a'.base sq' := by
  obtain ⟨w'⟩ := WrapAPI.wrap (d.wrap.classifier.branch.base sq)
  apply (refocus.equivalence w').2.1.injective
  rw [← d.charge_pull sq w', h, d'.charge_pull sq' w']

namespace Wall.Lightbox

variable {R : Roster} {S : Shape R} {i : R.I}

lemma spark
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChowCharge R.k]
    [FlatBasic R.k] [CycleAPI R.k] [ChowModelAPI R.k] [CarrierAPI R.k]
    [BranchExcisionAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k] [WrapAPI R.k]
    (L : SlotLevel (S.profile i).word) (p : pt R.k ⟶ S.auxiliary)
    (sh : Shows L) (surj : Function.Surjective (EO.charge : _ →ₗ[ℚ] Photo L))
    (a : Op (L.spine R.p R.k R.σ)) :
    Nonempty (Wick L a) := by
  let f (X : Space R.k) := prod.lift (𝟙 X) (toPt _ ≫ p)
  have pr : IsPullback prod.fst (mark L) _ prod.fst := prod.map_fst_pb ..
  have sq : IsPullback (f _) (L.spine R.p R.k R.σ) (mark L) (f _) :=
    .of_right (.id_horiz _) rfl pr
  let m : GD.Map (L.world R.p R.k R.σ) (roomAct L).gd (f _) :=
    (roomAct L).liftMap (GD.refl _) _ rfl (fun _ _ => rfl)
  have eqv : (L.ribbon ..).Equivariant (hanging L) m (f _) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  have b := sh.branch.base sq
  have c := WrapAPI.colorable sh.branch
  let bn := (palette.bank_equivariant c sq eqv Unit).map
  obtain ⟨w⟩ := sh.wrap
  obtain ⟨v⟩ := WrapAPI.wrap b
  obtain ⟨x,hx⟩ := sh.bijective.surjective (w.focus (a.base pr))
  obtain ⟨y,rfl⟩ := surj x
  have h := cap_bank c sq Unit
  refine ⟨WrapAPI.colorable b, v, WK.pullG bn h.subset y, ?_⟩
  rw [← EO.pull_charge sh.closed bn h, EO.op_pull, hx, bank_focus c sq w v, Op.base_base]
  exact congrArg v.focus a.base_id

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
