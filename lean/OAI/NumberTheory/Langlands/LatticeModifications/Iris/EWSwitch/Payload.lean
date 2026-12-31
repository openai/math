module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Scenery
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Changing stamps on a plain one-word payload
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch

open PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I) {p : Lamps M}

open Supply

private def face (M : Machine I) (i) (A : Tokens) : Slip M i where
  root := A
  rest := ∅
  fee := (M.bench i).F.map (M.book i).unit

private theorem face_valid {i} {A : Tokens} (h : A.Plain) : (face M i A).Valid A :=
  ⟨⟨le_rfl,h,rfl,fun _ ht _ _ _ => ht⟩, (sdiff_self ..).symm,
    Or.inr ⟨rfl,(M.bench i).F.map_isIso (grade_valid (M.R i) A).unit_iso⟩⟩

private theorem face_signed (P : Plate p) (i A) :
    P.signed i A (face M i A) = P.cut i A := by
  have v : (M.book i).Valid A := grade_valid (M.R i) A
  have e : (face M i A).map A = aid _ := by
    simp only [Slip.map, face, put, Active.wl_passive, ← AF.map_seq,
      v.runit (A := A) le_rfl, IsoA.inv_hom, AF.map_aid]
  rw [Plate.signed, e]
  change ((p i).eye.view.map (aid _)).push (P.cut i A) = _
  rw [AF.map_aid, Mor.aid_push]

private theorem slipport {i} (hp : (p i).Good)
    (t : Pkt (M.N i) Grade) (j : t.idx) (hj : ∀ k, k = j)
    (A : Tokens) (ha : A.Plain) (X : M.N i) (g : Posture (t.term j) (deg A) X) :
    (∀ k, (face M i A).Valid (PIT.word (t.term k))) ∧
    ∃ a : Mor ((p i).eval (M.V i A ⊗ₒ X)) ((p i).eval (M.wire i t)), a.IsIso ∧ ∀ P : Plate p, a.push (P.wr i A X) =
      P.packet i t (fun _ => face M i A) := by
  constructor
  · intro k
    rw [hj k, word_of g.deg]
    exact face_valid ha
  have hj' : (Finset.univ : Finset t.idx) = {j} :=
    Finset.ext fun k => by rw [hj k]; simp
  have hi : (M.into i t j).IsIso := by
    have off := M.wire_total i t
    rw [hj', Finset.sum_singleton] at off
    exact ⟨_,M.into_off i t j,off⟩
  refine ⟨_,(p i).eval.map_isIso (((g.iso (M.R i)).hom_isIso).seq hi), fun P => ?_⟩
  erw [AF.map_seq, Mor.seq_push, Plate.packet, hj', Finset.sup_singleton,
    P.atom_posture hp.bright g, face_signed]
  rfl

theorem choose_year {V : I → Type*} (d : ∀ i, V i) {r : ∀ i, V i → Prop} {l : Filter I}
    (h : ∀ᶠ i in l, ∃ x, r i x) : ∃ v : ∀ i, V i, ∀ᶠ i in l, r i (v i) := by
  classical
  refine ⟨fun i => if H : ∃ x, r i x then H.choose else d i, h.mono ?_⟩
  intro i hi
  dsimp only
  rw [dite_eq_left hi]
  exact hi.choose_spec

def pack (M : Machine I) (A : I → Tokens) : Batch M.N :=
  .word A (fun i => tUnit (M.N i))

theorem draftable (M : Machine I) {x : Qty} {A : I → Tokens} (hx : s.F.White x)
    (allow : Allowed s.U s.K s.F A) (spare : RoleSpare s.U A)
    (near : Near s (fun i => (A i).width) x)
    (reg : ∀ᶠ i in s.U.f, (A i).Regular) :
    Draftable s x (pack M A) := by
  unfold pack
  exact {
    white := hx
    allowed := by simpa using allow
    spare := by simpa using spare
    width := ⟨_, near, Eventually.of_forall fun i j => by
      dsimp only
      rw [Batch.word_term]
      exact ⟨rfl,rfl⟩⟩
    regular := by simpa using reg
    bound := ⟨1, Eventually.of_forall fun i => by rw [weight_word, Bench.rank_unit]⟩ }

theorem fits_pack {A : I → Tokens} (a : Stamp M)
    (h : s.Before A a.text) : a.Fits s (pack M A) := by
  rw [Stamp.Fits, pack, Batch.use_word]
  exact h

/-- Plain word after stamping. -/
def PlainEnd (A : I → Tokens) (a : Stamp M) (Y : I → Tokens) :=
  ∀ᶠ i in s.U.f, (Y i).Plain ∧ deg (Y i) = deg (a.text i) + deg (A i)

variable {s} {κ : Type*} [Serre.Available.{0}]

abbrev wire (M : Machine I) (Y : I → Tokens) : Battery M :=
  fun i => M.V i (Y i)

abbrev spot (P : Plate p) (Y : I → Tokens) : Draw p (wire M Y) :=
  fun i => P.cut i (Y i)

private theorem shore {A Y : I → Tokens} {a : Stamp M}
    (hp : ∀ i, (p i).Good) (ha : PlainEnd s A a Y) (P : κ → Plate p) :
    ∃ u : Receipts M (a.batch.mul (pack M A)), Receipts.Valid s.U u ∧
      Similar s (fun k => trail (spot (P k) Y) a.aux) (fun k => (P k).claim u) := by
  let t := a.batch.mul (pack M A)
  let u : Receipts M t := fun i _ => face M i (Y i)
  let W := combine (wire M Y) a.aux
  have h : ∀ᶠ i in s.U.f,
      (∀ k, (u i k).Valid (PIT.word ((t i).term k))) ∧
      ∃ g : Mor ((p i).eval (W i)) (glow p t i),
        g.IsIso ∧ ∀ T : Plate p, g.push (trail (spot T Y) a.aux i) = T.claim u i := by
    filter_upwards [ha] with i ⟨plain,e⟩
    exact slipport (hp i) (t i) ((),()) (fun _ => rfl) (Y i) plain (a.aux i)
      ⟨e,(tRUnit _).symm⟩
  obtain ⟨g,hg⟩ := choose_year (fun _ => 0) (eventually_and.mp h).2
  refine ⟨u,(eventually_and.mp h).1,similar_edge hp g ((air s p).map_isIso (eventually_and.mp hg).1) (fun k => ?_)⟩
  exact ((air s p).fuse.cut_push ..).symm.trans
    ((air s p).cut_congr <| hg.mono fun _ h => h.2 (P k))

theorem similar_payload {A Y Y' : I → Tokens} {B : Kite.Provider M}
    (ha : Anchor s p B)
    {a b : Stamp M} (bal : Stamp.Balanced s a b)
    {x} (dc : Draftable s x (pack M A))
    (fa : s.Before A a.text) (fb : s.Before A b.text)
    (pa : PlainEnd s A a Y) (pb : PlainEnd s A b Y')
    (P : κ → Plate p) (prot : ∀ k, Protected s B x (P k)) :
    Similar s (fun k => trail (spot (P k) Y) a.aux) (fun k => trail (spot (P k) Y') b.aux) := by
  have hp i := (ha.full i).toGood
  obtain ⟨_,hu,h⟩ := shore hp pa P
  obtain ⟨_,hv,k⟩ := shore hp pb P
  exact h.trans ((similar_stamps ha bal dc (fits_pack s a fa)
    (fits_pack s b fb) P prot hu hv).trans k.symm)

/-- Marker-gauged errors become through-fog equality on the normalized battery. -/
theorem similar_ble {X D : Battery M} (hp : ∀ i, (p i).Good) {m}
    (hd : ∀ᶠ i in s.U.f, (M.bench i).rank (D i) = (s.unit m i)⁻¹)
    {A A' : κ → Draw p X}
    (h : ∀ k, Ble s p m (A k) (A' k) ∧ Ble s p m (A' k) (A k)) :
    Similar s (fun k => trail (A k) D) (fun k => trail (A' k) D) := by
  have l {P Q : Draw p X} (b : Ble s p m P Q) :
      view s (trail P D) ≤ view s (trail Q D) := by
    apply (subtle_iff_air s p ..).mp
    refine Tendsto.congr' ?_ b
    filter_upwards [hd] with i hi
    dsimp [trail]
    rw [(hp i).ν_defect_wr, hi, div_eq_mul_inv]
  exact similar_eq hp (fun k => le_antisymm (l (h k).1) (l (h k).2))

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch
