module

public import OAI.NumberTheory.Langlands.Rack.CellSigned
public import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Positive and negative families on cells

Closure rules (including arbitrary generic projections) and
weak subharmonicity results. As usual assumed regular
(d₂ bounded locally around every Berkovich point, continuous
at classical points).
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

open Geometry.Langlands
open Rack BLine

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U V : Set (BLine K)} {g : Gens (FB.system C) K}
  {x x' : K → Cell L} {y : K → Cell M}
  {u : K → FB.system C A} {i : Side}

structure CellSignedOn (U : Set (BLine K)) (g : Gens (FB.system C) K) (i : Side)
    (x : K → Cell L) : Prop where
  reg : RegOn U x
  signed {b : Box K} : b.set ⊆ U → ∀ T : b.Test,
    CellSigned T.test (sample g b) i (fun t => x t)

structure CellMarkOn (U : Set (BLine K)) (g : Gens (FB.system C) K) (x : K → Cell L) : Prop where
  reg : RegOn U x
  mark {b : Box K} : b.set ⊆ U → ∀ T : b.Test,
    CellMark T.test (sample g b) (fun t => x t)

lemma cellSignedOn_coord (a : L.Coord A) :
    CellSignedOn U g i x ↔ SignedOn (FB.system C) U g i (fun z => a.place.symm (x z)) :=

  ⟨fun h => ⟨h.reg.map a.lip_symm_place, fun hb T => (h.signed hb T).coord a⟩,
    fun h => ⟨by simpa using h.reg.map a.lip_place,
      fun hb T => (cellSigned_coord a).mpr (h.signed hb T)⟩⟩

lemma cellSignedOn_asCell :
    CellSignedOn U g i (fun z => A.asCell (u z)) ↔ SignedOn (FB.system C) U g i u := by
  rw [cellSignedOn_coord (baseCoord A)]
  simp [← place_baseCoord]

lemma SignedOn.asCell (hu : SignedOn (FB.system C) U g i u) :
    CellSignedOn U g i (fun z => A.asCell (u z)) :=
  cellSignedOn_asCell.mpr hu

lemma CellMarkOn.signed (hx : CellMarkOn U g x) (i) : CellSignedOn U g i x :=
  ⟨hx.reg, fun hb T => hx.mark hb T i⟩

lemma cellMarkOn_of_signed (h : ∀ i, CellSignedOn U g i x) : CellMarkOn U g x :=
  ⟨(h .pos).reg, fun hb T i => (h i).signed hb T⟩

lemma MarkOn.asCell (hu : MarkOn (FB.system C) U g u) :
    CellMarkOn U g (fun z => A.asCell (u z)) :=
  cellMarkOn_of_signed fun i => (hu.signed i).asCell

namespace CellSignedOn

lemma coord (hx : CellSignedOn U g i x) (a : L.Coord A) :
    SignedOn (FB.system C) U g i (fun z => a.place.symm (x z)) :=
  (cellSignedOn_coord a).mp hx

lemma const (c : Cell L) : CellSignedOn U g i (fun _ => c) :=
  ⟨.const _, fun _ _ => .const _⟩

lemma mono (hx : CellSignedOn U g i x) (h : V ⊆ U) : CellSignedOn V g i x :=
  ⟨hx.reg.mono h, fun hb => hx.signed (hb.trans h)⟩

lemma congr (hx : CellSignedOn U g i x) (hU : IsOpen U) (h : ∀ z, pt z ∈ U → x z = x' z) :
    CellSignedOn U g i x' := by
  refine ⟨hx.reg.congr' hU h, fun {b} hb T => ?_⟩
  rw [show (fun t : b.Sample => x' t) = (fun t : b.Sample => x t) from
    funext fun t => (h t (hb t.2)).symm]
  exact hx.signed hb T

lemma shift [IsAlgClosed K] (hx : CellSignedOn U g i x) {f} (hf : HarmOn U f) :
    CellSignedOn U g i (fun z => BT.shift (x z) (f z)) :=
  ⟨hx.reg.shift hf.regOn, fun hb T => (hx.signed hb T).shift (T.mem_of_harm hf hb)⟩

lemma reframe (hx : CellSignedOn U g i x) (e : IsoA P Q) :
    CellSignedOn U g i (fun z => Cell.reframe e (x z)) :=
  ⟨hx.reg.map (Cell.isometry_reframe e).lipschitzWith, fun hb T => (hx.signed hb T).reframe e⟩

lemma rebase (hx : CellSignedOn U g i x) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellSignedOn U g i (fun z => EBT.Cell.rebase s (x z)) :=
  ⟨hx.reg.map (EBT.Cell.isometry_rebase s).lipschitzWith, fun hb T => (hx.signed hb T).rebase s⟩

lemma project (hx : CellSignedOn U g .pos x) {f : Mor P Q} (hf : f.Epic) :
    CellSignedOn U g .pos (fun z => Cell.project hf (x z)) :=
  ⟨hx.reg.map (Cell.lip_project hf), fun hb T => (hx.signed hb T).project hf⟩

lemma restrict (hx : CellSignedOn U g .neg x) {f : Mor Q P} (hf : f.Monic) :
    CellSignedOn U g .neg (fun z => Cell.restrict hf (x z)) :=
  ⟨hx.reg.map (Cell.lip_restrict hf), fun hb T => (hx.signed hb T).restrict hf⟩

lemma sum (hx : CellSignedOn U g i x) (hy : CellSignedOn U g i y) :
    CellSignedOn U g i (fun z => Cell.sum (x z) (y z)) :=
  ⟨(hx.reg.prodMk hy.reg).map Cell.lip_sum, fun hb T => (hx.signed hb T).sum (hy.signed hb T)⟩

lemma tensor (hx : CellSignedOn U g i x) (hy : CellSignedOn U g i y) :
    CellSignedOn U g i (fun z => Cell.tensor (x z) (y z)) :=
  ⟨(hx.reg.prodMk hy.reg).map Cell.lip_tensor.choose_spec,
    fun hb T => (hx.signed hb T).tensor (hy.signed hb T)⟩

lemma sup (hx : CellSignedOn U g .pos x) (hx' : CellSignedOn U g .pos x') :
    CellSignedOn U g .pos (fun z => x z ⊔ x' z) :=
  ⟨hx.reg.sup hx'.reg, fun hb T => (hx.signed hb T).sup (hx'.signed hb T)⟩

lemma inf (hx : CellSignedOn U g .neg x) (hx' : CellSignedOn U g .neg x') :
    CellSignedOn U g .neg (fun z => x z ⊓ x' z) :=
  ⟨hx.reg.inf hx'.reg, fun hb T => (hx.signed hb T).inf (hx'.signed hb T)⟩

lemma snd (h : CellSignedOn U g i (fun z => Cell.sum (x z) (y z))) : CellSignedOn U g i y :=
  ⟨by simpa using h.reg.map Cell.lip_eject, fun hb T => (h.signed hb T).snd⟩

lemma slot (hx : CellSignedOn U g i x) (M : LForm Q) :
    CellSignedOn U g i (fun z => Cell.sum (0 : Cell M) (x z)) :=
  (const _).sum hx

end CellSignedOn

lemma cellSignedOn_of_coord [Subsingleton (Eval C)]
    (h : ∀ {A} (a : L.Coord A), SignedOn (FB.system C) U g i (fun z => a.place.symm (x z))) :
    CellSignedOn U g i x := by
  by_cases thin : 0 < len (FG C) P
  · obtain ⟨_,⟨a⟩⟩ := L.exists_coord thin
    exact (cellSignedOn_coord a).mpr (h a)
  · have := L.cell_subsingleton thin
    rw [show x = fun _ => 0 from Subsingleton.elim ..]
    exact .const _

lemma cellMarkOn_of_coord [Subsingleton (Eval C)]
    (h : ∀ {A} (a : L.Coord A), MarkOn (FB.system C) U g (fun z => a.place.symm (x z))) :
    CellMarkOn U g x :=
  cellMarkOn_of_signed fun i => cellSignedOn_of_coord fun a => (h a).signed i

namespace CellMarkOn

lemma const (c : Cell L) : CellMarkOn U g (fun _ => c) :=
  cellMarkOn_of_signed fun _ => .const c

lemma mono (hx : CellMarkOn U g x) (h : V ⊆ U) : CellMarkOn V g x :=
  cellMarkOn_of_signed fun i => (hx.signed i).mono h

lemma congr (hx : CellMarkOn U g x) (hU : IsOpen U) (h : ∀ z, pt z ∈ U → x z = x' z) :
    CellMarkOn U g x' :=
  cellMarkOn_of_signed fun i => (hx.signed i).congr hU h

lemma shift [IsAlgClosed K] (hx : CellMarkOn U g x) {f} (hf : HarmOn U f) :
    CellMarkOn U g (fun z => BT.shift (x z) (f z)) :=
  cellMarkOn_of_signed fun i => (hx.signed i).shift hf

lemma reframe (hx : CellMarkOn U g x) (e : IsoA P Q) :
    CellMarkOn U g (fun z => Cell.reframe e (x z)) :=
  cellMarkOn_of_signed fun i => (hx.signed i).reframe e

lemma rebase (hx : CellMarkOn U g x) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellMarkOn U g (fun z => EBT.Cell.rebase s (x z)) :=
  cellMarkOn_of_signed fun i => (hx.signed i).rebase s

lemma sum (hx : CellMarkOn U g x) (hy : CellMarkOn U g y) :
    CellMarkOn U g (fun z => Cell.sum (x z) (y z)) :=
  cellMarkOn_of_signed fun i => (hx.signed i).sum (hy.signed i)

lemma tensor (hx : CellMarkOn U g x) (hy : CellMarkOn U g y) :
    CellMarkOn U g (fun z => Cell.tensor (x z) (y z)) :=
  cellMarkOn_of_signed fun i => (hx.signed i).tensor (hy.signed i)

end CellMarkOn

variable [NatTransferWorks.{u,v}]

lemma cellMarkOn_coord (a : L.Coord A) :
    CellMarkOn U g x ↔ MarkOn (FB.system C) U g (fun z => a.place.symm (x z)) :=
  ⟨fun h => .of_signed ((h.signed _).coord a) ((h.signed _).coord a),
    fun h => cellMarkOn_of_signed fun i => (cellSignedOn_coord a).mpr (h.signed i)⟩

lemma CellMarkOn.coord (hx : CellMarkOn U g x) (a : L.Coord A) :
    MarkOn (FB.system C) U g (fun z => a.place.symm (x z)) :=
  (cellMarkOn_coord a).mp hx

lemma cellMarkOn_asCell :
    CellMarkOn U g (fun z => A.asCell (u z)) ↔ MarkOn (FB.system C) U g u := by
  rw [cellMarkOn_coord (baseCoord A)]
  simp [← place_baseCoord]

lemma CellSignedOn.mark (hx : CellSignedOn U g i x)
    (hr : HarmOn U (fun z => rk (x z))) : CellMarkOn U g x :=
  ⟨hx.reg, fun hb T => (hx.signed hb T).mark (T.harmonic (T.mem_of_harm hr hb))⟩

variable [IsAlgClosed K] [CompleteSpace K]

lemma CellSignedOn.rank (hx : CellSignedOn U g .pos x) (hU : IsOpen U)
    (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => rk (x z)) :=
  hx.reg.rank.wpsh hU (fun _ hb T => (hx.signed hb T).rank_le (hg.joint hb T))

lemma CellSignedOn.neg_rank (hx : CellSignedOn U g .neg x) (hU : IsOpen U)
    (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => -rk (x z)) :=
  hx.reg.rank.neg.wpsh hU (fun _ hb T => by
    rw [Mean.neg, neg_le_neg_iff]
    exact (hx.signed hb T).le_rank (hg.joint hb T))

lemma CellSignedOn.gap (hx : CellSignedOn U g .pos x) (hx' : CellSignedOn U g .neg x')
    (hU : IsOpen U) (hg : On (FB.system C) U g) :
    WPSHOn U (fun z => gap (x z) (x' z)) :=
  (hx.reg.gap hx'.reg).wpsh hU (fun _ hb T => by
    have q := (hx.signed hb T).gap (hx'.signed hb T) (hg.joint hb T)
    exact q)

lemma CellMarkOn.rank (hx : CellMarkOn U g x) (hU : IsOpen U)
    (hg : On (FB.system C) U g) :
    HarmOn U (fun z => rk (x z)) :=
  hx.reg.rank.harm hU (fun _ hb T =>
    le_antisymm ((hx.mark hb T _).le_rank (hg.joint hb T))
      ((hx.mark hb T _).rank_le (hg.joint hb T)))

end Jensen
end OAI.NumberTheory.Langlands
