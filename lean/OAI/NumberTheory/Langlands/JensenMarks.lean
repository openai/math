module

public import OAI.NumberTheory.Langlands.Jensen.BoxTests
public import OAI.NumberTheory.Langlands.Rack.SignedOps

/-!
# Marked and signed family operations on curves

Closure under tensor and other operations is inherited from
the corresponding predicates on mean tests. With a joint
starting family (`On`), this gives weak subharmonicity for
positive ranks and mixed gaps, and allows adjoining arbitrarily
many marked families. Gluing is possible for `On`, so we also
allow locally checking the marking property.
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Rack Filter Set Topology
open scoped NNReal

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U V : Set (BLine K)}
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {g g' : Gens S K} {x w : K → S A} {y : K → S B}
  {i : Side}

lemma _root_.OAI.NumberTheory.Langlands.BLine.Box.Test.mem_of_harm {b : Box K} (T : b.Test)
    {f} (hf : HarmOn U f) (hb : b.set ⊆ U) :
    (fun z : b.Sample => f z) ∈ T.h :=
  (T.mem_h _).mpr ⟨_, hf.mono hb, rfl⟩

lemma sample_mono (h : g ≤ g') (b : Box K) : sample g b ≤ sample g' b :=
  fun _ => image_mono (h _)

lemma On.markOn (hg : On S U g) (hx : x ∈ g A) : MarkOn S U g x :=
  ⟨hg.reg hx, fun _ _ => .of_mem (sample_mem hx)⟩

lemma _root_.OAI.NumberTheory.Langlands.Rack.Word.markOn [IsAlgClosed K] (hx : Expr S (HarmOn U) g x)
    (hr : ∀ {A} {x}, x ∈ g A → RegOn U x) : MarkOn S U g x :=
  ⟨hx.regOn hr, fun hb T => .of_word ((hx.of_shift_imp fun h => h.mono hb).in_sample T)⟩

lemma MarkOn.signed (hx : MarkOn S U g x) (i : Side) : SignedOn S U g i x :=
  ⟨hx.reg, fun hb T => (hx.mark hb T).signed i⟩

namespace MarkOn

lemma const (a : S A) : MarkOn S U g (fun _ => a) :=
  ⟨.const a, fun _ _ => .const a⟩

lemma mono (hx : MarkOn S U g x) (h : V ⊆ U) : MarkOn S V g x :=
  ⟨hx.reg.mono h, fun hb => hx.mark (hb.trans h)⟩

lemma congr (hx : MarkOn S U g x) (hU : IsOpen U) (h : ∀ z, pt z ∈ U → x z = w z) :
    MarkOn S U g w := by
  refine ⟨hx.reg.congr' hU h, fun {b} hb T => ?_⟩
  rw [show (fun z : b.Sample => w z) = (fun z : b.Sample => x z) from
    funext fun z => (h _ (hb z.2)).symm]
  exact hx.mark hb T

lemma of_le (hx : MarkOn S U g x) (h : g ≤ g') : MarkOn S U g' x :=
  ⟨hx.reg, fun hb T => (hx.mark hb T).mono (sample_mono h _)⟩

lemma transfers (hx : MarkOn S U g x)
    (h : ∀ {A} {v}, v ∈ g A → MarkOn S U g' v) : MarkOn S U g' x := by
  refine ⟨hx.reg, fun hb T => (hx.mark hb T).transfers ?_⟩
  rintro _ _ ⟨_, hv, rfl⟩
  exact (h hv).mark hb T

lemma act (hx : MarkOn S U g x) (e : A.Iso B) :
    MarkOn S U g (fun z => S.act e (x z)) :=
  ⟨hx.reg.act e, fun hb T => (hx.mark hb T).act e⟩

lemma sum (hx : MarkOn S U g x) (a : A.Same B) (hy : MarkOn S U g y) :
    MarkOn S U g (fun z => S.sum a (x z) (y z)) :=
  ⟨hx.reg.sum hy.reg a, fun hb T => (hx.mark hb T).sum a (hy.mark hb T)⟩

lemma of_sum [NatTransferWorks.{u,v}] {a : A.Same B}
    (h : MarkOn S U g (fun z => S.sum a (x z) (y z))) :
    MarkOn S U g x ∧ MarkOn S U g y :=
  ⟨⟨h.reg.of_sum.1, fun hb T => (h.mark hb T).of_sum.1⟩,
   ⟨h.reg.of_sum.2, fun hb T => (h.mark hb T).of_sum.2⟩⟩

lemma mul (hx : MarkOn S U g x) (hy : MarkOn S U g y) :
    MarkOn S U g (fun z => S.mul (x z) (y z)) :=
  ⟨hx.reg.mul hy.reg, fun hb T => (hx.mark hb T).mul (hy.mark hb T)⟩

lemma shift [IsAlgClosed K] (hx : MarkOn S U g x) {f} (hf : HarmOn U f) :
    MarkOn S U g (fun z => shift (x z) (f z)) :=
  ⟨hx.reg.shift hf.regOn, fun hb T => (hx.mark hb T).shift (T.mem_of_harm hf hb)⟩

end MarkOn

namespace SignedOn

lemma const (a : S A) : SignedOn S U g i (fun _ => a) :=
  (MarkOn.const _).signed i

lemma mono (hx : SignedOn S U g i x) (h : V ⊆ U) : SignedOn S V g i x :=
  ⟨hx.reg.mono h, fun hb => hx.signed (hb.trans h)⟩

lemma congr (hx : SignedOn S U g i x) (hU : IsOpen U) (h : ∀ z, pt z ∈ U → x z = w z) :
    SignedOn S U g i w := by
  refine ⟨hx.reg.congr' hU h, fun {b} hb T => ?_⟩
  rw [show (fun z : b.Sample => w z) = (fun z : b.Sample => x z) from
    funext fun z => (h _ (hb z.2)).symm]
  exact hx.signed hb T

lemma of_le (hx : SignedOn S U g i x) (h : g ≤ g') : SignedOn S U g' i x :=
  ⟨hx.reg, fun hb T => (hx.signed hb T).mono (sample_mono h _)⟩

lemma transfers (hx : SignedOn S U g i x)
    (h : ∀ {A} {v}, v ∈ g A → MarkOn S U g' v) : SignedOn S U g' i x := by
  refine ⟨hx.reg, fun hb T => (hx.signed hb T).transfers ?_⟩
  rintro _ _ ⟨_, hv, rfl⟩
  exact (h hv).mark hb T

lemma act (hx : SignedOn S U g i x) (e : A.Iso B) :
    SignedOn S U g i (fun z => S.act e (x z)) :=
  ⟨hx.reg.act e, fun hb T => (hx.signed hb T).act e⟩

lemma sum (hx : SignedOn S U g i x) (a : A.Same B) (hy : SignedOn S U g i y) :
    SignedOn S U g i (fun z => S.sum a (x z) (y z)) :=
  ⟨hx.reg.sum hy.reg a, fun hb T => (hx.signed hb T).sum a (hy.signed hb T)⟩

lemma of_sum {a : A.Same B}
    (h : SignedOn S U g i (fun z => S.sum a (x z) (y z))) :
    SignedOn S U g i x ∧ SignedOn S U g i y :=
  ⟨⟨h.reg.of_sum.1, fun hb T => (h.signed hb T).of_sum.1⟩,
   ⟨h.reg.of_sum.2, fun hb T => (h.signed hb T).of_sum.2⟩⟩

lemma mul (hx : SignedOn S U g i x) (hy : SignedOn S U g i y) :
    SignedOn S U g i (fun z => S.mul (x z) (y z)) :=
  ⟨hx.reg.mul hy.reg, fun hb T => (hx.signed hb T).mul (hy.signed hb T)⟩

lemma shift [IsAlgClosed K] (hx : SignedOn S U g i x) {f} (hf : HarmOn U f) :
    SignedOn S U g i (fun z => shift (x z) (f z)) :=
  ⟨hx.reg.shift hf.regOn, fun hb T => (hx.signed hb T).shift (T.mem_of_harm hf hb)⟩

lemma sup (hx : SignedOn S U g .pos x) (hw : SignedOn S U g .pos w) :
    SignedOn S U g .pos (fun z => x z ⊔ w z) :=
  ⟨hx.reg.sup hw.reg, fun hb T => (hx.signed hb T).sup (hw.signed hb T)⟩

lemma inf (hx : SignedOn S U g .neg x) (hw : SignedOn S U g .neg w) :
    SignedOn S U g .neg (fun z => x z ⊓ w z) :=
  ⟨hx.reg.inf hw.reg, fun hb T => (hx.signed hb T).inf (hw.signed hb T)⟩

lemma markOn [NatTransferWorks.{u,v}] (hx : SignedOn S U g i x)
    (hr : HarmOn U (fun z => rk (x z))) :
    MarkOn S U g x :=
  ⟨hx.reg, fun hb T => (hx.signed hb T).mark (T.harmonic (T.mem_of_harm hr hb))⟩

end SignedOn

lemma MarkOn.of_signed [NatTransferWorks.{u,v}] (hp : SignedOn S U g .pos x)
    (hn : SignedOn S U g .neg x) : MarkOn S U g x :=
  ⟨hp.reg, fun hb T => mark_of_signed (hp.signed hb T) (hn.signed hb T)⟩

variable [IsAlgClosed K] [CompleteSpace K]

lemma On.of_markOn (hg : On S U g) (hU : IsOpen U)
    (h : ∀ {A} {x}, x ∈ g' A → MarkOn S U g x) : On S U g' := by
  refine .of_joint hU (fun hx => (h hx).reg) (fun b hb T => (hg.joint hb T).of_mark ?_)
  rintro _ _ ⟨_, hx, rfl⟩
  exact (h hx).mark hb T

lemma MarkOn.rank (hx : MarkOn S U g x) (hU : IsOpen U) (hg : On S U g) :
    HarmOn U (fun z => rk (x z)) :=
  hx.reg.rank.harm hU (fun _ hb T => (hx.mark hb T).rank (hg.joint hb T))

namespace SignedOn

variable [NatTransferWorks.{u,v}]

lemma rank (hx : SignedOn S U g .pos x) (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => rk (x z)) :=
  hx.reg.rank.wpsh hU (fun _ hb T => (hx.signed hb T).rank_le (hg.joint hb T))

lemma neg_rank (hx : SignedOn S U g .neg x) (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => -rk (x z)) :=
  hx.reg.rank.neg.wpsh hU (fun _ hb T => by
    rw [Mean.neg, neg_le_neg_iff]
    exact (hx.signed hb T).le_rank (hg.joint hb T))

lemma gap (hx : SignedOn S U g .pos x) (hw : SignedOn S U g .neg w)
    (hU : IsOpen U) (hg : On S U g) :
    WPSHOn U (fun z => gap (x z) (w z)) :=
  (hx.reg.gap hw.reg).wpsh hU (fun _ hb T =>
    (hx.signed hb T).gap (hw.signed hb T) (hg.joint hb T))

end SignedOn

@[expose] def markedOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K) : Gens S K :=
  fun _ => {x | MarkOn S U g x}

lemma On.markedOn (hg : On S U g) (hU : IsOpen U) : On S U (markedOn S U g) :=
  hg.of_markOn hU (fun h => h)

omit [CompleteSpace K] in
lemma _root_.OAI.NumberTheory.Langlands.Rack.Word.exists_markOn {p : BLine K}
    (hx : Expr S (HarmAt p) g' x)
    (h : ∀ {A} {x}, x ∈ g' A → ∃ V ∈ 𝓝 p, MarkOn S V g x) :
    ∃ V ∈ 𝓝 p, MarkOn S V g x := by
  induction hx with
  | var hx => exact h hx
  | const a => exact ⟨_, univ_mem, .const a⟩
  | act e _ ix =>
    obtain ⟨_,hv,hx⟩ := ix
    exact ⟨_,hv,hx.act e⟩
  | sum a _ _ ix iy =>
    obtain ⟨_,hv,hx⟩ := ix
    obtain ⟨_,hw,hy⟩ := iy
    exact ⟨_, inter_mem hv hw,
      (hx.mono inter_subset_left).sum a (hy.mono inter_subset_right)⟩
  | mul _ _ ix iy =>
    obtain ⟨_,hv,hx⟩ := ix
    obtain ⟨_,hw,hy⟩ := iy
    exact ⟨_, inter_mem hv hw,
      (hx.mono inter_subset_left).mul (hy.mono inter_subset_right)⟩
  | shift hf _ ix =>
    obtain ⟨_,hv,hx⟩ := ix
    exact ⟨_, inter_mem hv hf.eventually,
      (hx.mono inter_subset_left).shift (fun _ h => h.2)⟩

lemma On.of_locally_markOn (hg : On S U g) (hU : IsOpen U)
    (h : ∀ p ∈ U, ∀ {A} {x}, x ∈ g' A → ∃ V ∈ 𝓝 p, MarkOn S V g x) :
    On S U g' where
  reg hx := .of_cover fun p hp =>
    let ⟨_,hv,hx⟩ := h p hp hx
    ⟨_, mem_of_mem_nhds hv, hx.reg⟩
  rank hx p hp := by
    obtain ⟨_,hv,hx⟩ := h p hp hx
    obtain ⟨_,hw,hW,hp⟩ := mem_nhds_iff.mp (inter_mem hv (hU.mem_nhds hp))
    exact (hx.mono (hw.trans inter_subset_left)).rank hW
      (hg.mono (hw.trans inter_subset_right)) p hp
  test {p} hp _ _ hx := by
    obtain ⟨_,hv,hx⟩ := hx.exists_markOn (h p hp)
    obtain ⟨_,hw,hW,hp⟩ := mem_nhds_iff.mp (inter_mem hv (hU.mem_nhds hp))
    exact ((hg.mono (hw.trans inter_subset_right)).markedOn hW).test hp
      (.var (hx.mono (hw.trans inter_subset_left)))

end OAI.NumberTheory.Langlands.Jensen
