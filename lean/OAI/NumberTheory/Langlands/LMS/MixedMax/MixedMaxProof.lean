module

public import OAI.NumberTheory.Langlands.MixedMaxAPI
public import OAI.NumberTheory.Langlands.LMS.ClosedAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Quotes.QuoteBill
import OAI.NumberTheory.Langlands.LMS.Height.MixedDense
import OAI.NumberTheory.Langlands.LMS.Generation
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Mixed maximal heights

Extend the quotes to mixed rows, still satisfying the test budget. Represent
a quote by a direct sum with mutually separate blocks. To maintain separation,
first extend the quotes on pure rows by pure sum closure.
No grade cancellation needed.
-/

noncomputable section

universe u v

namespace OAI.NumberTheory.Langlands.LMS
namespace MixedMax

open Langlands

open scoped Langlands.Ac
open Langlands.Row

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.MixedData C] {G : LMS C}
  {A B : Row (Mixed C)}

/- Support calculations -/

theorem only (A : Row C) : A.mix.mixSupport ⊆ {A.grade} := by
  rintro _ ⟨B, rfl, f, hf⟩
  change B.Same A
  by_contra e
  exact hf (Rows.Mixable.orthog e f)

theorem union (A B : Row (Mixed C)) :
    (A + B).mixSupport ⊆ A.mixSupport ∪ B.mixSupport := by
  rintro _ ⟨D, rfl, f, hf⟩
  by_cases a : f ≫ₐ bip.fst = 0
  · right
    refine ⟨D, rfl, f ≫ₐ bip.snd, fun b => hf ?_⟩
    exact bip.ext_in (by simpa using a) (by simpa using b)
  · exact Or.inl ⟨D, rfl, _, a⟩

theorem separate (D : Row C) (h : A.Sep B) :
    (D.mix + A).Sep B ∨ (D.mix + B).Sep A := by
  have step {A B : Row (Mixed C)} (h : Row.Sep A B) (hb : D.grade ∉ B.mixSupport) :
      (D.mix + A).Sep B := by
    rw [Row.Sep, Set.disjoint_left]
    intro g hg hb'
    rcases union _ _ hg with hg | hg
    · exact hb ((only _ hg : g = D.grade) ▸ hb')
    · exact Set.disjoint_left.mp h hg hb'
  by_cases ha : D.grade ∈ A.mixSupport
  · exact .inl (step h (fun hb => Set.disjoint_left.mp h ha hb))
  · exact .inr (step (Disjoint.symm h) ha)

/- Mixed quotes, in total units. -/

inductive Cap (H : G.Hull) (q : G.Quotes) : {A : Row (Mixed C)} → H.sys A → ℝ → Prop
  | pure {A : Row C} {x : G A} {a} (h : q.cap x a) : Cap H q (H.emb x) (A.dim * a)
  | act {A B : Row (Mixed C)} {x} {a} (hx : Cap H q x a) (e : Iso A B) : Cap H q (H.sys.act e x) a
  | add {A B : Row (Mixed C)} {x y} {a b} (hx : Cap H q x a) (hy : Cap H q y b)
      (hs : Row.Sep A B) : Cap H q (H.sys.sum (same A B) x y) (a + b)

namespace Cap

variable {H : G.Hull} {q : G.Quotes}

theorem assoc {D} {x : H.sys A} {y : H.sys B} {z : H.sys D} {a} :
    Cap H q (H.sys.sum (same ..) (H.sys.sum (same ..) x y) z) a ↔
    Cap H q (H.sys.sum (same ..) x (H.sys.sum (same ..) y z)) a := by
  rw [← H.sys.act_sumAssoc (same A B) (same B D)]
  refine ⟨fun h => h.act _, fun h => ?_⟩
  simpa only [act_symm_act] using h.act (Iso.sumAssoc (same A B) (same B D)).symm

theorem sum_via {x : H.sys A} {y : H.sys B} {a}
    (h : Cap H q (H.sys.sum (same ..) x y) a) {D E}
    (e : Iso A D) (i : Iso B E) :
    Cap H q (H.sys.sum (same ..) (H.sys.act e x) (H.sys.act i y)) a := by
  rw [← H.sys.act_sum e i (same A B)]
  exact h.act _

theorem insert (hc : q.Closed) {D} {x : G D} {a} (hx : q.cap x a)
    {y : H.sys A} {b} (hy : Cap H q y b) :
    Cap H q (H.sys.sum (same D.mix A) (H.emb x) y) (D.dim * a + b) := by
  induction hy with
  | @pure E y b hy =>
    by_cases de : D.Same E
    · have t : H.emb (G.sum de x y) = H.sys.sum (same D.mix E.mix) (H.emb x) (H.emb y) :=
        H.emb.map_sum ..
      have k := Cap.pure (H := H) (hc.sum de hx hy)
      rw [t, mul_div_cancel₀ _ de.sum.dim_ne_zero] at k
      exact k
    · apply add (.pure hx) (.pure hy)
      exact Set.disjoint_left.mpr (fun _ x y => de ((only _ x).symm.trans (only _ y)))
  | act _ e ih => simpa using ih.sum_via (.refl _) e
  | @add A B y z a b hy hz h i j =>
    rcases separate D h with k | k
    · rw [← assoc, ← add_assoc]
      exact add i hz k
    · have t := (assoc.mp (add j hy k)).sum_via (.refl _) (.sumComm _)
      rw [H.sys.act_refl, H.sys.act_sumComm, add_assoc, add_comm b a] at t
      exact t

theorem sum (hc : q.Closed) {x : H.sys A} {y : H.sys B} {a b}
    (hx : Cap H q x a) (hy : Cap H q y b) :
    Cap H q (H.sys.sum (same ..) x y) (a + b) := by
  induction hx generalizing B b with
  | pure h => exact insert hc h hy
  | act _ e ih => simpa using (ih hy).sum_via e (.refl _)
  | add _ _ _ i j =>
    rw [assoc, add_assoc]
    exact i (j hy)

def Scales (H : G.Hull) (q : G.Quotes) {A B} (x : H.sys A) (a : ℝ) (y : H.sys B) (b : ℝ) : Prop :=
  Cap H q (H.sys.mul x y) (B.dim * a + A.dim * b)

theorem lift_second (hc : q.Closed) {x : H.sys A} {a}
    (t : ∀ {B} {y : G B} {b}, q.cap y b → Scales H q x a (H.emb y) (B.dim * b))
    {y : H.sys B} {b} (hy : Cap H q y b) :
    Scales H q x a y b := by
  unfold Scales
  induction hy with
  | pure h => exact t h
  | act _ e ih =>
    simpa only [H.sys.act_mul, H.sys.act_refl, e.dim_eq] using ih.act (.mul (.refl _) e)
  | @add B D y z b d _ _ _ i j =>
    have k := sum hc i j
    rw [← H.sys.act_mulSum (same B D)] at k
    rw [Row.dim_sum,
      show (B.dim + D.dim)*a + A.dim*(b + d) = B.dim * a + A.dim * b+(D.dim * a + A.dim * d) by ring]
    simpa only [act_symm_act] using k.act (Iso.mulSum A (same B D)).symm

theorem mul (hc : q.Closed) {x : H.sys A} {y : H.sys B} {a b}
    (hx : Cap H q x a) (hy : Cap H q y b) :
    Scales H q x a y b := by
  refine lift_second hc ?_ hy
  intro D y b h
  unfold Scales
  rw [← H.sys.act_mulComm, add_comm]
  apply act
  change Scales H q _ _ _ _
  refine lift_second hc ?_ hx
  intro E z c g
  have k := Cap.pure (H := H) (q.mul h g)
  rw [Row.dim_mul, H.emb.map_mul] at k
  rw [Scales, dim_mix, dim_mix]
  rw [show E.dim * (D.dim * b) + D.dim * (E.dim * c) = D.dim * E.dim * (b + c) by ring]
  exact k

variable (H q) in
theorem split (k : HullKit C) :
    ∀ A (x : H.sys A), H.sys.Split x → Cap H q x 0 := by
  apply k.induction
  · intro A x hx
    obtain ⟨y, rfl⟩ := H.surj A x
    simpa using Cap.pure (H := H) (q.split ((H.split_emb _).mp hx))
  · intro A B f g sep z hz
    obtain ⟨x, y, rfl⟩ := H.sum_surj (same A B) sep z
    obtain ⟨hx, hy⟩ := H.split_sum sep hz
    simpa using (f x hx).add (g y hy) sep
  · intro A B f e z hz
    simpa using (f _ (hz.act e.symm)).act e

end Cap

def mix (k : HullKit C) (H : G.Hull) {q : G.Quotes} (hc : q.Closed) : H.sys.Quotes where
  cap {A} x a := Cap H q x (A.dim * a)
  split hm := by rw [mul_zero]; exact Cap.split H q k _ _ hm
  mul hx hy := by
    rw [Row.dim_mul]
    convert show Cap .. from Cap.mul hc hx hy using 1
    ring

open Quotes

variable [JTheory.{u}] {I : Type v}

theorem mix_le {H : G.Hull} {q : G.Quotes} [H.sys.Cone]
    (p : H.sys.Section) {L : I → LMS (Mixed C)}
    (n : I → ℝ) (R : ∀ i, H.sys.Solar (L i)) (s : Finset I)
    (pure : ∀ {A} {x m : G A} {a}, q.cap x a → G.Split m →
      bill n R p s (H.emb x) (H.emb m) ≤ A.dim * a)
    {x m : H.sys A} {a} (hx : Cap H q x a) (hm : H.sys.Split m) :
    bill n R p s x m ≤ a := by
  induction hx with
  | @pure A x a hx =>
    obtain ⟨m, rfl⟩ := H.surj A m
    exact pure hx ((H.split_emb _).mp hm)
  | act _ e ih =>
    rw [← H.sys.act_act_symm e m, bill_act]
    exact ih (hm.act e.symm)
  | @add A B x y a b _ _ h i j =>
    obtain ⟨r, s, rfl⟩ := H.sum_surj (same A B) h m
    obtain ⟨hr, hs⟩ := H.split_sum h hm
    rw [bill_sum]
    exact add_le_add (i hr) (j hs)

def emb (H : G.Hull) {A} : G A → H.sys A.mix := fun x => H.emb x

section

variable (H : G.Hull) {A : Row C}

omit [JTheory.{u}] in
theorem emb_iso (A) : Isometry (emb H (A := A)) := H.emb.isometry A

omit [JTheory.{u}] in
theorem emb_pair (x y : G A) :
    pairing (emb H x) (emb H y) = pairing x y := (emb_iso H A).pairing (H.emb.map_zero _) x y

variable [G.Cone] [H.sys.Cone]

omit [JTheory.{u}] in
theorem emb_dilate (x : G A) (t) :
    emb H (dilate t x) = dilate t (emb H x) := (emb_iso H A).dilate (H.emb.map_zero _) ..

omit [JTheory.{u}] in
theorem emb_J {T : LMS C} {K : T.Hull} {R : G.Solar T} {f : H.sys.Solar K.sys}
    (hf : ∀ {A} (x : G A), f (emb H x) = emb K (R x)) (x : G A) (z : T A) :
    f.J (emb H x) (emb K z) = R.J x z := by
  have hd : dist (emb H x) 0 = dist x 0 := H.emb.dist_zero x
  simp only [Solar.J, hd, ← emb_dilate, hf, (emb_iso K _).dist_eq]

end

omit [JTheory.{u}] in
theorem gen_mix (k : HullKit C) (H : G.Hull)
    {P : ∀ {A}, G A → Prop} (gen : G.Generates P)
    {Q : ∀ {A}, H.sys A → Prop} (h : ∀ {A} (x : G A), P x → Q (emb H x)) :
    H.sys.Generates Q := by
  intro U hu
  let V : H.sys.unmix.Subsys :=
   { has := fun x => U.has x
     zero := fun _ => U.zero _
     shift := fun hx t => U.shift hx t
     act := fun hx e => U.act hx e.mix
     sum := fun hx hy _ => U.sum hx hy (same ..)
     mul := fun hx hy => U.mul hx hy
     sup := fun hx hy => U.sup hx hy
     inf := fun hx hy => U.inf hx hy
     proj := fun _ _ hx => U.proj (same ..) hx
     rest := fun _ _ hx => U.rest (same ..) hx
     closed := fun _ => U.closed _ }
  apply k.induction
  · intro A x
    obtain ⟨x, rfl⟩ := H.surj A x
    exact gen (H.emb.comap V) (fun _ x hx => hu (h x hx)) x
  · intro A B a b sep z
    obtain ⟨x, y, rfl⟩ := H.sum_surj (same ..) sep z
    exact U.sum (a x) (b y) _
  · intro A B a e x
    rw [← H.sys.act_act_symm e x]
    exact U.act (a _) _

omit [JTheory.{u}] in
theorem bounded (k : HullKit C) (H : G.Hull)
    {p : G.Section} {K : H.sys.Section}
    (hk : ∀ A, K A.mix = H.emb (p A))
    (hp : ∀ A, IsScalarBound 0 (p A)) : ∀ A, IsScalarBound 0 (K A) := by
  apply k.induction
  · intro A
    obtain ⟨t, l, u⟩ := hp A
    rw [hk]
    refine ⟨t, ?_, ?_⟩
    · simpa only [H.emb.map_shift, H.emb.map_zero] using H.emb.monotone _ l
    · simpa only [H.emb.map_shift, H.emb.map_zero] using H.emb.monotone _ u
  · rintro A B ⟨s, l, u⟩ ⟨t, l', u'⟩ -
    refine ⟨max s t, ?_, ?_⟩
    · change shift _ _ ≤ K (same A B).sum
      rw [K.sum, ← H.sys.sum_zero_zero (same A B), ← H.sys.sum_shift]
      apply H.sys.sum_mono
      · exact (shift_mono le_rfl (neg_le_neg (le_max_left ..))).trans l
      · exact (shift_mono le_rfl (neg_le_neg (le_max_right ..))).trans l'
    · change K (same A B).sum ≤ _
      rw [K.sum, ← H.sys.sum_zero_zero (same A B), ← H.sys.sum_shift]
      exact H.sys.sum_mono _ (u.trans (shift_mono le_rfl (le_max_left ..)))
        (u'.trans (shift_mono le_rfl (le_max_right ..)))
  · rintro A B ⟨t, l, u⟩ e
    rw [← K.act e]
    refine ⟨t, ?_, ?_⟩
    · simpa [H.sys.act_shift] using H.sys.act_mono e l
    · simpa [H.sys.act_shift] using H.sys.act_mono e u

variable [G.Cone]
  (k : HullKit C)
  {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {q : G.Quotes} {p : G.Section} {s₀ : Finset I}

theorem budget {H : G.Hull} [H.sys.Cone] (hc : q.Closed) (hb : q.Budget n R p s₀)
    {K : H.sys.Section} (hk : ∀ A, K A.mix = emb H (p A)) (hz : p = 0 → K = 0)
    (W : ∀ i, (L i).Hull)
    {F : ∀ i, H.sys.Solar (W i).sys}
    (hf : ∀ i {A} (x : G A), F i (emb H x) = emb (W i) (R i x)) :
    (mix k H hc).Budget n F K s₀ := by
  refine ⟨hb.cases.imp_left hz, ?_⟩
  intro A x m a h hm s hs
  apply le_of_mul_le_mul_left _ A.dim_pos
  change bill n F K s x m ≤ A.dim * a
  refine mix_le K n F s ?_ (show Cap H q x (A.dim * a) from h) hm
  intro B x m a hx hm
  change bill n F K s (emb H x) (emb H m) ≤ _
  have summe (i) :
      (F i).J (emb H x) (F i (emb H m)) = (R i).J x (R i m) := by
    rw [hf, emb_J H (hf i)]
  unfold bill
  rw [hk, ← emb_dilate, ← (emb_iso H B).coneAdd (H.emb.map_zero _),
    emb_pair, emb_pair, dim_mix]
  simp only [summe]
  exact mul_le_mul_of_nonneg_left (hb.bound hx hm s hs) B.dim_pos.le

/-- The mixed maximal height theorem (no grade cancellation needed). -/
public theorem general [G.Pure] [HaveMax.{u, v}] [HaveClosed.{u, v}]
    (hn : ∀ i, 0 < n i) (hq : q.Budget n R p s₀) :
    Nonempty (k.Result q p n R) := by
  let H := k.hull G
  have : H.sys.Cone := H.cone inferInstance
  have : H.sys.Pure := H.pure inferInstance
  obtain ⟨K, hk, hz⟩ : ∃ K : H.sys.Section, (∀ A, K A.mix = emb H (p A)) ∧ (p = 0 → K = 0) := by
    by_cases hp : p = 0
    · exact ⟨0, fun A => by rw [hp]; exact (H.emb.map_zero A).symm, fun _ => rfl⟩
    obtain ⟨K, hk⟩ := k.extend p
    exact ⟨K, hk, fun e => (hp e).elim⟩
  choose F hf using fun i => k.solar (R i)
  obtain ⟨r, rb, rc, le⟩ := HaveClosed.extend hn hq
  obtain ⟨M, he, hr, hm⟩ :=
    HaveMax.general hn (budget k rc rb hk hz (fun i => k.hull (L i)) hf)
  have lower {A} {x : G A} {a} (hx : q.cap x a) :
      ↑(pairing x (p A) - a) ≤ M.d (emb H x) := by
    rw [← emb_pair H, ← hk]
    apply hm.lower
    change Cap H r (emb H x) (A.mix.dim * a)
    rw [dim_mix]
    exact .pure (le hx)
  refine ⟨⟨F, hf, K, hk, hz, bounded k H hk, M, he, hr, ?_, hm.top_eq, hm.upper, lower⟩⟩
  intro gen
  apply M.dense_of_generates
  apply gen_mix k H gen
  rintro A _ ⟨x, a, t, hx, ht, rfl⟩
  have l : M.d (emb H x) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (lower hx)
  rw [emb_dilate, M.d_dilate _ ht.le, EReal.mul_ne_bot]
  simp [l, ht.le]

end MixedMax
end OAI.NumberTheory.Langlands.LMS
