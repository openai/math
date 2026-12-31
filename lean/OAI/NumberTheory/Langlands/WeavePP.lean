module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Spin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.WeaveBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint.PaintChecks
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# PP readings along arrays of a ticket
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Packet Arith
open scoped Ac

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {A B : Bundles R} {A' B' : S.Bundle} {L : ℝ}


variable {w : Warp M} {V : Mat → Type}

lemma Warp.Exact.term (h : w.Exact) (s : M.Spins) (x : M.ticket A A')
    (f : ∀ i {a}, V a → (A i).arrayPP.pred a) (g : ∀ {a}, V a → A'.arrayPP.pred a)
    (he : ∀ {a} (u : V a), w.cut (s.array x a) (fun i => f i u) (g u))
    {a} (e : PPTerm V a) :
    w.cut (s.array x a)
      (fun i => e.eval (S := (A i).arrayPP.toRawPP) (f i))
      (e.eval (S := A'.arrayPP.toRawPP) g) := by
  induction e with
  | var u => simpa only [PPTerm.eval] using he u
  | top => simp only [PPTerm.eval]; exact h.top _
  | bot => simp only [PPTerm.eval]; exact h.bot _
  | sup _ _ ih jh => simp only [PPTerm.eval]; exact h.sup ih jh
  | inf _ _ ih jh => simp only [PPTerm.eval]; exact h.inf ih jh
  | map r _ ih =>
    have k := h.push (s.array x _) (fun i => (A i).objArrayMat r) ih
    rw [s.mat] at k
    simp only [PPTerm.eval]; exact k
  | pre r _ ih =>
    have k := h.pull (s.array x _) (fun i => (A i).objArrayMat r) ih
    rw [s.mat] at k
    simp only [PPTerm.eval]; exact k

lemma Warp.Exact.win_term (h : w.Exact) (s : M.Spins) (x : M.ticket A A')
    (p) {l d} (hl : l ≤ d)
    (f : ∀ i {a}, V a → (((P i).place p).arrayPP (M.lens.time l) (M.lens.time d) (A i)).pred a)
    (g : ∀ {a}, V a → ((Q.place p).arrayPP l d A').pred a)
    (he : ∀ {a} (u : V a), w.win p l d (s.array x a) (fun i => f i u) = g u)
    {a} (e : PPTerm V a) :
    w.win p l d (s.array x a) (fun i => e.eval
      (S := (((P i).place p).arrayPP (M.lens.time l) (M.lens.time d) (A i)).toRawPP) (f i)) =
    e.eval (S := ((Q.place p).arrayPP l d A').toRawPP) g := by
  induction e <;> simp only [PPTerm.eval]
  case var u => exact he u
  case top => exact h.win_top _ hl _
  case bot => exact h.win_bot _ hl _
  case sup ih jh => rw [← ih, ← jh]; exact h.win_sup _ hl _ _ _
  case inf ih jh => rw [← ih, ← jh]; exact h.win_inf _ hl _ _ _
  case map r _ ih =>
    rw [← ih]
    change _ = ((Q.place p).redArrayMat l d A' r).push _
    erw [← s.redMat x p hl, ← h.win_push p hl]
    rfl
  case pre r _ ih =>
    rw [← ih]
    change _ = ((Q.place p).redArrayMat l d A' r).pull _
    erw [← s.redMat x p hl, ← h.win_pull p hl]
    rfl

lemma Mix.has.sum {J : Type} (u : Finset J) {m : Mix ι} {f : ι → J → ℝ} {g : J → ℝ}
    (h : ∀ j, m.has (fun i => f i j) (g j)) :
    m.has (fun i => ∑ j ∈ u, f i j) (∑ j ∈ u, g j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using m.zero
  | insert j _ hj ih => simpa [hj] using (h j).add ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Blend Filter

variable {ι : Type} {R : ι → Arith} {S : Arith} {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}
  {M : Loom P Q} {w : Warp M} {L : ℝ} {t : Terrain}
  {T : ∀ i, ETape (P i) L} {V : ETape Q L} {p : t.good}
open Packet

variable {σ : Roster}

/-- Relation of paint transfer. -/
structure Wash (w : Warp M) (s : M.Spins) (e : M.Route T V)
    (g : ∀ i, Paint σ t (T i)) (G : Paint σ t V) : Prop where
  glyph {a} (x : σ.V a) : Weaves w (e.array s a) (fun i => (g i).glyph x) (G.glyph x)
  ink (p : t.good) {a} (x : σ.S a) : dye w (e.array s a) (fun i => (g i).ink p x) = G.ink p x

namespace Wash

variable {s : M.Spins} {e : M.Route T V} {g : ∀ i, Paint σ t (T i)} {G : Paint σ t V}
  (hg : Wash w s e g G)
include hg

lemma gen (h : w.Exact) (B : t.Frame L) (u) {a} (r : PPTerm σ.V a) :
    w.cut ((e.array s a).slot B u)
      (fun i => (g i).gen (M.lens.frame B) (M.lens.width u) r)
      (G.gen B u r) :=
  h.term s (e.slot B u) (fun i => (g i).generic (M.lens.frame B) _) (G.generic B u)
    (fun x => hg.glyph x B u) r

lemma joint (h : w.Exact) (B : t.Frame L) (u) (p : t.good) {l d} (hl : l ≤ d)
    {a} (r : PPTerm σ.Local a) :
    w.win p l d ((e.array s a).slot B u)
      (fun i => (g i).joint (M.lens.frame B) (M.lens.width u) p _ _ r) =
      G.joint B u p l d r :=
  h.win_term s (e.slot B u) p hl
    (fun i => (g i).pitched (M.lens.frame B) _ p _ _) (G.pitched B u p _ _)
    (fun x => congrArg (fun z : Ink t (V.array _) p => z x.1 B u l d) (hg.ink p x.2)) r

lemma split (h : w.Good) {p j u v x}
    (ho : ∀ᶠ i in M.mix.support, (g i).Split .full p j u v x) :
    G.Split .full p j u v x := by
  unfold Paint.Split
  rw [← hg.ink, ← hg.ink]
  exact (hg.glyph x).splits h ho

end Wash

/-- Weight preservation for degree→length. -/
def SameWeight (M : Loom P Q) : Prop :=
  ∀ p, ∀ᶠ i in M.mix.support, ((P i).place p).weight = (Q.place p).weight


lemma SameWeight.len (hw : SameWeight M) (h : w.Exact)
    {A A'} (p) {l d} (hl : l ≤ d) (x : M.ticket A A') (r : M.Local p l d A) :
    M.mix.has (fun i => ((P i).place p).len (r i).obj)
      ((Q.place p).len (w.win p l d x r).obj * M.lens.k) := by
  simp only [Arith.Place.len, div_eq_mul_inv]
  rw [mul_right_comm _ _ M.lens.k]
  exact ((h.win_deg p hl x r).mul _).congr ((hw p).mono fun i hi => by simp only [hi])

lemma route_mass (e : M.Route T V) (B : t.Frame L) :
    M.mix.has (fun i => (T i).mult * (M.lens.frame B).val.mass) (V.mult * B.val.mass) := by
  simp only [Lens.frame, Lens.mass, Lens.width_eq, ← mul_assoc]
  exact e.mult.mul _

lemma route_weight (e : M.Route T V) (B : t.Frame L) (l d : ℝ) :
    M.mix.has (fun i => (M.lens.time d - M.lens.time l) *
      ((T i).mult * (M.lens.frame B).val.mass))
      ((d - l) * (V.mult * B.val.mass) * M.lens.k) := by
  rw [mul_comm _ M.lens.k, ← mul_assoc M.lens.k, mul_sub,
    ← M.lens.time_eq, ← M.lens.time_eq]
  exact (route_mass e B).mul' _

/-- Conditions for warm blend, interpreted name-by-name on support filter. -/
structure Colorfast (M : Loom P Q) (g : ∀ i, Paint σ t (T i)) : Prop where
  refined {a} (x : σ.V a) : ∀ᶠ i in M.mix.support, ((g i).glyph x).Refined
  budget {a} (x : σ.V a) : Budgeted M (fun i => (g i).glyph x) (fun i => (T i).mult)
  ink (p : t.good) {a} (x : σ.S a) : ∀ᶠ i in M.mix.support,
    ((g i).ink p x).For .full ((g i).glyph (σ.sv x))
  flat (p : t.good) {a} (x : σ.H a) : ∀ᶠ i in M.mix.support, ((g i).ink p (σ.hs x)).Flat .full
  backed {a} (x : σ.H a) : ∀ᶠ i in M.mix.support, ((g i).glyph (σ.hv x)).Backed .full

namespace Wash

variable {s : M.Spins} {e : M.Route T V} {g : ∀ i, Paint σ t (T i)} {G : Paint σ t V}
  {K : ℝ}

lemma exists_wash (hL : t.L ≤ L) (h : w.Good) (s : M.Spins) (e : M.Route T V)
    (hK : ∀ᶠ i in M.mix.support, (T i).mult ∈ Set.Icc 0 K)
    (hc : Colorfast M g) : ∃ G, Wash w s e g G := by
  choose y hy using fun (a) (x : σ.V a) =>
    (hc.budget x).weave hL h (e.array s a) hK (hc.refined x)
  exact ⟨⟨y _,fun p {a} x => dye w (e.array s a) (fun i => (g i).ink p x)⟩, hy _, by intros; rfl⟩

variable (hg : Wash w s e g G)
include hg

lemma warm (h : w.Good)
    (hK : ∀ᶠ i in M.mix.support, (T i).mult ∈ Set.Icc 0 K)
    (hn : ∀ a u, 0 ≤ u → ((V.array a).T u).Neutral)
    (hc : Colorfast M g) : G.Warm .full where
  pure x := (hg.glyph x).pure h.toExact ((hc.refined x).mono fun i hi => hi.toPure)
  cheap x := (hg.glyph x).cheap h e.mult hK (hc.budget x)
  for_ink p _ x := by rw [← hg.ink]; exact (hg.glyph _).ink h (hc.ink p x)
  flat p _ x := by rw [← hg.ink]; exact dye_flat h.toExact _ (hc.flat p x)
  backed x := (hg.glyph _).backed h (hn _) (hc.backed x)

variable {n : ℕ} {a : Fin n → Mat}

lemma gen_sum (h : w.Exact) (B : t.Frame L) (u)
    (f : Fin n → ℝ) (r : ∀ j, PPTerm σ.V (a j)) :
    M.mix.has
      (fun i => ∑ j, f j * rk ((g i).gen (M.lens.frame B) (M.lens.width u) (r j)))
      (∑ j, f j * rk (G.gen B u (r j))) :=
  Mix.has.sum Finset.univ (fun j => (h.rank (hg.gen h B u (r j))).mul' (f j))

lemma joint_sum (h : w.Exact) (hw : SameWeight M) (B : t.Frame L) (u)
    (p : t.good) {l d} (hl : l ≤ d) (f : Fin n → ℝ) (r : ∀ j, PPTerm σ.Local (a j)) :
    M.mix.has
      (fun i => ∑ j, f j * ((P i).place p).len ((g i).joint (M.lens.frame B)
        (M.lens.width u) p (M.lens.time l) (M.lens.time d) (r j)).obj)
      ((∑ j, f j * (Q.place p).len (G.joint B u p l d (r j)).obj) * M.lens.k) := by
  rw [Finset.sum_mul]
  refine Mix.has.sum _ (fun j => ?_)
  rw [← hg.joint h _ _ _ hl, mul_assoc]
  exact (hw.len h p hl _ _).mul' _

lemma record (h : w.Good) (hw : SameWeight M)
    (hK : ∀ᶠ i in M.mix.support, (T i).mult ∈ Set.Icc 0 K)
    {k} (hk : ∀ᶠ i in M.mix.support, k ∈ (g i).record .full) : k ∈ G.record .full := by
  cases k with
  | pay _ _ x => exact (hg.glyph x).pays h e.mult hK hk
  | split => exact hg.split h hk
  | gen f r c =>
    intro B hB
    have ht := hg.gen_sum h.toExact B 0 f r
    rw [M.lens.width_zero] at ht
    exact ht.le ((route_mass e B).mul' c) (hk.mono fun i hi =>
      hi _ ((M.lens.len _).trans hB))
  | joint p f r c =>
    intro B hB l d hl
    have ht := hg.joint_sum h.toExact hw B 0 p hl.le f r
    rw [M.lens.width_zero] at ht
    apply le_of_mul_le_mul_right _ M.lens.kpos
    rw [mul_assoc c]
    exact ht.le ((route_weight e B l d).mul' c) (hk.mono fun i hi =>
      hi _ ((M.lens.len _).trans hB) _ _ (by
        rw [M.lens.time_eq, M.lens.time_eq]
        exact mul_lt_mul_of_pos_left hl M.lens.kpos))

end Wash

lemma Glyph.Pays.mono {y : Glyph t V} {z} {r ε ε' c c'}
    (h : y.Pays z r ε c) (hr : 0 ≤ r) (he : ε ≤ ε') (hc : c ≤ c') :
    y.Pays z r ε' c' := by
  intro B hB
  obtain ⟨x,hx,hc₀⟩ := h B hB
  have hm : Glyph.budget B.val r c ≤ Glyph.budget B.val r c' := by
    unfold Glyph.budget
    gcongr
    exact B.val.band.lower_pos.le
  refine ⟨x,hx.trans ?_,hc₀.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  · gcongr
    exact B.val.pos.le
  · cases z
    · exact sub_le_sub hm le_rfl
    · exact hm

lemma Budgeted.finite [Finite ι] (M : Loom P Q) (x : ∀ i, Glyph t (T i)) {r}
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, (x i).Cheap .full (r i)) :
    Budgeted M x r := by
  intro ε hε
  choose c h using fun i => hc i _ hε
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, .of_forall fun i => (h i).mono (hr i) le_rfl (hd (Set.mem_range_self i))⟩

lemma Colorfast.of_warm (M : Loom P Q) {g : ∀ i, Paint σ t (T i)}
    (hr : ∀ {a} (x : σ.V a), ∀ᶠ i in M.mix.support, ((g i).glyph x).Refined)
    (hb : ∀ {a} (x : σ.V a), Budgeted M (fun i => (g i).glyph x) (fun i => (T i).mult))
    (hw : ∀ᶠ i in M.mix.support, (g i).Warm .full) :
    Colorfast M g where
  refined := hr
  budget := hb
  ink p _ x := hw.mono fun _ hi => hi.for_ink p x
  flat p _ x := hw.mono fun _ hi => hi.flat p x
  backed x := hw.mono fun _ hi => hi.backed x

lemma Colorfast.finite [Finite ι] (M : Loom P Q) {g : ∀ i, Paint σ t (T i)}
    (hr : ∀ i {a} (x : σ.V a), ((g i).glyph x).Refined)
    (hp : ∀ i, 0 ≤ (T i).mult) (hw : ∀ i, (g i).Warm .full) :
    Colorfast M g :=
  .of_warm M (fun x => .of_forall fun i => hr i x)
    (fun x => .finite _ _ hp (fun i => (hw i).cheap x)) (.of_forall hw)

end OAI.NumberTheory.Langlands.GaloisReciprocity
