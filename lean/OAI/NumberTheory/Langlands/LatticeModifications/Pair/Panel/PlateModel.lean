module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Plate.PlateLace
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.Price.IntegralBasic

/-!
# Integer raster as a model

Convert mesh accuracy to all screen estimates. Virtual phase bounds
for an observation here are just true phase bounds on the
coefficient at every point comprising the observation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel

open Probe DG Plate

variable {ι : Type} {d : ι → ℕ} {p : Panel d} {b : Budget} {z : ι → ℂ}

/-- Given a box rooted at x, this label observes the box with
every point represented at least n times. -/
structure Over (b : Budget) (l : p.Label) (x : ι → ℤ) (n : ℕ) : Prop where
  pos : 0 < n
  inside (i) : (entry b l i).val ∈ box d x
  onto (y) : y ∈ box d x →
    ∃ e : Fin n ↪ Index b l, ∀ i, (entry b l (e i)).val = y

lemma over_box (p : Panel d) (b : Budget) (pos : 0 < b.repeatBox) :
    Over (p := p) b .box p.lo b.repeatBox where
  pos := pos
  inside i k := ⟨(i.1.val.property k).1, i.1.property k⟩
  onto y h := by
    let x : p.L := ⟨⟨y,fun i => ⟨(h i).1, (h i).2.trans (p.fits i)⟩⟩, fun i => (h i).2⟩
    exact ⟨⟨fun i => (x,i), fun _ _ e => (Prod.mk.inj e).2⟩,fun _ => rfl⟩

@[expose] public def headRight (p : Panel d) (i : ι) : ℤ :=
  p.hi i - d i

lemma over_right (p : Panel d) (b : Budget) :
    Over (p := p) b .right p.headRight 1 where
  pos := Nat.zero_lt_one
  inside x i := by
    change p.hi i - d i ≤ x.val.val i ∧ _
    exact ⟨sub_le_iff_le_add.mpr (x.property i),
      (x.val.property i).2.trans (by simp [headRight])⟩
  onto y h := by
    let x : p.R :=
      ⟨⟨y,fun i => ⟨(le_sub_iff_add_le.mpr (p.fits i)).trans (h i).1,
        (h i).2.trans (by simp [headRight])⟩⟩, fun i => sub_le_iff_le_add.mp (h i).1⟩
    exact ⟨⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩,fun _ => rfl⟩

variable [Fintype ι]

public abbrev drift : ℝ := 1/1000

/-- The left box is sufficiently far left and the right sufficiently far right. -/
public structure Framed (p : Panel d) (z : ι → ℂ) : Prop where
  upper : z ∈ Probe.upper
  left (x) : x ∈ box d p.lo → Probe.left d z (realInt x) + drift ≤ 1/100
  right : Probe.right d z (realInt p.headRight) + drift ≤ 1/100

structure Escrow (p : Panel d) (b : Budget) (z : ι → ℂ) (cost : ℝ → ℝ)
    (R : ℝ) : Prop extends Framed p z where
  near (x : p.Point) : Near z x.val R
  positive : 0 < cost R
  repeatBox : 0 < b.repeatBox
  repeats : cost R ≤ 1/1000 * b.repeatBox
  K : cost R ≤ b.K
  card (l : p.Label) : Nat.card (Index b l) * cost R ≤ b.K
  depth : dim d + drift ≤ b.depth

lemma Framed.escrow (h : Framed p z) {cost : ℝ → ℝ} (hc : ∀ R, 0 < cost R) :
    ∃ b R, Escrow p b z cost R := by
  obtain ⟨R,hR⟩ := (Set.finite_range
    (fun w : p.Point × ι => max |(z w.2).re + w.1.val w.2| (z w.2).im)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (1000 * cost R)
  obtain ⟨m,hm⟩ := exists_nat_gt (dim d + drift)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun l : p.Label =>
    Nat.card (Index ⟨n,m,0⟩ l) * cost R)).bddAbove
  refine ⟨⟨n,m,max K (cost R)⟩,R,h,?_,hc R,?_,?_,le_max_right ..,?_,hm.le⟩
  · intro x i
    exact max_le_iff.mp (hR ⟨(x,i),rfl⟩)
  · change 0 < n
    exact_mod_cast (by linarith [hc R] : (0:ℝ) < n)
  · change _ ≤ _ * (n:ℝ)
    linarith
  · intro l
    have := le_max_of_le_left (c := cost R) (hK (Set.mem_range_self l))
    cases l <;> exact this

variable {A : DGCat.{0}} [Stable A] {E : Ac.{0}} [Abel E] [Measured E]
    {H : AF A.triCat.ac E} {P : Price A.triCat} (h : P.Zeroth H)

local notation "Δ" => tests ℤ d A
local notation "vv" => Screen.view (Raster.screen (raw p H) b)
local notation "D" => DGCat.triCat (cat ℤ d A)

include h

variable {s : ℝ} {l : p.Label} {X : (cat ℤ d A).triCat}

lemma label_above : Above (vv l) s X ↔ ∀ i, P.Ge s ((Δ (entry b l i).val).obj X) :=
  ((raw p H).above b l).trans
    (forall_congr' fun i => h.ge_pre (eval_exact _ _ _ (entry b l i).val))

lemma label_below : Below (vv l) s X ↔ ∀ i, P.Low s ((Δ (entry b l i).val).obj X) :=
  ((raw p H).below b l).trans
    (forall_congr' fun i => h.low_pre (eval_exact _ _ _ (entry b l i).val))

lemma label_total (l : p.Label) (X : D) :
    total (vv l) X = ∑ᶠ i, P.mass ((Δ (entry b l i).val).obj X) := by
  simp_rw [total, obs, (raw p H).length, Panel.cost]
  exact (Counts.finsum fun i => h.counts_pre (eval_exact _ _ _ (entry b l i).val) X).2

variable {x : ι → ℤ} {n : ℕ} (over : Over b l x n)
include over

lemma truncates [BoxedAPI] : Truncates (vv l) := by
  intro X k
  obtain ⟨H,L,e,a,f⟩ := (BoxedAPI.boxed d A).cut x P.toCuts (k-1) X
  refine ⟨H,L,e,(label_above h).mpr (fun i => ?_),
    (label_below h).mpr fun i => f _ (over.inside i)⟩
  have hi := a _ (over.inside i)
  rw [← Int.cast_one (R := ℝ), ← Int.cast_sub] at hi
  simpa using h.integral.high_iff_ge.mp hi

omit h [Fintype ι] in
lemma Over.get (y) (hy : y ∈ box d x) : ∃ i, (entry b l i).val = y :=
  let ⟨_,e⟩ := over.onto y hy
  ⟨_,e ⟨0,over.pos⟩⟩

omit h over [Fintype ι] in
lemma corner (d : ι → ℕ) (x) : x ∈ box d x :=
  fun _ => ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _)⟩

lemma large (X : D) (y) (hy : y ∈ box d x) :
    n * P.mass ((Δ y).obj X) ≤ total (vv l) X := by
  obtain ⟨e,he⟩ := over.onto y hy
  let := Fintype.ofFinite (Index b l)
  rw [label_total h, finsum_eq_sum_of_fintype]
  calc
    _ = ∑ i, P.mass ((Δ (entry b l (e i)).val).obj X) := by simp [he]
    _ = ∑ i ∈ Finset.univ.map e, P.mass ((Δ (entry b l i).val).obj X) := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      P.mass_nonneg _

omit over

variable {Q : Price (cat ℤ d A).triCat} {cost : ℝ → ℝ} {R : ℝ}
    (esc : Escrow p b z cost R)
    (ma : MeshAccuracy d (tests ℤ d A) P Q z drift cost)
include esc ma

lemma forward (l : p.Label) : Forward Q (vv l) b.depth b.K where
  above {X s} high := (label_above h).mpr fun i =>
    fun _ hs => ma.eval_ge _ high (by
      linarith [right_le d esc.upper (realInt (entry b l i).val), esc.depth])
  below {X s} low := (label_below h).mpr fun i =>
    P.low_mono (ma.eval_low _ low) (by
      linarith [left_le d esc.upper (realInt (entry b l i).val), esc.depth])
  cost X := by
    let := Fintype.ofFinite (Index b l)
    rw [(raw p H).length, Panel.cost, finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ _ : Index b l, cost R * Q.mass X :=
        Finset.sum_le_sum fun i _ =>
          (h.length_le_mass ((Δ (entry b l i).val).obj X)).trans
            (ma.eval_mass (esc.near _) X)
      _ = (Nat.card (Index b l) * cost R) * Q.mass X := by
        simp [Nat.card_eq_fintype_card, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (esc.card l) (Q.mass_nonneg _)

include over in
lemma backward {lft rgt c : ℝ}
    (hl : left d z (realInt x) + drift ≤ lft)
    (hr : right d z (realInt x) + drift ≤ rgt)
    (hc : cost R ≤ c * n) : Backward Q (vv l) lft rgt c where
  above {X s} high := fun _ hs => ma.recover_ge (p := s) x (by
    intro y hy
    obtain ⟨i,rfl⟩ := over.get y hy
    exact (label_above h).mp high i) (by linarith)
  below {X s} low := Q.low_mono (ma.recover_low (p := s) x (by
    intro y hy
    obtain ⟨i,rfl⟩ := over.get y hy
    exact (label_below h).mp low i)) (by linarith)
  cost X := by
    have pos : 0 < (n:ℝ) := by exact_mod_cast over.pos
    have nn : 0 ≤ total (vv l) X :=
      le_trans (mul_nonneg pos.le (P.mass_nonneg _)) (large h over X x (corner d x))
    have near : Near z x R := by
      obtain ⟨i,e⟩ := over.get x (corner d x)
      exact e ▸ esc.near _
    calc Q.mass X
      _ ≤ cost R * (total (vv l) X / n) := ma.recover_mass near X (by positivity)
        (fun y hy => (le_div_iff₀' pos).mpr (large h over X y hy))
      _ ≤ (c * n) * (total (vv l) X / n) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ pos.ne']

lemma model [BoxedAPI] : ((raw p H).screen b).Model Q := by
  have L := over_box p b esc.repeatBox
  have B := over_right p b
  exact {
    cohom := (raw p H).cohom b fun x _ _ _ _ _ t => h.exact (eval_exact _ _ _ _ t)
    laced := raw_laced (fun _ _ _ _ _ t => h.exact t) b
    span := (raw p H).span b
    forward := forward h esc ma
    box := backward h L esc ma (esc.left _ (corner _ _))
      ((add_le_add_left (right_le _ esc.upper _) _).trans esc.depth) esc.repeats
    right := backward h B esc ma
      ((add_le_add_left (left_le _ esc.upper _) _).trans esc.depth) esc.right
        (by rw [Nat.cast_one, mul_one]; exact esc.K)
    box_below := fun low => (label_below h).mpr fun i =>
      P.low_mono (ma.eval_low _ low)
        (by rw [add_assoc]; exact add_le_add_right (esc.left _ (L.inside i)) _)
    box_trunc := truncates h L
    right_trunc := truncates h B
  }

omit h esc ma

/-- Budget for integer modeling. -/
public theorem Framed.fund [BoxedAPI] (frame : Framed p z) (hc : ∀ R, 0 < cost R) :
    ∃ b, (p.format b).Ok ∧
      ∀ {A : DGCat.{0}} [Stable A] {E : Ac.{0}} [Abel E] [Measured E]
        {P : Price A.triCat} {H : AF A.triCat.ac E} {Q},
        P.Zeroth H → MeshAccuracy d (tests ℤ d A) P Q z drift cost →
          ((raw p H).screen b).Model Q := by
  obtain ⟨b,_,hp⟩ := frame.escrow hc
  refine ⟨b, ok (hp.positive.trans_le hp.K) hp.repeatBox, ?_⟩
  intro A _ E _ _ P H Q h ma
  exact model h hp ma

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel
