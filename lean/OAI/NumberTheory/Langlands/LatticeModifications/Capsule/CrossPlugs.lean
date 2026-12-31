module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Chimes

/-!
# Radio through Cartesian products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open scoped Ac Classical
open Depths
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : I → Type*}
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {S : Set (Σ i, X i)} {T : Set (Σ i, Y i)} {R : Set (Σ i, Z i)}
  {e : Aerial.Pairing x.aerial y.aerial z.aerial}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {hx : x.Valid U} {hy : y.Valid U} {v : Viewport U}
  {h : ℝ} {a : x.aerial.Pic v} {b : y.aerial.Pic v}

/-- Uniform realization of Cartesian pairs. -/
def plug (f : ∀ i, X i → Y i → Z i) (p : ∀ i, Finset (X i)) (q : ∀ i, Finset (Y i)) (i) :=
  ((p i) ×ˢ (q i)).image (Function.uncurry (f i))

variable {f : ∀ i, X i → Y i → Z i}
    (pair : ∀ᶠ i in U.f, ∀ a b, ⟨i, a⟩ ∈ S → ⟨i, b⟩ ∈ T →
      ⟨i, f i a b⟩ ∈ R ∧ PairCut (x := x) (y := y) (z := z) e i a b (f i a b))
    (mass : ∀ᶠ i in U.f, z.mass i = x.mass i * y.mass i)
include pair mass

omit [Serre.Available] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] in
lemma plug_ok {p q} (px : x.ListOK U S p) (qy : y.ListOK U T q) :
    z.ListOK U R (plug f p q) where
  sub := by
    filter_upwards [pair, px.sub, qy.sub] with i hi sx sy _ h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, b⟩ := Finset.mem_product.mp hw
    exact (hi _ _ (sx _ a) (sy _ b)).1
  card := by
    obtain ⟨K, hK⟩ := px.card
    obtain ⟨L, hL⟩ := qy.card
    refine ⟨K * L, ?_⟩
    filter_upwards [hK, hL, mass] with i hK hL hm
    have hi : (plug f p q i).card ≤ (p i).card * (q i).card :=
      Finset.card_image_le.trans_eq (Finset.card_product ..)
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (z.mass_pos i).le)
    have hu : z.unit i = x.unit i * y.unit i := e.unit i
    rw [Nat.cast_mul, hm, mul_mul_mul_comm, hu, mul_mul_mul_comm K]
    exact mul_le_mul hK hL
      (mul_nonneg (Nat.cast_nonneg _) (y.mass_pos i).le)
      (le_trans (mul_nonneg (Nat.cast_nonneg _) (x.mass_pos i).le) hK)

lemma plug_quote (hx : x.Valid U) (hy : y.Valid U) (hh : 0 ≤ h)
    {p q} (px : x.Quote v S h a p) (qy : y.Quote v T h b q) :
    z.Quote v R h (e.cross v h a b) (plug f p q) := by
  obtain ⟨_, xk⟩ := px.toListOK.rated hx v hh
  obtain ⟨_, yk⟩ := qy.toListOK.rated hy v hh
  refine ⟨plug_ok pair mass px.toListOK qy.toListOK,
    (e.shows_raw xk yk px.shows qy.shows).congr ?_⟩
  filter_upwards [v.wide h, px.sub, qy.sub, pair] with i hw sx sy hp
  let t := v.width i * h
  have ht := mul_nonneg (v.width_pos i).le hh
  let prod (w : X i × Y i) := facet t (x.item v i w.1 h) (y.item v i w.2 h)
  have eq : facet t (x.trays v p h i) (y.trays v q h i) =
      ((p i) ×ˢ (q i)).sup prod := by
    have hx a : Killed t (x.item v i a h).obj := killed_genTail ht hw le_rfl _
    have hy a : Killed t (y.item v i a h).obj := killed_genTail ht hw le_rfl _
    unfold trays
    rw [facet_finSup_left (v.W_pos i).le (fun a _ => hx a)
      (killed_cut_finSup (fun a _ => hy a)), Finset.sup_product_left]
    exact Finset.sup_congr rfl fun a _ =>
      facet_finSup_right (v.W_pos i).le (hx a) (fun b _ => hy b)
  let g : Sb (win (v.W i) (x.bundle i ⊗ₒ y.bundle i)) ≃o Sb (win (v.W i) (z.bundle i)) :=
    ((win (v.W i)).iso (e.iso i)).sub
  change g (facet t _ _) = (plug f p q i).sup _
  rw [eq, map_finset_sup, plug, Finset.sup_image]
  refine Finset.sup_congr rfl fun w hw' => ?_
  obtain ⟨a, b⟩ := Finset.mem_product.mp hw'
  exact (hp _ _ (sx _ a) (sy _ b)).2.item hh hw

lemma plug_chimes {p q} (hh : 0 ≤ h)
    (ha : x.aerial.Film v h a) (pa : x.Sold hx v S h a)
    (hb : y.aerial.Film v h b) (pb : y.Sold hy v T h b)
    (xa : x.Chimes v S h p a) (yb : y.Chimes v T h q b) :
    z.Chimes v R h (Set.image2 (plug f) p q) (e.cross v h a b) := by
  constructor
  · rintro _ ⟨j, hj, k, hk, rfl⟩
    exact plug_ok pair mass (xa.ok j hj) (yb.ok k hk)
  intro ε he
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  let δ := ε / (s+r+1)
  have h : 0 < s+r+1 := by linarith [hr.nonneg, hs.nonneg]
  have d : 0 < δ := div_pos he h
  obtain ⟨_, j, _, px, xp⟩ := xa.approx _ d
  obtain ⟨_, k, _, qy, yq⟩ := yb.approx _ d
  refine ⟨_, ⟨_, j, _, k, rfl⟩, _, plug_quote pair mass hx hy hh px qy,
    lt_of_le_of_lt (e.gap_bound hr hs
      (hr.film.sub (px.le pa.covers)) (hs.film.sub (qy.le pb.covers))) ?_⟩
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right xp.le hs.nonneg)
    (mul_le_mul_of_nonneg_left yq.le hr.nonneg)) ?_
  have : δ * (s+r+1) = ε := div_mul_cancel₀ _ h.ne'
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
