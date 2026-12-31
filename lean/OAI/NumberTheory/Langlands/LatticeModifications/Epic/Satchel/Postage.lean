module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Sort
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.CartRevenue
public import OAI.NumberTheory.Langlands.LatticeModifications.FacetTail
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Tiling

/-!
# Revenue from product pairing
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel

open CategoryTheory.Langlands
open Filter
open scoped Ac

section One

variable [GenericKit.{0}] {A : Ac.{0}} [Abel A] [TauDepth A] [Measured A]
  [LengthComplete A]

private lemma tail_raise {w r s : ℝ} {B : FB A} (le : r ≤ s) (S : Sb (gen _ B)) :
    genTail w r S ≤ genTail w s S := by
  have cap {X : A} (t : ℝ) (p : Sb X) : (tau t X).push p ≤ p := by
    rw [← p.range_incl, ← Mor.range_seq, ← tau_nat]
    exact Mor.range_seq_le ..
  rcases le_total w s with h|h
  · rw [genTail_of_ge h]
    exact cap _ _
  · simpa only [lower_genTail h (sub_nonneg.mpr le), sub_sub_cancel] using
      cap (s-r) (genTail w s S)

variable [LocalCore A] [SemTensor A] [TailTensor A] [StarTensor A]
  [WindowTensor A] [Subsingleton (Eval A)]
  {B D T : FB A} {w : ℝ}

private lemma length_receipt (hw : 0 ≤ w)
    (x : Sb (win w B)) (y : Sb (win w D))
    (K : Sb (gen _ B)) (L : Sb (gen _ D)) :
    rk L * rk (x ⊓ genRed w K) + rk K * rk (y ⊓ genRed w L) - w * rk K * rk L ≤
      rk (facet w x y) := by
  exact (length_minor_receipt hw _ _ K L).trans <|
    (len A).sb_mono (facet_le _ ((killed_win ..).sub _) ((killed_win ..).sub _)
      inf_le_left inf_le_left)

private lemma receipt (hw : 0 ≤ w)
    {f : Mor (B ⊗ₒ D) T} (hf : f.IsIso)
    {α β γ : Type*} {l : Finset α} {k : Finset β} {p : Finset γ}
    (x : α → Sb (gen _ B)) (y : β → Sb (gen _ D)) (z : γ → Sb (gen _ T))
    (r : α → ℝ) (s : β → ℝ) (t : γ → ℝ)
    (hr : ∀ i ∈ l, r i ≤ w) (hs : ∀ j ∈ k, s j ≤ w)
    (cover : ∀ i ∈ l, ∀ j ∈ k, ∃ h ∈ p,
      ((gen _).map f).push ((x i).tensor (y j)) ≤ z h ∧ r i + s j - w ≤ t h)
    (K : Sb (gen _ B)) (L : Sb (gen _ D)) :
    rk L * rk (l.sup (fun i => genTail w (r i) (x i)) ⊓ genRed w K) +
      rk K * rk (k.sup (fun j => genTail w (s j) (y j)) ⊓ genRed w L) - w * rk K * rk L ≤
      rk (p.sup (fun h => genTail w (t h) (z h))) := by
  refine (length_receipt hw _ _ K L).trans ?_
  refine ((len A).sb_push_monic ((win w).map_isIso hf).monic _).ge.trans <| (len A).sb_mono ?_
  rw [facet_finSup_genTail hw le_rfl hr hs, Mor.push_le_iff]
  refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
  obtain ⟨h,hh,a,b⟩ := cover i hi j hj
  rw [← Mor.push_le_iff, ← genTail_push hf.strictMono]
  exact (genTail_mono _ _ a).trans ((tail_raise b _).trans (Finset.le_sup
    (f := fun h => genTail w (t h) (z h)) hh))

end One

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

variable {U : UFrame I} {X : Satchel C} {Y : Satchel C} {Z : Satchel C}
variable {R : X.S → Y.S → Z.S → Prop}
variable {a : X.S → ℝ} {b : Y.S → ℝ} {c : Z.S → ℝ}

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]

lemma Pairs.opens
    (pair : Pairs U X Y Z R) (cart : Cart U X Y Z)
    (fee : ∀ x y z, R x y z → a x + b y ≤ c z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (al : ∀ i, a i ≤ s) (bl : ∀ i, b i ≤ t) :
    Opens U X Y Z (fun i => Z.s.width i * (s+t))
        (fun x => a x + t) (fun y => b y + s) c := by
  intro n m
  obtain ⟨q,hq⟩ := pair n m
  refine ⟨q,?_⟩
  filter_upwards [hq,cart.width] with i hp hw l k xl yk
  obtain ⟨f,hf,ff⟩ := hp
  obtain ⟨p,sub,size,cover⟩ := sort (l i) (k i) (Z.s.tier i q) _ (fun x hx y hy =>
    ff x (xl x hx) y (yk y hy))
  refine ⟨p,sub,size,fun K L => ?_⟩
  have w := (Z.s.width_pos i).le
  refine receipt (mul_nonneg w (add_nonneg hs ht)) hf (X.c.cut i) (Y.c.cut i)
    (Z.c.cut i)
    (fun x => X.s.width i * (a (X.s.tag i x) + t))
    (fun y => Y.s.width i * (b (Y.s.tag i y) + s))
    (fun z => Z.s.width i * c (Z.s.tag i z)) ?_ ?_ ?_ K L
  · intro x _
    rw [hw.1]
    exact mul_le_mul_of_nonneg_left (add_le_add (al _) le_rfl) w
  · intro y _
    rw [hw.2, add_comm s t]
    exact mul_le_mul_of_nonneg_left (add_le_add (bl _) le_rfl) w
  · intro x hx y hy
    obtain ⟨z,hz,r,g⟩ := cover x hx y hy
    refine ⟨z,hz,g,?_⟩
    rw [hw.1,hw.2, ← mul_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left ((le_of_eq (by ring)).trans (fee _ _ _ r)) w

open Mirror
variable {g : I → Gear} {B D E : ∀ i, (g i).N}
variable {x : Shipment g B X.c} {y : Shipment g D Y.c} {z : Shipment g E Z.c}

/-- Revenue from pairing offers. -/
theorem Pairs.revenue
    (pair : Pairs U X Y Z R) (cart : Cart U X Y Z)
    (fee : ∀ x y z, R x y z → a x + b y ≤ c z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (al : ∀ i, a i ≤ s) (bl : ∀ i, b i ≤ t)
    (deep : (z.crate Z.s U).Deep (s+t))
    (hc : 0 ≤ c)
    (cl : ∀ i, c i ≤ s+t)
    {r r' : ℝ} (fx : X.Funded U x r) (fy : Y.Funded U y r')
    (ok : (z.crate Z.s U).Healthy) :
    r'*(x.crate X.s U).value a + r*(y.crate Y.s U).value b ≤
      (z.crate Z.s U).value c :=
  Satchel.revenue cart hs ht deep ha hb hc al bl cl (Eventually.of_forall fun _ => rfl)
    (pair.opens cart fee hs ht al bl) fx fy ok

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel
