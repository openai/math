module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.RectPaid
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelList

/-!
# Pairing sales

An exact Cartesian rectangle sells through common width if both factors
sell and have bounded slopes at that width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open scoped Ac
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

variable (Rct : Rectangle x y z U e S T R)
include Rct

lemma Rectangle.quote (hx : x.Valid U) (hy : y.Valid U) (hh : 0 ≤ h)
    {p q} (px : x.Quote v S h a p) (qy : y.Quote v T h b q) :
    ∃ l, z.Quote v R h (e.cross v h a b) l := by
  obtain ⟨_, xk⟩ := px.toListOK.rated hx v hh
  obtain ⟨_, yk⟩ := qy.toListOK.rated hy v hh
  have shows := e.shows_raw xk yk px.shows qy.shows
  let f := e.raw v h (x.trays v p h) (y.trays v q h)
  let good (i : I) (l : Finset (Z i)) :=
    l.card ≤ (p i).card * (q i).card ∧ (∀ k ∈ l, (⟨i, k⟩ : Σ i, Z i) ∈ R) ∧
      f i = l.sup (fun k => z.item v i k h)
  let l (i : I) := Classical.epsilon (good i)
  have ex : ∀ᶠ i in U.f, good i (l i) := by
    filter_upwards [v.wide h, px.sub, qy.sub, Rct.pair] with i hw hx hy hp
    apply Classical.epsilon_spec
    have hh' := mul_nonneg (v.width_pos i).le hh
    refine enamel_sample (e.iso i) (v.W_pos i).le (p i) (q i)
      (fun j => x.item v i j h) (fun g => y.item v i g h) _
      (fun j _ => killed_genTail hh' hw le_rfl _) (fun g _ => killed_genTail hh' hw le_rfl _) _
      (fun j hj g hg => ?_)
    obtain ⟨k, hk, cut⟩ := hp j g (hx _ hj) (hy _ hg)
    exact ⟨k, hk, cut.item hh hw⟩
  refine ⟨l, ⟨?_, ex.mono fun _ hi => hi.2.1⟩, shows.congr (ex.mono fun _ hi => hi.2.2)⟩
  obtain ⟨K, hK⟩ := px.card
  obtain ⟨L, hL⟩ := qy.card
  refine ⟨K * L, ?_⟩
  filter_upwards [ex, hK, hL, Rct.mass] with i hi hK hL hm
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.1) (z.mass_pos i).le)
  have hu : z.unit i = x.unit i * y.unit i := e.unit i
  rw [Nat.cast_mul, hm, mul_mul_mul_comm, hu, mul_mul_mul_comm K]
  exact mul_le_mul hK hL
    (mul_nonneg (Nat.cast_nonneg _) (y.mass_pos i).le)
    (le_trans (mul_nonneg (Nat.cast_nonneg _) (x.mass_pos i).le) hK)

lemma Rectangle.sell [U.CI] (hz : z.Valid U) (hh : 0 ≤ h)
    (ha : x.aerial.Film v h a) (pa : x.Sold hx v S h a)
    (hb : y.aerial.Film v h b) (pb : y.Sold hy v T h b) :
    z.Sold hz v R h (e.cross v h a b) := by
  refine (Rct.paid hz hh ha pa.covers hb pb.covers).sold fun ε he => ?_
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  let δ := ε / (s+r+1)
  have h : 0 < s+r+1 := by linarith [hr.nonneg, hs.nonneg]
  have d : 0 < δ := div_pos he h
  obtain ⟨_, _, px, xp⟩ := pa.approx d
  obtain ⟨_, _, qy, yq⟩ := pb.approx d
  obtain ⟨_, lz⟩ := Rct.quote hx hy hh px qy
  refine ⟨_, _, lz, lt_of_le_of_lt (e.gap_bound hr hs
    (hr.film.sub (px.le pa.covers)) (hs.film.sub (qy.le pb.covers))) ?_⟩
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right xp.le hs.nonneg)
    (mul_le_mul_of_nonneg_left yq.le hr.nonneg)) ?_
  have : δ * (s+r+1) = ε := div_mul_cancel₀ _ h.ne'
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
