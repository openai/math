module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Cast
public import OAI.NumberTheory.Langlands.WeightMonodromy.Digits

/-!
# Residues and projections

Projection after a residue reads the multiplied literal on the smaller tile.
Additional lemmas to factor and compare the maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open ArithmeticGeometry.Langlands ArithmeticIntersections

open NumberField Fold
open scoped Ac

variable {K : GField}

lemma growth_natCast {m : ℕ → ℕ} {r : ℝ} (h : Speed (fun j => m j) r) {X : ℕ → Type} :
    Growth (fun j (_ : X j) => (m j : 𝓞 K)) r := by
  refine ⟨_, h, fun j _ => ?_⟩
  have he := House.house_ratCast (K := K) (m j)
  change house (algebraMap (𝓞 K) K (m j)) ≤ _
  simpa using he.le

namespace Port

variable (a b : Port K)

/-- Cell map reducing to a smaller port. -/
def descend (h : ∀ j, a.ideal j ≤ b.ideal j) (j : ℕ) : a.cell j →+* b.cell j :=
  Ideal.Quotient.factor (h j)

lemma descend_red (h : ∀ j, a.ideal j ≤ b.ideal j) (j x) :
    a.descend b h j (a.red j x) = b.red j x :=
  Ideal.Quotient.factor_mk (h j) _

/-- Cell map multiplying by a scalar under a divisibility condition. -/
def shift (z : ℕ → 𝓞 K)
    (h : ∀ j x, x ∈ a.ideal j → z j * x ∈ b.ideal j) (j : ℕ) :
    a.cell j →+ b.cell j :=
  QuotientAddGroup.lift (a.ideal j).toAddSubgroup
    ((b.red j).toAddMonoidHom.comp (AddMonoidHom.mulLeft (z j)))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (h j x hx))

lemma shift_red (z : ℕ → 𝓞 K) (h) (j x) :
    a.shift b z h j (a.red j x) = b.red j (z j * x) := rfl

def scalar (z : ℕ → 𝓞 K) : Mor a.row a.row :=
  a.move a (fun j => .mulLeft (a.red j (z j)))

lemma models_scalar (z : ℕ → 𝓞 K) :
    a.Models a (a.scalar z) (fun j x => a.red j (z j) * x) :=
  a.models_move a _

lemma scalar_section (z : ℕ → 𝓞 K) (h : ∀ j, IsUnit (a.red j (z j))) :
    ∃ g, g ≫ₐ a.scalar z = aid _ := by
  choose u hu using h
  let g (j) := AddMonoidHom.mulLeft (↑(u j)⁻¹ : a.cell j)
  refine ⟨a.move a g, ((a.models_scalar z).comp (a.models_move a g)).eq_of
    (Models.id _) (fun j x => ?_)⟩
  rw [← hu]
  change (↑(u j)⁻¹ : a.cell j) * (↑(u j) * x) = x
  rw [← mul_assoc, Units.inv_mul, one_mul]

variable {a}

lemma Display.scalar (d : a.Display) (z : ℕ → 𝓞 K) :
    d.arrow a z = a.scalar z :=
  (d.models a z).eq_of (a.models_scalar z) (fun j x => by rw [map_mul, d.red])

lemma Display.scalar_arrow (d : a.Display) (z w : ℕ → 𝓞 K) :
    b.scalar z ≫ₐ d.arrow b w = d.arrow b (z * w) :=
  ((d.models ..).comp (b.models_scalar z)).eq_of (d.models ..)
    (fun j x => by rw [Pi.mul_apply, mul_assoc, ← map_mul])


lemma Display.arrow_scalar (d : a.Display) (z w : ℕ → 𝓞 K)
    (hg : Growth (fun j (_ : a.cell j) => z j) 0) :
    d.arrow b w ≫ₐ a.scalar z = d.arrow b (z * w) := by
  rw [← d.scalar, d.comp, mul_comm]
  simpa only [zero_add] using hg.mul d.growth

end Port

variable (K) (p : Nat.Primes) {D D' : ℝ} {δ : Digits}

lemma cut_growth (h : Desk.Cut D D' δ) :
    Growth (fun j x => (δ.factor j : 𝓞 K) * literal K p D' j x) (tile K p D).width := by
  have hs : Speed (fun j => δ.factor j) δ.total :=
    ⟨fun j => Nat.cast_pos.mpr (δ.factor_pos j), Digits.tendsto_factor h.widths⟩
  apply ((growth_natCast hs).mul (growth_literal ..)).mono
  rw [tile_width, max_eq_left h.nonneg_left, max_eq_left h.nonneg, add_comm]
  exact h.le

lemma residue_project (h : Desk.Cut D D' δ) (b : Port K) :
    residue K p D b ≫ₐ project K p D D' δ =
      castDual K p D' b (fun j => δ.factor j) := by
  have he := (tileDisplay K p D').comp _ (tileDisplay K p D) b 1 (cut_growth K p h)
  rw [one_mul] at he
  exact he

lemma project_zero (D D' : ℝ) : project K p D D' 0 = residue K p D' (tile K p D) := by
  simp [project, residue]

lemma project_zero_project (h : Desk.Cut D D' δ) (W : ℝ) :
    project K p W D 0 ≫ₐ project K p D D' δ = project K p W D' δ := by
  rw [project_zero]
  exact residue_project K p h _

lemma scalar_castDual (D : ℝ) (b : Port K) (z w : ℕ → 𝓞 K) :
    b.scalar z ≫ₐ castDual K p D b w = castDual K p D b (z * w) :=
  (tileDisplay ..).scalar_arrow b z w

lemma scalar_residue (D : ℝ) (b : Port K) (z : ℕ → 𝓞 K) :
    b.scalar z ≫ₐ residue K p D b = castDual K p D b z := by
  change _ ≫ₐ castDual K p D b 1 = _
  rw [scalar_castDual, mul_one]

lemma tile_ideal_mono {D D' : ℝ} (le : D ≤ D') (j) :
    (tile K p D').ideal j ≤ (tile K p D).ideal j := by
  rw [tile_ideal, tile_ideal, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ (tileDepth_mono p le j)


lemma tile_coprime (D : ℝ) (n : ℕ) (h : Nat.Coprime p n) (j) :
    IsUnit ((tile K p D).red j (n : 𝓞 K)) := by
  let b := tile K p D
  let m := (tileModulus p D j : ℕ)
  have hc : Nat.Coprime n m := h.symm.pow_right _
  have hr : (m : b.cell j) = 0 := OKMod.natCast_self K (tileModulus p D j)
  have hi : IsCoprime (n : b.cell j) m := by
    simpa using hc.isCoprime.map (Int.castRingHom (b.cell j))
  rw [map_natCast]
  exact hi.isUnit_of_dvd (hr ▸ dvd_zero _)

lemma tile_scalar_section (D : ℝ) (m : ℕ → ℕ) (h : ∀ j, Nat.Coprime p (m j)) :
    ∃ g, g ≫ₐ (tile K p D).scalar (fun j => m j) = aid _ :=
  Port.scalar_section _ _ (fun j => tile_coprime K p D _ (h j) j)

variable {K}

lemma Port.scalar_nat_section (a : Port K) {n : ℕ} (hn : 0 < n) :
    ∃ g, g ≫ₐ a.scalar (fun _ => n) = aid _ := by
  obtain ⟨q, lt, hq⟩ := Nat.exists_infinite_primes (n+1)
  let q' : Nat.Primes := ⟨q, hq⟩
  have hc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn lt)
  let b := tile K q' a.width
  obtain ⟨d⟩ := a.has_display
  obtain ⟨e⟩ := b.has_display
  let z : ℕ → 𝓞 K := fun _ => n
  obtain ⟨g, hg⟩ : ∃ g, g ≫ₐ b.scalar z = aid _ :=
    tile_scalar_section _ _ _ _ (fun _ => hc)
  have he : d.arrow b 1 ≫ₐ a.scalar z = b.scalar z ≫ₐ d.arrow b 1 := by
    rw [d.scalar_arrow, d.arrow_scalar]
    exact growth_natCast (Speed.const (Nat.cast_pos.mpr hn))
  refine ⟨e.arrow a 1 ≫ₐ g ≫ₐ d.arrow b 1, ?_⟩
  change _ ≫ₐ a.scalar z = _
  rw [Mor.seq_assoc, Mor.seq_assoc, he, ← Mor.seq_assoc g, hg, Mor.aid_seq]
  exact d.comp_one_id e (by simp [b])

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
