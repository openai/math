module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Contacts
public import OAI.NumberTheory.Langlands.WeightMonodromy.Subfield
import OAI.NumberTheory.Langlands.AR.ApproachBasic
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.SubfieldSpread
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.SubfieldArith
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.SubfieldCast
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Project
import OAI.NumberTheory.Langlands.MeasureLift

/-!
# The splitting step (M:split)

Let K≤L be fields and choose isogeny coordinates (`BasisSplit`). A profile marked
at level K goes over to the mark of the pulled-back profile at level L. More precisely,
the latter is the join of the images of the former along each coordinate.

* The coefficient inclusions each take the L-mark into the K-mark (compatibility of
  rectangles at a common place).
* Thus the join contains the L-mark, since the isogeny's scalar is invertible on the
  tiled object.
* Length equality gives the converse on sufficiently wide tiles.
* Project back (cut no digits, just width restriction) to get all widths.

This avoids proving any finer identity of rectangles directly.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Ac
open NumberField
open Thick

namespace Fold

variable {V : Type} {n : V → ℝ} {R : AR n}
variable {d : Desk R} {K L : GField} {p : Nat.Primes}
variable {i : Ink d K p} {i' : Ink d L p} {h : K ≤ L}

def Desk.tileHom (d : Desk R) (p : Nat.Primes) (D : ℝ) :
    (𝓞 K →+ 𝓞 L) →+ Mor (d.tile L p D) (d.tile K p D) :=
  (d.row.mapHom _ _).comp (AddMonoidHom.mk' (onTile p D) (onTile_add p D))

lemma Desk.tileHom_id (d : Desk R) (p : Nat.Primes) (D : ℝ) :
    d.tileHom p D (.id (𝓞 K)) = aid (d.tile K p D) := by
  change d.row.map (onTile ..) = _
  rw [onTile_id, AF.map_aid]

lemma Desk.tileHom_comp (d : Desk R) (p : Nat.Primes) (D : ℝ) {M : GField}
    (g : 𝓞 L →+ 𝓞 M) (f : 𝓞 K →+ 𝓞 L) :
    d.tileHom p D (g.comp f) = d.tileHom p D g ≫ₐ d.tileHom p D f := by
  change d.row.map (onTile ..) = _
  rw [onTile_comp, AF.map_seq]
  rfl

lemma Desk.tileHom_proj (d : Desk R) (p : Nat.Primes) (D D' : ℝ) (δ : Digits)
    (f : 𝓞 K →+ 𝓞 L) :
    d.tileHom p D f ≫ₐ d.proj K p D D' δ = d.proj L p D D' δ ≫ₐ d.tileHom p D' f := by
  change d.row.map (onTile ..) ≫ₐ d.row.map _ = d.row.map _ ≫ₐ d.row.map (onTile ..)
  rw [← AF.map_seq, ← AF.map_seq, onTile_project]

lemma Desk.nsmul_epic (d : Desk R) (L : GField) (p : Nat.Primes) (D : ℝ)
    {m : ℕ} (hm : 0 < m) :
    (m • aid (R.gen (d.tile L p D))).Epic := by
  have h : onTile p D (m • AddMonoidHom.id (𝓞 L)) =
      (Thick.tile L p D).scalar (fun _ => m) := by
    apply (models_onTile ..).eq_of ((Thick.tile L p D).models_scalar _)
    intro j y
    obtain ⟨x, rfl⟩ := (Thick.tile L p D).surjective_red j y
    rw [tileAdd_red, ← map_mul]
    exact congrArg _ (nsmul_eq_mul ..)
  rw [← AF.map_aid, ← Desk.tileHom_id]
  change (m • R.gen.mapHom _ _ _).Epic
  rw [← map_nsmul, ← map_nsmul]
  change (R.gen.map (d.row.map (onTile ..))).Epic
  obtain ⟨g,hg⟩ := (Thick.tile L p D).scalar_nat_section hm
  apply Mor.Epic.of_seq (f := R.gen.map (d.row.map g))
  rw [← AF.map_seq, ← AF.map_seq, h, hg, AF.map_aid, AF.map_aid]
  exact fun x => ⟨x, by simp⟩

lemma res_mass (s : BasisSplit h) (x : StepProfile K.G) :
    (x.comap (GField.res h)).mass = s.r * x.mass := by
  have hm := x.mass_comap_mul_card _ (GField.surjective_res h)
  rw [K.card_G, L.card_G, s.deg, Nat.cast_mul] at hm
  have : 0 < (K.d : ℝ) := by exact_mod_cast K.d_pos
  apply mul_right_cancel₀ this.ne'
  rw [hm]
  ring

lemma res_cost (s : BasisSplit h) (J : Band K.G) :
    (J.comap (GField.res h)).cost = s.r * J.cost := by
  have hm := J.cost_comap_mul_card _ (GField.surjective_res h)
  rw [K.card_G, L.card_G, s.deg, Nat.cast_mul] at hm
  have : 0 < (K.d : ℝ) := by exact_mod_cast K.d_pos
  apply mul_right_cancel₀ this.ne'
  rw [hm]
  ring

lemma Ink.Under.descend (hii : i.Under i' h) (hf : R.Flat)
    (D : ℝ) (x : StepProfile K.G) (ξ : 𝓞 L) :
    (R.gen.map (d.tileHom p D (inclMul h ξ))).push
      (i'.mark D (x.comap (GField.res h))) ≤ i.mark D x := by
  obtain ⟨v, C, C', hi, hi', he⟩ := hii
  exact ((hi'.approaches D _).push hf (d.tileHom p D (inclMul h ξ))).le
    (hi.approaches D x) (he D x ξ)

lemma Ink.Under.split (hii : i.Under i' h) (hf : R.Flat)
    (hi : i.Law) (hi' : i'.Law)
    (s : BasisSplit h) {D : ℝ} (hD : 0 ≤ D) (x : StepProfile K.G) :
    i'.mark D (x.comap (GField.res h)) =
      spread R (fun j => d.tileHom p D (s.coord j)) (i.mark D x) := by
  obtain ⟨v, C, C', hC, hC', -⟩ := id hii
  let x' := x.comap (GField.res h)
  let E := max D (max (C.phase.cost x) (C'.phase.cost x'))
  have hDE : D ≤ E := le_max_left ..
  let f D j := d.tileHom p D (s.coord j)
  have wide : i'.mark E x' = spread R (f E) (i.mark E x) := by
    apply spread.recover _ (fun j => d.tileHom p E (inclMul h (s.coeff j))) s.mult
    · simp only [f, ← Desk.tileHom_comp, ← map_sum, s.total, map_nsmul, Desk.tileHom_id]
    · exact d.nsmul_epic L p E s.pos
    · exact fun j => hii.descend hf E x (s.coeff j)
    · rw [hC'.len ((le_max_right ..).trans (le_max_right ..)),
          hC.len ((le_max_left ..).trans (le_max_right ..))]
      exact res_mass s x
  have cut : Desk.Cut E D 0 := ⟨hD, le_rfl, by simpa [Digits.total] using hDE⟩
  rw [← hi'.project cut, ← hi.project cut, wide]
  exact spread.push (f E) (f D) _ _ _ (fun j => d.tileHom_proj p E D 0 (s.coord j))

open Real

lemma Ink.Under.proxy (hii : i.Under i' h) (hf : R.Flat)
    (hi : i.Law) (hi' : i'.Law) {c} (hcost : i.Proxy c)
    (D w : ℝ) (J : Band K.G) (s r m : ℝ) (hp : Ink.Params p c D w J s r m) :
    let J' := J.comap (GField.res h)
    ∃ U : Sb (R.gen (d.tile L p D)),
      (len R.G).sbDist U (i'.mark D (J'.profile w)) ≤ L.d * w * exp (-r) ∧
      -R.d _ U ≤ ↑(D * w * J'.cost + c * L.d * w ^ 2 * exp s * (m + r ^ 8) : ℝ) := by
  obtain ⟨b⟩ := basisSplit h
  let f j := d.tileHom p D (b.coord j)
  obtain ⟨U, he, hg⟩ := hcost D w J s r m hp
  refine ⟨spread R f U, ?_, ?_⟩
  · have eq := hii.split hf hi hi' b hp.D_nonneg (J.profile w)
    change i'.mark D ((J.comap _).profile w) = _ at eq
    rw [eq, b.deg, Nat.cast_mul, mul_assoc _ (K.d : ℝ), mul_assoc]
    exact (spread.dist ..).trans (mul_le_mul_of_nonneg_left he (by positivity))
  · rw [EReal.neg_le, ← EReal.coe_neg] at hg ⊢
    refine le_trans ?_ (spread.degree hf _ _ hg)
    rw [b.deg, res_cost b, Nat.cast_mul]
    apply le_of_eq
    congr 1
    ring

public theorem Ink.coarseProxy_of_subfields (hf : R.Flat) (hi' : i'.Law) {c}
    (h : ∀ K (h : K ≤ L), ∃ i : Ink d K p, i.Law ∧ i.Proxy c ∧ i.Under i' h) :
    i'.CoarseProxy c := by
  intro K hK
  obtain ⟨i, hi, hp, hii⟩ := h K hK
  exact hii.proxy hf hi hi' hp

end Fold
end OAI.NumberTheory.Langlands.WeightMonodromy
