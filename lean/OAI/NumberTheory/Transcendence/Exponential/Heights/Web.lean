module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.Height
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

open Arith

variable {K : Type} [NormedField K]
variable {ι κ : Type}

def maxNorm (x : ι → K) : ℝ := ⨆ i, ‖x i‖

lemma le_maxNorm [Finite ι] (x : ι → K) (i : ι) : ‖x i‖ ≤ maxNorm x :=
  le_ciSup (Set.finite_range (fun i => ‖x i‖)).bddAbove i

lemma maxNorm_le [Nonempty ι] {x : ι → K} {b : ℝ} (h : ∀ i, ‖x i‖ ≤ b) :
    maxNorm x ≤ b := ciSup_le h

lemma maxNorm_eq_norm [Fintype ι] (x : ι → K) : maxNorm x = ‖x‖ := by
  cases isEmpty_or_nonempty ι
  · rw [Subsingleton.elim x 0]
    simp [maxNorm]
  · exact le_antisymm (maxNorm_le (fun i => norm_le_pi_norm x i))
      ((pi_norm_le_iff_of_nonempty x).mpr (le_maxNorm x))

lemma maxNorm_nonneg [Finite ι] (x : ι → K) : 0 ≤ maxNorm x := by
  let := Fintype.ofFinite ι
  rw [maxNorm_eq_norm]
  exact norm_nonneg _

lemma maxNorm_pos [Finite ι] {x : ι → K} (h : x ≠ 0) : 0 < maxNorm x := by
  let := Fintype.ofFinite ι
  rwa [maxNorm_eq_norm, norm_pos_iff]

lemma exists_maxNorm [Finite ι] [Nonempty ι] (x : ι → K) :
    ∃ i, ‖x i‖ = maxNorm x :=
  let ⟨i,h⟩ := Finite.exists_max (fun i => ‖x i‖)
  ⟨i, le_antisymm (le_maxNorm ..) (maxNorm_le h)⟩

lemma maxNorm_smul [Finite ι] (a : K) (x : ι → K) :
    maxNorm (a • x) = ‖a‖ * maxNorm x := by
  let := Fintype.ofFinite ι
  rw [maxNorm_eq_norm, maxNorm_eq_norm, norm_smul]

lemma continuous_maxNorm [Finite ι] : Continuous (maxNorm (ι := ι) (K := K)) := by
  let := Fintype.ofFinite ι
  rw [show maxNorm = fun x : ι → K => ‖x‖ from funext maxNorm_eq_norm]
  exact continuous_norm

lemma maxNorm_outer [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] (x : ι → K) (y : κ → K) :
    maxNorm (fun ij : ι × κ => x ij.1 * y ij.2) = maxNorm x * maxNorm y := by
  apply le_antisymm
  · refine maxNorm_le (fun ij => ?_)
    rw [norm_mul]
    exact mul_le_mul (le_maxNorm ..) (le_maxNorm ..) (norm_nonneg _) (maxNorm_nonneg _)
  · obtain ⟨i,hi⟩ := exists_maxNorm x
    obtain ⟨j,hj⟩ := exists_maxNorm y
    rw [← hi, ← hj, ← norm_mul]
    exact le_maxNorm (fun ij : ι × κ => x ij.1 * y ij.2) (i,j)

/-! ## Price of a web -/

variable {X Y : Scheme.{0}}
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

namespace Web

variable (p q : Web X)

lemma existsUnit (x : X.pt R) : ∃ i, IsUnit (p.coords x i) :=
  let ⟨i,hi⟩ := p.generates.exists_isUnit x.support
  ⟨i, hi.map x.evalOs⟩

lemma nonemptyIndex (x : X.pt R) : Nonempty p.index :=
  (p.existsUnit x).nonempty

lemma coords_ne (x : X.pt R) : p.coords x ≠ 0 :=
  let ⟨i,hi⟩ := p.existsUnit x
  fun e => hi.ne_zero (congrFun e i)

lemma coords_map (x : X.pt R) (f : R →+* S) [IsLocalHom f] (i) :
    p.coords (x.map f) i = f (p.coords x i) := x.eval_map ..

/-- Local price. Uses literal raw fiber coordinates; not frame-invariant
except in balanced expressions. -/
def price (x : X.pt K) : ℝ := Real.log (maxNorm (p.coords x))

lemma price_map (x : X.pt qbar) (v : Emb qbar) :
    p.price (x.map v.hom) = v.logs (p.coords x) := by
  simp only [price, maxNorm, coords_map, Emb.norm_hom, Emb.logs]

lemma mean_price (x : X.pt qbar) :
    (Emb.mean qbar (fun v => p.price (x.map v.hom))) = p.height x := by
  simp only [price_map]
  exact Emb.mean_logs (Set.finite_range (p.coords x))

lemma light_price (x : X.pt qbar) :
    Emb.light (fun v : Emb qbar => p.price (x.map v.hom)) := by
  simp only [price_map]
  exact Emb.light_logs (Set.finite_range (p.coords x))

lemma height_map (x : X.pt qbar) (f : qbar →+* qbar) :
    p.height (x.map f) = p.height x := by
  rw [height, funext (p.coords_map x f)]
  exact Arith.projectiveHeight_map f (p.coords x)

/-- Web pullback. -/
@[implicit_reducible] def pull (f : Y ⟶ X) : Web Y where
  index := p.index
  line := f.lineMap p.line
  sections i := f.rawMap (p.sections i)
  generates := p.generates.pull f

@[simp] lemma line_pull (f : Y ⟶ X) : (p.pull f).line = f.lineMap p.line := rfl

lemma coords_pull (f : Y ⟶ X) (y : Y.pt R) :
    (p.pull f).coords y = p.coords (f.pt y) := funext fun _ => (y.eval_pt ..).symm

@[simp] lemma price_pull (f : Y ⟶ X) (y : Y.pt K) :
    (p.pull f).price y = p.price (f.pt y) := by
  rw [price, coords_pull]
  rfl

@[simp] lemma height_pull (f : Y ⟶ X) (y : Y.pt qbar) :
    (p.pull f).height y = p.height (f.pt y) := by
  rw [height, coords_pull]
  rfl

/-- Tensor product (all pairwise products of sections). -/
@[implicit_reducible] def tensor : Web X where
  index := p.index × q.index
  line := p.line * q.line
  sections ij := p.sections ij.1 * q.sections ij.2
  generates := p.generates.mul q.generates

@[simp] lemma line_tensor : (p.tensor q).line = p.line * q.line := rfl

lemma coords_tensor (x : X.pt R) :
    (p.tensor q).coords x =
      fun ij : p.index × q.index => p.coords x ij.1 * q.coords x ij.2 :=
  funext fun _ => map_mul x.eval ..

@[simp] lemma price_tensor (x : X.pt K) :
    (p.tensor q).price x = p.price x + q.price x := by
  have := p.nonemptyIndex x
  have := q.nonemptyIndex x
  rw [price, coords_tensor, maxNorm_outer]
  exact Real.log_mul (maxNorm_pos (p.coords_ne _)).ne' (maxNorm_pos (q.coords_ne _)).ne'

@[simp] lemma height_tensor (x : X.pt qbar) :
    (p.tensor q).height x = p.height x + q.height x := by
  simp only [← mean_price, price_tensor, Emb.mean_add]

open LineBundle

@[implicit_reducible] def single (u : X.Rawˣ) : Web X where
  index := Unit
  line := principal _ u
  sections _ := u
  generates := ⟨fun _ => reg_principal X.𝒪 u, fun x => ⟨(), isUnit_apply (R := X.𝒪) u x⟩⟩

@[simp] lemma line_single (u : X.Rawˣ) : (single u).line = principal _ u := rfl

@[simp] lemma price_single (u : X.Rawˣ) (x : X.pt K) :
    (single u).price x = Real.log ‖x.eval u‖ := by
  simp [price, single, maxNorm, coords]

@[simp] lemma height_single (u : X.Rawˣ) (x : X.pt qbar) :
    (single u).height x = 0 := by
  simp only [← mean_price, price_single, Scheme.pt.eval_map, Emb.norm_hom]
  exact Emb.product_formula (x.eval u)

lemma exists_generated [CompactSpace X] {L : X.Line} (h : L.GloballyGenerated) :
    ∃ p : Web X, p.line = L := by
  obtain ⟨ι,_,s,hs⟩ := h.exists_generates
  exact ⟨{index := ι, line := L, sections := s, generates := hs}, rfl⟩

lemma exists_affine [IsAffine X] (L : X.Line) : ∃ p : Web X, p.line = L := by
  obtain ⟨n,hn⟩ := (isAmple_one.eventually_globallyGenerated_mul L).exists
  rw [one_pow, one_mul] at hn
  exact exists_generated hn

end Web

/-! ## Pairs -/

namespace PrintPair

variable (p q : PrintPair X)

/-- Signed local price. -/
def price (x : X.pt K) := p.top.price x - p.bot.price x

lemma mean_price (x : X.pt qbar) :
    (Emb.mean qbar (fun v => p.price (x.map v.hom))) = p.height x := by
  simp only [price, Emb.mean_sub, Web.mean_price, height]

lemma light_price (x : X.pt qbar) :
    Emb.light (fun v : Emb qbar => p.price (x.map v.hom)) :=
  (p.top.light_price x).sub (p.bot.light_price x)

lemma height_map (x : X.pt qbar) (f : qbar →+* qbar) :
    p.height (x.map f) = p.height x := by
  simp only [height, Web.height_map]

def pull (f : Y ⟶ X) : PrintPair Y := ⟨p.top.pull f, p.bot.pull f⟩

@[simp] lemma line_pull (f : Y ⟶ X) : (p.pull f).line = f.lineMap p.line := by
  simp [pull, line]

@[simp] lemma price_pull (f : Y ⟶ X) (y : Y.pt K) :
    (p.pull f).price y = p.price (f.pt y) := by simp [price, pull]

@[simp] lemma height_pull (f : Y ⟶ X) (y : Y.pt qbar) :
    (p.pull f).height y = p.height (f.pt y) := by simp [height, pull]

def tensor : PrintPair X := ⟨p.top.tensor q.top, p.bot.tensor q.bot⟩

@[simp] lemma line_tensor : (p.tensor q).line = p.line * q.line := by
  simp [line, tensor, div_mul_div_comm]

@[simp] lemma price_tensor (x : X.pt K) :
    (p.tensor q).price x = p.price x + q.price x := by
  simp [price, tensor]; abel

@[simp] lemma height_tensor (x : X.pt qbar) :
    (p.tensor q).height x = p.height x + q.height x := by
  simp [height, tensor]; abel

def difference : PrintPair X := ⟨p.top.tensor q.bot, p.bot.tensor q.top⟩

@[simp] lemma line_difference : (p.difference q).line = p.line / q.line := by
  simp [line, difference, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

@[simp] lemma price_difference (x : X.pt K) :
    (p.difference q).price x = p.price x - q.price x := by
  simp [price, difference]; abel

@[simp] lemma height_difference (x : X.pt qbar) :
    (p.difference q).height x = p.height x - q.height x := by
  simp [height, difference]; abel

def single (u : X.Rawˣ) : PrintPair X := ⟨Web.single u, Web.single 1⟩

@[simp] lemma line_single (u : X.Rawˣ) :
    (single u).line = LineBundle.principal _ u := by simp [single, line]

@[simp] lemma price_single (u : X.Rawˣ) (x : X.pt K) :
    (single u).price x = Real.log ‖x.eval u‖ := by simp [single, price]

@[simp] lemma height_single (u : X.Rawˣ) (x : X.pt qbar) :
    (single u).height x = 0 := by simp [single, height]

lemma exists_pow (n : ℕ) :
    ∃ q : PrintPair X, q.line = p.line ^ n ∧ ∀ x, q.height x = n * p.height x := by
  induction n with
  | zero => exact ⟨single 1, by simp⟩
  | succ n ih =>
    obtain ⟨q,hq,h⟩ := ih
    exact ⟨q.tensor p, by simp [hq, h, pow_succ, add_mul]⟩

lemma line_eq_one : p.line = 1 ↔ p.top.line = p.bot.line := div_eq_one

lemma exists_presentation {S : Scheme.{0}} (f : X ⟶ S) [IsAffine S] [IsProjective f] (L : X.Line) :
    ∃ p : PrintPair X, p.line = L := by
  obtain ⟨M,h⟩ := IsProjective.exists_isAmple f
  obtain ⟨n,h₁,h₂⟩ := ((h.eventually_globallyGenerated_mul L).and
    h.eventually_globallyGenerated).exists
  have := h.compactSpace
  obtain ⟨p,hp⟩ := Web.exists_generated h₁
  obtain ⟨q,hq⟩ := Web.exists_generated h₂
  exact ⟨⟨p,q⟩, by simp [line,hp,hq]⟩

lemma exists_weil {S : Scheme.{0}} (f : X ⟶ S) [IsAffine S] [IsProjective f] (L : X.Line) :
    ∃ p : PrintPair X, p.line = L ∧ p.height = weilHeight L := by
  have h := exists_presentation f L
  rw [weilHeight, dite_eq_left h]
  exact ⟨_, h.choose_spec, rfl⟩

end PrintPair

namespace Web

open Limits

/-- Embedding webs over a base. -/
def Embeds {S : Scheme.{0}} (p : Web X) (f : X ⟶ S) : Prop :=
  IsClosedImmersion (prod.lift f p.generates.hom)

variable {T W : Scheme.{0}}

lemma Embeds.projective {p : Web X} {f : X ⟶ T} (h : p.Embeds f) : IsProjective f :=
  ⟨⟨_, inferInstance, p.generates.hom, h⟩⟩

lemma exists_embeds (f : X ⟶ T) [h : IsProjective f] : ∃ p : Web X, p.Embeds f := by
  obtain ⟨ι,_,g,hg⟩ := h.embedding
  exact ⟨{index := ι
          line := g.lineMap (PSpace.O1 ι)
          sections := fun i => g.rawMap (PSpace.X i)
          generates := PSpace.generates_pull_X g},
      by simpa [Embeds] using hg⟩

lemma Embeds.ext {p : Web X} {f : X ⟶ T} (h : p.Embeds f) {a b : Y ⟶ X}
    (hf : a ≫ f = b ≫ f) (hp : a ≫ p.generates.hom = b ≫ p.generates.hom) : a = b := by
  unfold Embeds at h
  rw [← cancel_mono (prod.lift f p.generates.hom)]
  simp [hf,hp]

lemma Embeds.tensor {p : Web X} {q : Web Y} {f : X ⟶ T} {g : Y ⟶ T}
    (h : p.Embeds f) (k : q.Embeds g)
    {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) :
    ((p.pull a).tensor (q.pull b)).Embeds (a ≫ f) := by
  rw [Embeds, IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · have := h.projective
    have := k.projective
    have := IsProjective.isProper f
    have := IsProjective.isProper g
    have : IsProper a := MorphismProperty.of_isPullback (P := @IsProper) sq.flip inferInstance
    rw [← IsProper.comp_iff (g := prod.fst), prod.lift_fst]
    infer_instance
  · rw [(((p.pull a).tensor (q.pull b)).generates.hom_eq_iff _).mpr
      ((p.generates.hasCoords.comp a).segre (q.generates.hasCoords.comp b))]
    constructor
    intro Z u v e
    have ef := congrArg (· ≫ prod.fst) e
    have ep := congrArg (· ≫ prod.snd) e
    simp only [Category.assoc, prod.lift_fst] at ef
    simp only [Category.assoc, prod.lift_snd] at ep
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at ep
    refine sq.hom_ext (h.ext (by simpa) ?_) (k.ext (by simpa [← sq.w]) ?_)
    · simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) ep
    · simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) ep

end Web

end OAI.NumberTheory.Transcendence.Exponential.Heights
