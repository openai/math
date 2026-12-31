module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
import OAI.NumberTheory.Langlands.HeatCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HeatFork
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Word
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Valid.Realize

/-!
# Heat theorem
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Shadow Filter Topology Trop

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
    {P : Pool W.Live} {d : Model k P} {s : Scores A d.R} {F : W.Frame d}
    {R : Arith} {e : W.Engine R} {S : Type} [CommRing S] [Algebra k S]
    {ρ σ τ : S →ₐ[k] d.R}

namespace Wires.Frame

abbrev award (s : Scores A d.R) (ρ : S →ₐ[k] d.R) :=
  (Reading.fixed ρ).price (s.meter k)

variable (hp : (s.meter k).Priced)
include hp

lemma tendsto_award (hr : ∀ x, s.rat (ρ x)) (u : Sˣ) :
    Tendsto (fun n : ℕ => s.height (ρ (u^(2^n:ℕ):S)) / 2^n)
      atTop (𝓝 (award s ρ (pair k (u:S)))) := by
  let := hp.regular
  let := hp.carries
  have ok : (Reading.fixed ρ).OK (s.meter k) := Reading.ok_fixed hr
  rw [award,ok.price_eq]
  exact (ok.prices_beta _ u u.isUnit).congr fun n => by
    rw [Reading.dyadic,Reading.cost_fixed]; rfl

omit hp in
lemma shrink (D : ℝ) : Tendsto (fun n : ℕ => D / 2^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

variable [W.Laws] [s.Play d] (hf : F.Good s) (hv : e.Valid)
include hf hv

lemma Forks.split {b : S} (h : F.Forks s ρ b σ τ)
    (hr : ∀ x, s.rat (ρ x)) (u : Sˣ) :
    let r := s.rank (ρ b)
    (1-r) * award s σ (pair k (u:S)) + r * award s τ (pair k (u:S))
      ≤ award s ρ (pair k (u:S)) := by
  intro r
  obtain ⟨I,hi⟩ := d.cover (ρ u)
  obtain ⟨D,E,j⟩ := h.height hf hv hr I
  have H x := h.rat hf (hr x)
  conv_rhs => rw [← add_zero (award s ρ _)]
  apply le_of_tendsto_of_tendsto'
    (((tendsto_award hp (fun x => (H x).1) u).const_mul _).add
      ((tendsto_award hp (fun x => (H x).2) u).const_mul _))
    ((tendsto_award hp hr u).add (shrink D))
  intro n
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right ((j _ (by rw [map_pow]; exact pow_mem hi _)).1)
    (pow_nonneg (by norm_num) _)

lemma Forks.cut {b : S} (h : F.Forks s ρ b σ τ)
    (hr : ∀ x, s.rat (ρ x)) (u : Sˣ) (a c : ℝ)
    (ha : ∀ m : ℕ, s.height (ρ (b*u^m)) ≤ m*a+c) :
    s.rank (ρ b) * award s τ (pair k (u:S)) ≤ a := by
  obtain ⟨I,hi⟩ := d.cover (ρ u)
  obtain ⟨D,E,j⟩ := h.height hf hv hr I
  rw [← add_zero a]
  apply le_of_tendsto_of_tendsto'
    ((tendsto_award hp (fun x => (h.rat hf (hr x)).2) u).const_mul _)
    (tendsto_const_nhds.add (shrink (c+E)))
  intro n
  have hn : (0 : ℝ) < 2^n := pow_pos (by norm_num) _
  rw [← mul_div_assoc, div_le_iff₀ hn, add_mul,div_mul_cancel₀ _ hn.ne']
  refine (j _ (by rw [map_pow]; exact pow_mem hi _)).2.trans ?_
  exact (add_le_add (ha _) le_rfl).trans_eq (by push_cast; ring)

omit hp hf hv

def pr (s : Scores A d.R) (ρ : S →ₐ[k] d.R) {T : Type} [CommRing T] [Algebra k T]
    (i : T →ₐ[k] S) : Trop k T →+ ℝ :=
  (award s ρ).toLinearMap.toAddMonoidHom.comp (Trop.map i).toAddMonoidHom

lemma bundle_support {Y : System k S} (hy : Y.Bundle) :
    ∃ s : Finset S, ∀ C : Subalgebra k S, (∀ x ∈ s, x ∈ C) →
      ∃ Y' : System k C, Y'.Bundle ∧ Y'.map C.val = Y := by
  classical
  induction hy with
  | one => exact ⟨∅,fun C _ => ⟨1,.one,System.map_one _⟩⟩
  | unit u =>
    refine ⟨{(u:S),((u⁻¹:Sˣ):S)},fun C h => ?_⟩
    let v : Cˣ :=
      { val := ⟨u,h _ (by simp)⟩
        inv := ⟨(u⁻¹:Sˣ),h _ (by simp)⟩
        val_inv := Subtype.ext u.mul_inv
        inv_val := Subtype.ext u.inv_mul }
    exact ⟨_,.unit v, pencil_sent _ _⟩
  | mul _ _ ih jh =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,k⟩ := jh
    refine ⟨s ∪ t,fun C hs => ?_⟩
    obtain ⟨X,hx,rfl⟩ := h C (fun _ h => hs _ (Finset.mem_union_left _ h))
    obtain ⟨Y,hy,rfl⟩ := k C (fun _ h => hs _ (Finset.mem_union_right _ h))
    exact ⟨_,hx.mul hy,System.map_mul ..⟩

lemma footprint (b : S) {X Y : System k S} (hx : X.Bundle) (hy : Y.Bundle) :
    ∃ C : Subalgebra k S, C.FG ∧
      ∃ (b' : C) (X' Y' : System k C), C.val b' = b ∧ X'.map C.val = X ∧ Y'.map C.val = Y ∧
        X'.Bundle ∧ Y'.Bundle := by
  classical
  obtain ⟨s,h⟩ := bundle_support hx
  obtain ⟨t,j⟩ := bundle_support hy
  let u := insert b (s ∪ t)
  let C := Algebra.adjoin k (u : Set S)
  have l x (hx : x ∈ u) : x ∈ C := Algebra.subset_adjoin hx
  obtain ⟨X',hx',ex⟩ := h C (fun x h => l x (by simp [u,h]))
  obtain ⟨Y',hy',ey⟩ := j C (fun x h => l x (by simp [u,h]))
  exact ⟨C,⟨u,rfl⟩,⟨b,l b (by simp [u])⟩,X',Y',rfl,ex,ey,hx',hy'⟩

include hp hf hv

lemma compare [HavePricing] [R.Coherent] (b : S) (hr : ∀ x, s.rat (ρ x))
    {X Y : System k S} (hx : X.Bundle) (hy : Y.Bundle)
    (hh : ∀ x ∈ X.sub, ∃ y ∈ Y.sub, ρ (b*x) = ρ y)
    (σ τ : S → S →ₐ[k] d.R) (hk : ∀ x, F.Forks s ρ x (σ x) (τ x))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s.rank (ρ (b^n)) * award s (τ (b^n)) X.term ≤ award s ρ Y.term + ε := by
  obtain ⟨C,hC,b,X,Y,rfl,rfl,rfl,hX,hY⟩ := footprint b hx hy
  obtain ⟨w,γ,hγ⟩ := hf.toSound.factor_place_fg ρ hC
  have hγ' (x : C) : hf.toSound.place w (γ x) = ρ (C.val x) :=
    DFunLike.congr_fun hγ x
  let α := (hv.realize w.obj).comp γ
  let L := e.form w.obj
  have rg (x : C) := (hf.place_embeds w).rat.mp (show
      (s.meter k).rat (hf.toSound.place w (γ x)) by rw [hγ']; exact hr _)
  have ra (x) : (L.meter e.scalar).rat (α x) := hv.rat_realize (rg x)
  have ht (x) : (L.meter e.scalar).height (α x) = s.height (ρ (C.val x)) := by
    rw [← hγ']
    exact (hv.height_realize_of_nonneg (rg x) (W.score.height_nonneg (rg x))).trans
      ((hf.place_embeds w).height (rg x)).symm
  let : Uncountable k := hp.regular.uncountable
  obtain ⟨ℓ,g⟩ := HavePricing.full R
  have pos : 0 < R.rank (e.gen w.obj) := by
    rw [hv.rank_gen]; exact inv_pos.mp (hf.pres w).pos
  simp only [System.term_map]
  refine Arith.Form.compare g pos (HavePricing.priced L _).regular ra b hX hY ?_
    (pr s ρ C.val) ?_ (fun n => s.rank (ρ ((C.val b)^n)) • pr s (τ ((C.val b)^n)) C.val) ?_ ε he
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,eq⟩ := hh (C.val x) ⟨x,hx,rfl⟩
    refine ⟨y,hy,congrArg (hv.realize _) (hf.toSound.injective_place w ?_)⟩
    rw [hγ',hγ',map_mul]; exact eq
  · intro u
    change Tendsto _ _ (𝓝 (award s ρ (Trop.map C.val (pair k (u:C)))))
    rw [map_pair]
    refine (tendsto_award hp hr (Units.map C.val.toMonoidHom u)).congr (fun n => ?_)
    rw [ht,map_pow C.val]; rfl
  · intro n u a c ha
    change _ * award s (τ (C.val b ^ n)) (Trop.map C.val (pair k (u:C))) ≤ a
    rw [map_pair]
    refine (hk _).cut hp hf hv hr (Units.map C.val.toMonoidHom u) _ c (fun m => ?_)
    specialize ha m
    rw [ht,map_mul,map_pow,map_pow] at ha
    exact ha

lemma heats [HavePricing] [R.Coherent] : F.Heats s := by
  intro S H _ _ T ρ hr hz hd hk
  constructor
  · intro g b u
    rw [hz]
    exact (hk g b).split hp hf hv (hr g) u
  · intro g b X Y hx hy ht ε he
    simp only [hz]
    refine compare hp hf hv b (hr g) hx hy ?_ (fun x => ρ (T.ker g x))
      (fun x => ρ (T.quot g x)) (hk g) ε he
    intro x hx
    obtain ⟨y,hy,k⟩ := ht x hx
    exact ⟨y,hy, by rw [← sub_eq_zero,← map_sub]; exact hd _ _ k⟩

end Wires.Frame

public theorem haveHeat [HavePricing] : HaveHeat where
  heats h hv hp := Wires.Frame.heats hp h hv
