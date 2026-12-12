module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CPoints
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CLinksComp
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoveExtension
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CCusps
public import OAI.NumberTheory.Transcendence.Modularity.EC.KernelTheory
import OAI.NumberTheory.Transcendence.Modularity.EC.Multiplication
import OAI.NumberTheory.Transcendence.Modularity.EC.Galois

/-!
# Isogeny description of moves

For interior points over ℂ and over subfields. For scaled arrows
(which suffice up to central moves), one can characterize the shifted
lattice uniquely by an isogeny compatible with the marking columns,
of the predicted degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

open UpperHalfPlane MixedTate.Elliptic
open scoped Matrix

variable {m n : Lvl} {g : GLAd} {γ : GLQr}

lemma period_nat (τ) (v) (d : ℕ) :
    period τ (d • v) = d * period τ v := by
  simp [period]; ring

lemma base_col (m : Lvl) (τ v) :
    (baseMark m τ).col (Col.fromInt v) = EC.unif τ (period τ v / m) := by
  change EC.shortLevel τ m _ = _
  rw [← level_col]
  exact congrArg _ (funext (Col.mod_fromInt _ _))

lemma base_col_congr (m : Lvl) (τ) {x y} (e : Col.mod m x = Col.mod m y) :
    (baseMark m τ).col x = (baseMark m τ).col y :=
  congrArg (baseMark m τ).mark e

lemma fromInt_injective : Function.Injective Col.fromInt :=
  fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)

lemma left_int (d : Scaled m n g) (e : g⁻¹ = GLQr.ad γ) (v) :
    ∃ w, d.left *ᵥ Col.fromInt v = Col.fromInt w := by
  obtain ⟨a,ha⟩ := exists_central (m.ratio n)
  have r : central (m.ratio n) * g = GLQr.ad (a * γ⁻¹) := by
    rw [map_mul, ad_z _ a ha,map_inv,← e,inv_inv]
  obtain ⟨A,h⟩ := whole_ad.mp (r ▸ d.whole_left)
  rw [Scaled.left,d.whole_left.mat_congr h.whole r,h.mat_mulVec]
  exact ⟨_,rfl⟩

variable {τ σ : ℍ}

lemma factor_left (d : Scaled m n g) (e : g⁻¹ = GLQr.ad γ)
    (r : σ = GLQr.real γ • τ) (v) :
    ∃ z, factor γ τ * z = period σ v / m ∧
      EC.unif τ z = (baseMark n τ).col (d.left *ᵥ Col.fromInt v) := by
  obtain ⟨w,hw⟩ := left_int d e v
  obtain ⟨A,h⟩ := whole_ad.mp (e ▸ d.whole_right)
  have he : A *ᵥ w = (n.val / m.val) • v := by
    apply fromInt_injective
    rw [map_nsmul, ← h.mat_mulVec, ← d.whole_right.mat_congr h.whole e,← hw]
    exact d.right_left_mulVec _
  rw [hw, base_col]
  refine ⟨_,?_,rfl⟩
  rw [← mul_div_assoc, factor_mul h, ← r, he, period_nat, Nat.cast_div d.le (NeZero.ne _)]
  field_simp [NeZero.ne (n.val:ℂ), NeZero.ne (m.val:ℂ)]

lemma factor_ne (γ τ) : factor γ τ ≠ 0 :=
  div_ne_zero (Rat.cast_ne_zero.mpr γ.val.det.ne_zero) (denom_ne_zero _ _)

lemma basic_exists [EC.ShortHom] (d : Scaled m n g) (e : g⁻¹ = GLQr.ad γ)
    (r : σ = GLQr.real γ • τ) :
    ∃ φ, BasicLinks (baseMark n τ) (baseMark m σ) d φ := by
  obtain ⟨A,h⟩ := whole_ad.mp (e ▸ d.whole_right)
  have hp : ∀ z ∈ lat τ, factor γ τ * z ∈ lat σ := by
    intro z hz
    obtain ⟨v,rfl⟩ := period_exists hz
    rw [factor_mul h,r]; exact period_mem _ _
  obtain ⟨φ,hφ⟩ := EC.ShortHom.scale hp
  refine ⟨φ,BasicLinks.of_marking ?_ ?_⟩
  · intro x
    obtain ⟨v,hv⟩ := Col.mod_fromInt_surjective n (Col.mod n x)
    change Col.mod n (Col.fromInt v) = _ at hv
    obtain ⟨z,hz,hz'⟩ := factor_left d e r v
    have hx : Col.mod n (d.left *ᵥ Col.fromInt v) = Col.mod n (d.left *ᵥ x) := by
      rw [Col.mod_mulVec,Col.mod_mulVec,hv]
    rw [← base_col_congr _ _ (Col.mod_eq_of_dvd d.le hv), base_col,
      ← base_col_congr _ _ hx, ← hz', ← hz]
    exact hφ z
  · intro P
    change (φ.pt (P : (EC.Short τ).Pt) = 0 → _)
    obtain ⟨z,rfl⟩ := EC.unif_surjective τ P
    rw [hφ, EC.unif_zero]
    intro hz
    obtain ⟨v,hv⟩ := period_exists hz
    obtain ⟨w,hw,hw'⟩ := factor_left d e r (m.val • v)
    rw [period_nat,mul_div_cancel_left₀ _ (NeZero.ne _),hv] at hw
    have : w = z := mul_left_cancel₀ (factor_ne _ _) hw
    rw [this,map_nsmul] at hw'
    exact ⟨Col.fromInt v, by rw [d.ker_mulVec]; exact hw'.symm⟩

lemma change_exists (k : GLAd.K) (α : Mark n ℂ) :
    ∃ φ, BasicLinks α (α.change (red n k)) (Scaled.of_mem le_rfl k.property) φ := by
  have H := (Links.change k le_rfl α).toBasicLinks
  exact ⟨_,H.cast rfl (by simp [red])⟩

lemma change_back (k : GLAd.K) (α : Mark n ℂ) :
    ∃ φ, BasicLinks (α.change (red n k)) α (Scaled.of_mem le_rfl (k⁻¹).property) φ := by
  obtain ⟨φ,H⟩ := change_exists k⁻¹ (α.change (red n k))
  exact ⟨_,H.cast rfl (by simp [Mark.change_change])⟩

lemma basic_marking [EC.ShortHom] (d : Scaled m n g) (h k : GLAd.K)
    (e : h.val * g = GLQr.ad γ⁻¹ * k.val) (τ : ℍ) :
    ∃ φ, BasicLinks (marking (red n h) τ)
      (marking (red m k) (GLQr.real γ • τ)) d φ := by
  let d' := ((Scaled.of_mem le_rfl h.property).mul d).mul (Scaled.of_mem le_rfl (k⁻¹).property)
  obtain ⟨φ,H⟩ := basic_exists d' (γ := γ) (by rw [e]; simp) (τ := τ) rfl
  obtain ⟨ψ,J⟩ := change_back h (baseMark n τ)
  obtain ⟨ν,O⟩ := change_exists k (baseMark m (GLQr.real γ • τ))
  exact ⟨_, ((J.mul H).mul O).congr (by simp [mul_assoc])⟩

/-! ## Kernel criterion -/

open AlgebraicGeometry

section
variable {d : Scaled m n g}
variable {α : Mark n ℂ} {β β' : Mark m ℂ} {φ : α.E.Hom β.E} {φ' : α.E.Hom β'.E}

lemma col_ne_zero (hβ : β.Full) (H : ColLink α β d φ) : φ ≠ 0 := by
  rintro rfl
  have : Fact (1 < m.val) :=
    ⟨by rcases m.neat with h|h <;> have := Nat.le_of_dvd m.pos h <;> omega⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin 2 → ZMod m)
  obtain ⟨x,rfl⟩ := Col.mod_surjective m v
  exact hv ((hβ.col_eq_zero x).mp ((H x).symm.trans (EC.Hom.zero_pt _)))

variable [EC.KernelTheory]

lemma card_ker {E F : EC ℂ} {φ : E.Hom F} (hne : φ ≠ 0) :
    Nat.card φ.pt.ker = φ.degree := by
  have := (EC.KernelTheory.law ℂ).etale φ (Nat.cast_ne_zero.mpr (EC.Hom.degree_ne hne))
  exact φ.degree_eq_card_ker.symm

lemma links_basic (hα : α.Full) (hβ : β.Full) (H : BasicLinks α β d φ) :
    Links α β d φ := by
  have hd : φ.degree = d.degree :=
    (card_ker (col_ne_zero hβ H.marking)).symm.trans (H.card hα)
  exact ⟨H,hd ▸ φ.hasDegree_degree⟩

lemma links_degree (hα : α.Full)
    (H : ColLink α β d φ) (hd : φ.HasDegree d.degree) :
    Links α β d φ := by
  have ne := hd.ne_zero d.degree_ne
  have := EC.Hom.finite_ker ne
  exact ⟨basicLinks_of_card hα H ((card_ker ne).trans hd.degree).le, hd⟩

lemma links_factor (H : Links α β d φ) (J : Links α β' d φ') :
    ∃ σ : β.E.Iso β'.E, σ.hom.comp φ = φ' :=
  (EC.KernelTheory.law ℂ).iso_of_kernel _ _ H.ne_zero (H.degree.trans J.degree.symm)
    (H.kerPt_eq.symm.trans J.kerPt_eq)

lemma links_eq {y : (X m).pt ℂ} {ψ : α.E.Hom β.E} (hy : Models y β)
    (H : Links α β d φ) (J : Links α β d ψ) :
    φ = ψ :=
  hy.unique_factor H.marking J.marking (links_factor H J)

variable [EC.ShortHom] [Model]

lemma exists_target_int (d : Scaled m n g) (h : GLAd.K)
    (hx : Models (point n h.val τ) α) :
    ∃ β, Models (point m (h.val * g) τ) β ∧ ∃ φ, Links α β d φ := by
  obtain ⟨a,k,e⟩ := ad_decomp (h.val * g)
  obtain ⟨φ,H⟩ := basic_marking d h k (γ := a⁻¹) (by simpa) τ
  have h₁ := point_models n h τ
  have h₂ := point_models m k (GLQr.real a⁻¹ • τ)
  rw [e, point_reduce]
  exact ⟨_,h₂,_, (links_basic h₁.full_rat h₂.full_rat H).pre (hx.toIso h₁)⟩

lemma exists_target (d : Scaled m n g) {h}
    (hx : Models (point n h τ) α) :
    ∃ β, Models (point m (h*g) τ) β ∧ ∃ φ, Links α β d φ := by
  obtain ⟨k,σ,e⟩ := point_surj hx.interior
  rw [← point_move d.dom e]
  exact exists_target_int d k (e.symm ▸ hx)

lemma links_criterion (d : Scaled m n g) {h} {y : (X m).pt ℂ}
    (hx : Models (point n h τ) α) (hy : Models y β) :
    point m (h*g) τ = y ↔ ∃ φ, Links α β d φ := by
  obtain ⟨β',hy',φ',J⟩ := exists_target d hx
  constructor
  · rintro rfl; exact ⟨_, J.post (hy'.toIso hy)⟩
  · rintro ⟨φ,H⟩
    exact hy'.eq_factor hy J.marking H.marking (links_factor J H)

end

/-! ## Descent of links -/

section
variable {k : Type} [Field k] (i : k →+* ℂ) {α : Mark n k} {β : Mark m k} {d : Scaled m n g}

lemma links_of_map {φ : α.E.Hom β.E}
    (H : Links (α.map i) (β.map i) d (φ.map i)) :
    Links α β d φ := by
  refine ⟨BasicLinks.of_map i i.injective H.toBasicLinks, ?_⟩
  rw [← H.degree, φ.degree_map]
  exact φ.hasDegree_degree

variable [EC.KernelTheory] {x : (X n).pt k} {y : (X m).pt k}

lemma links_map (hx : Models x α) {φ : α.E.Hom β.E} (H : Links α β d φ) :
    Links (α.map i) (β.map i) d (φ.map i) :=
  links_degree (hx.map i).full_rat (H.marking.map i) (H.hasDegree.map i)

include i in
lemma links_unique (hx : Models x α) (hy : Models y β) {φ ψ}
    (H : Links α β d φ) (J : Links α β d ψ) :
    φ = ψ :=
  EC.Hom.map_injective i.injective (links_eq (hy.map i) (links_map i hx H) (links_map i hx J))

lemma exists_links_iff (hx : Models x α) (hy : Models y β) :
    (∃ φ, Links α β d φ) ↔ ∃ φ, Links (α.map i) (β.map i) d φ := by
  refine ⟨fun ⟨_,H⟩ => ⟨_,links_map i hx H⟩,?_⟩
  rintro ⟨φ,H⟩
  have : CharZero k := ⟨fun _ _ e => by simpa using congrArg i e⟩
  obtain ⟨ψ,rfl⟩ := EC.Hom.descends i φ (fun σ hs e =>
    links_eq (hy.map i)
      ((H.map_of_bijective σ hs).cast (by rw [Mark.map_map,e]) (by rw [Mark.map_map,e])) H)
  exact ⟨ψ,links_of_map i H⟩

end

/-! ## Integral arrows -/

open CategoryTheory

/-- The ingredient on modular functions needed in valuative extension. -/
def IntegralJ : Prop :=
  ∀ (γ : GLQr) (τ : ℍ) (V : ValuationSubring ℂ),
    j τ ∈ V ↔ j (GLQr.real γ • τ) ∈ V

variable [Model]

lemma point_central (m g τ) (c : ℚˣ) :
    point m (central c * g) τ = point m g τ := by
  obtain ⟨γ,h⟩ := exists_central c
  have e : GLQr.real γ • τ = τ := by
    ext
    rw [coe_smul_of_det_pos (GLQr.real_pos _), div_eq_iff (denom_ne_zero _ _)]
    simp [num,denom,h]
    exact mul_comm _ _
  rw [← ad_z c γ h]
  simpa only [e] using point_ad m g τ γ

omit [Model] in
lemma max_interior (x : (X m).pt ℂ) (hx : IsMax x.support) : x.support ∈ Y m :=
  let ⟨_,_,h⟩ := Models.of_generic hx; h.interior

lemma ext_point {Z : Scheme.{0}} [IsSeparated (toZ Z)] {f f' : X m ⟶ Z}
    (e : ∀ g τ, f.pt (point m g τ) = f'.pt (point m g τ)) :
    f = f' := by
  refine (IntegralMove.good m).ext fun x hx => ?_
  obtain ⟨g,τ,rfl⟩ := point_surj (max_interior x hx)
  exact e _ _

def Match (d : Scaled m n g) (x : (X n).pt ℂ) (y : (X m).pt ℂ) : Prop :=
  ∃ α, Models x α ∧ ∃ β, Models y β ∧ ∃ φ, Links α β d φ

section
variable (d : Scaled m n g)

omit [Model] in
lemma match_map (σ : ℂ ≃+* ℂ) (x y) (h : Match d x y) :
    Match d (x.map σ) (y.map σ) :=
  let ⟨_,hx,_,hy,_,H⟩ := h
  ⟨_, hx.map _, _, hy.map _, _, H.map_of_bijective _ σ.bijective⟩

variable [EC.KernelTheory] [EC.ShortHom]

lemma match_point (h τ y) : Match d (point n h τ) y ↔ point m (h*g) τ = y := by
  constructor
  · rintro ⟨_,hx,_,hy,H⟩; exact (links_criterion d hx hy).mpr H
  · rintro rfl
    obtain ⟨_,hx⟩ := Models.exists_of_interior (n.good_rat ℂ) (point_interior n h τ)
    exact ⟨_,hx,exists_target d hx⟩

lemma match_val (hi : IntegralJ) (x y) (h : Match d x y) :
    ∃ a b : ℂ, (jm n).pt x = POne.fin a ∧ (jm m).pt y = POne.fin b ∧
      ∀ V : ValuationSubring ℂ, a ∈ V ↔ b ∈ V := by
  obtain ⟨k,τ,rfl⟩ := point_surj h.choose_spec.1.interior
  obtain rfl := (match_point ..).mp h
  obtain ⟨a,k',e⟩ := ad_decomp (k.val*g)
  rw [e, point_reduce]
  exact ⟨_,_,point_j ..,point_j ..,hi _ _⟩

include d in
lemma scaled_arrow (hi : IntegralJ) :
    ∃ f : X n ⟶ X m, f ⁻¹ᵁ Y m = Y n ∧
      ∀ h τ, f.pt (point n h τ) = point m (h*g) τ := by
  obtain ⟨f,hf,hf'⟩ := IntegralMove.extend (Match d)
    (by
      intro x hx
      obtain ⟨k,τ,rfl⟩ := point_surj (max_interior x hx)
      simp [match_point])
    (match_map d) (match_val d hi)
  have he (k : GLAd.K) : f.pt ∘ point n k.val = point m (k.val*g) :=
    funext fun τ => Set.EqOn.closure
      (fun _ h => hf' _ _ h ((match_point ..).mpr rfl))
      (f.continuous_pt.comp (continuous_point ..)) (continuous_point ..)
      (dense_point_generic n k τ)
  refine ⟨f,hf,fun h τ => ?_⟩
  obtain ⟨k,σ,e⟩ := point_surj (point_interior n h τ)
  rw [← e, ← point_move d.dom e]
  exact congrFun (he k) σ

lemma arrow (hi : IntegralJ) (hg : Dom m n g) :
    ∃ f : X n ⟶ X m, f ⁻¹ᵁ Y m = Y n ∧
      ∀ h τ, f.pt (point n h τ) = point m (h*g) τ := by
  obtain ⟨c,_,d,_⟩ := hg.exists_scaled
  obtain ⟨f,hf,hf'⟩ := scaled_arrow d hi
  exact ⟨f,hf,fun h τ => by rw [hf',← mul_assoc,← central_comm,mul_assoc,point_central]⟩

end

open MoveSpec IntegralMove

structure Action (F : MoveSpec.Family) : Prop where
  pre {m n : Lvl} {g : GLAd} (hg : Dom m n g) : F.move hg ⁻¹ᵁ Y m = Y n
  act {m n : Lvl} {g : GLAd} (hg : Dom m n g) (h : GLAd) (τ : ℍ) : (F.move hg).pt (point n h τ) = point m (h*g) τ

lemma action_exists [EC.KernelTheory] [EC.ShortHom] (hi : IntegralJ) :
    ∃ F, Action F := by
  choose f hf hf' using fun {m n : Lvl} {g} (d : Dom m n g) => arrow hi d
  exact ⟨⟨f⟩,hf,hf'⟩

lemma Action.core {F} (A : Action F) : Core F where
  preimage := A.pre
  comp hg hh := ext_point fun h τ => by rw [Scheme.pt.pt_comp,A.act,A.act,A.act,mul_assoc]
  rational m c := ext_point fun h τ => by
    rw [A.act,← central_comm,point_central]
    simp
  of_mem e k := ext_point fun h τ => (A.act ..).trans (point_deck ..).symm
  volume_comp hg := ext_point fun h τ => by
    apply Vol.ofPt_injective
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp,A.act,Vol.ofPt_power]
    exact vol_point_mul hg.le _ _ _

lemma Action.laws {F} (A : Action F) : Laws F :=
  A.core.laws

lemma Action.full [EC.KernelTheory] [EC.ShortHom] {F} (A : Action F) : Full F :=
  A.core.full {
    iff := by
      intro k _ i m n g d x α y β hx hy
      rw [(Extension.map_injective i i.injective).eq_iff.symm, ← Scheme.pt.pt_map,
        exists_links_iff i hx hy]
      obtain ⟨h,τ,e⟩ := point_surj (hx.map i).interior
      rw [← e,A.act]
      exact links_criterion d (e.symm ▸ hx.map i) (hy.map i)
    unique := by
      intro _ _ i m n g hg x α y β hx hy _ _
      exact links_unique i hx hy
  }

lemma Moves.assemblyStep [EC.KernelTheory] [EC.ShortHom] (hi : IntegralJ) : Moves where
  connected := connected
  exists_family := let ⟨F,A⟩ := action_exists hi; ⟨F, A.laws, A.full⟩

/-! ## Uniformization compatibility -/

class Tracks : Prop where
  on_point [Model] {m n : Lvl} {g} (hg : Dom m n g) (h τ) :
    (move hg).pt (point n h τ) = point m (h*g) τ

omit [Model] in
lemma Tracks.assemblyStep [EC.KernelTheory] [EC.ShortHom] [Moves] : Tracks := by
  refine ⟨?_⟩
  intro _ m n g hg h τ
  obtain ⟨_,hx⟩ := Models.exists_of_interior (n.good_rat ℂ) (point_interior n h τ)
  obtain ⟨c,_,d,_⟩ := hg.exists_scaled
  rw [← move_central_mul hg c, ← point_central _ (h*g) τ c,
    ← mul_assoc, central_comm c h, mul_assoc]
  obtain ⟨_,hy,H⟩ := exists_target d hx
  exact (hx.move_iff (RingHom.id ℂ) d hy).mpr H

def act (hg : Dom m n g) : C((X n).pt ℂ, (X m).pt ℂ) :=
  ⟨_,(move hg).continuous_pt⟩

variable [Tracks]

lemma act_point (hg : Dom m n g) (h τ) :
    act hg (point n h τ) = point m (h*g) τ :=
  Tracks.on_point ..

def tower [Betti.AnRegular] : HolTower where
  toBareHol := bare
  act := act
  act_point := act_point
  hol hg x := (move hg).regAt_pt x

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization
