module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVCapture
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHSpec


open Polynomial AlgebraicGeometry CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V

namespace Node

variable {A : Type} [CommRing A] (a : A)

abbrev lift : A[X][X] →+* Node a := AdjoinRoot.mk _

lemma regular [IsDomain A] (ha : a ≠ 0) :
    IsLeftRegular (x a) := by
  have hp : Prime (C X : A[X][X]) := prime_C_iff.mpr prime_X
  have hne : ¬ C X ∣ nodeEqn a := by
    rintro ⟨p, e⟩
    have := congrArg (eval₂RingHom constantCoeff 0) e
    simp [nodeEqn, ha] at this
  have hz (b : Node a) (hb : x a * b = 0) : b = 0 := by
    obtain ⟨p, rfl⟩ : ∃ p, lift a p = b := AdjoinRoot.mk_surjective b
    change lift a (C X) * _ = _ at hb
    rw [← map_mul] at hb
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hb
    obtain ⟨r, rfl⟩ := hp.dvd_or_dvd (show C X ∣ nodeEqn a * q by rw [← hq]; simp)
      |>.resolve_left hne
    exact AdjoinRoot.mk_eq_zero.mpr ⟨r, mul_left_cancel₀ hp.ne_zero
      (hq.trans (mul_left_comm ..))⟩
  intro b c h
  exact sub_eq_zero.mp (hz _ (by rw [mul_sub]; exact sub_eq_zero.mpr h))

lemma clears (b : Node a) :
    ∃ (n : ℕ) (p : A[X]), x a ^ n * b = proj a p := by
  obtain ⟨p, rfl⟩ : ∃ p, lift a p = b := AdjoinRoot.mk_surjective b
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, r, hr⟩ := hp
    obtain ⟨n, s, hs⟩ := hq
    exact ⟨m+n, X ^ n * r + X ^ m * s, by
      simp only [map_add, map_mul, map_pow, proj_X, ← hr, ← hs, pow_add]; ring⟩
  | monomial n c =>
    refine ⟨n, (C a)^n * c, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    change _ * (proj a c * y a ^ n) = (inc a a) ^ n * _
    rw [← xy, mul_pow]
    ring

lemma inj [IsDomain A] (ha : a ≠ 0) {B : Type} [CommRing B] (φ : Node a →+* B)
    (h : Function.Injective (φ.comp (proj a))) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_zero _).mpr (fun b hb => ?_)
  obtain ⟨n, p, e⟩ := clears a b
  have : p = 0 := h (by rw [map_zero, RingHom.comp_apply, ← e, map_mul, hb, mul_zero])
  apply (regular a ha).pow n
  beta_reduce
  rw [e, this, map_zero, mul_zero]

end Node

variable {R Ω Γ : Type} [CommRing R] [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {ρ : R →+* Ω} {v : Valuation Ω Γ} {F E : Subfield Ω}

variable [IsAlgClosed F]

lemma polyInduction {P : F[X] → Prop} (p : F[X])
    (base : ∀ c, P (C c)) (linear : ∀ c, P (X - C c))
    (mul : ∀ p q, P p → P q → P (p*q)) : P p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  refine mul _ _ (base _) ?_
  induction p.roots using Multiset.induction_on with
  | empty => simpa using base 1
  | cons a l ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul _ _ (linear _) ih

lemma evalInj {x : Ω} (hx : x ∉ F) :
    Function.Injective (aeval x : F[X] →ₐ[F] Ω) := by
  rw [injective_iff_map_eq_zero]
  intro p
  induction p using polyInduction with
  | base c => simp
  | linear c =>
    intro h
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
    exact False.elim (hx (h.symm ▸ c.2))
  | mul p q hp hq =>
    rw [map_mul, mul_eq_zero, mul_eq_zero]
    exact Or.imp hp hq

lemma polyInj {A : Subring Ω} (ha : A ≤ F.toSubring) (g : A[X] →+* Ω)
    (hg : ∀ a, g (C a) = (a : Ω)) (hx : g X ∉ F) : Function.Injective g := by
  let i : A →+* F := Subring.inclusion ha
  have e : g = (aeval (g X)).toRingHom.comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [hg]
      rfl
    · simp
  rw [e]
  exact (evalInj hx).comp (Polynomial.map_injective i (fun _ _ h =>
    Subtype.ext (congrArg (fun a : F => (a : Ω)) h)))

lemma linePair (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    (x : Ω) (hx : x ∈ plus v E) :
    Capture ρ v E (↑(plus v F) ∪ {x}) := by
  by_cases h : x ∈ F
  · refine cap.union (Set.singleton_subset_iff.mpr ?_) (Set.finite_singleton x) ?_
    · exact ⟨h, hx.2⟩
    · exact fun A ha hb hs => ⟨A, ha, hb.trans (plus_mono v hfe), le_rfl, hs⟩
  refine cap.union (Set.empty_subset _) Set.finite_empty ?_
  intro A ha hb _
  let i := Subring.inclusion (hb.trans (plus_mono v hfe))
  let η := (plus v E).subtype.comp (eval₂RingHom i ⟨x, hx⟩)
  have w (a) : η (C a) = (a : Ω) := by simp [η]; rfl
  have e : η X = x := by simp [η]
  have hinj : Function.Injective η := polyInj (F := F) (fun _ h => (hb h).1)
    η w (by rwa [e])
  obtain ⟨hc, hle⟩ := ha.enlarge C (fun _ => Nice.line) η hinj w
  refine ⟨_, hc, ?_, hle, Set.singleton_subset_iff.mpr ⟨_, e⟩⟩
  rintro _ ⟨z, rfl⟩
  exact (eval₂RingHom i ⟨x, hx⟩ z).2

open Set

set_option backward.isDefEq.respectTransparency false in
lemma nodePair (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    (x y : Ω) (hx : x ∈ plus v E) (hy : y ∈ plus v E) (hxy : x*y ∈ F) :
    Capture ρ v E (↑(plus v F) ∪ {x, y}) := by
  by_cases hxf : x ∈ F
  · exact (linePair cap hfe y hy).mono (union_subset subset_union_left
      (pair_subset_iff.mpr ⟨.inl ⟨hxf, hx.2⟩, .inr rfl⟩))
  by_cases hyf : y ∈ F
  · exact (linePair cap hfe x hx).mono (union_subset subset_union_left
      (pair_subset_iff.mpr ⟨.inr rfl, .inl ⟨hyf, hy.2⟩⟩))
  refine cap.union (singleton_subset_iff.mpr ?_) (finite_singleton (x*y)) ?_
  · exact ⟨hxy, (mul_mem hx hy).2⟩
  intro A ha hb hs
  let a : A := ⟨x*y, hs rfl⟩
  have ne : a ≠ 0 := fun e => (mul_eq_zero.mp (congrArg Subtype.val e)).elim
    (fun e => hxf (e.symm ▸ zero_mem _)) (fun e => hyf (e.symm ▸ zero_mem _))
  let i := Subring.inclusion (hb.trans (plus_mono v hfe))
  let g := Node.eval a i ⟨x, hx⟩ ⟨y, hy⟩ rfl
  let η := (plus v E).subtype.comp g
  have w (b) : η (Node.inc a b) = (b : Ω) := by simp [η, g]; rfl
  have e : η (Node.x a) = x := by simp [η, g]
  have hinj := Node.inj a ne η (polyInj (F := F) (fun _ h => (hb h).1) _ w
    (by change η (Node.x a) ∉ F; rwa [e]))
  obtain ⟨hc, hle⟩ := ha.enlarge _ (fun _ => Nice.node a) η hinj w
  refine ⟨_, hc, ?_, hle, pair_subset_iff.mpr ⟨⟨_, e⟩, ⟨Node.y a, by simp [η, g]⟩⟩⟩
  rintro _ ⟨z, rfl⟩
  exact (g z).2

def bins (v : Valuation Ω Γ) (F E : Subfield Ω) (x : Ω) : Set Ω :=
  {z | z ∈ plus v E ∧ z/x ∈ F}

omit [IsAlgClosed F] in
lemma pick (v : Valuation Ω Γ) (F E : Subfield Ω) {x : Ω} (hx : x ≠ 0)
    {t : Set Ω} (ht : t.Finite) :
    ∃ z ∈ bins v F E x, ∀ A : Subring Ω, plus v F ≤ A → z ∈ A →
      t ∩ bins v F E x ⊆ A := by
  have h₀ : (0:Ω) ∈ bins v F E x := ⟨zero_mem _, by simp⟩
  obtain ⟨z, hz, hm⟩ := Set.exists_max_image _ v
    ((ht.insert 0).inter_of_left (bins v F E x)) ⟨0, by simp [h₀]⟩
  refine ⟨z, hz.2, fun A ha hza y hy => ?_⟩
  by_cases e : y = 0
  · rw [e]; exact zero_mem _
  have le := hm y ⟨Or.inr hy.1, hy.2⟩
  have pz := (v.pos_iff.mpr e).trans_le le
  have hf : y/z ∈ F := by
    rw [← div_div_div_cancel_right₀ hx]
    exact F.div_mem hy.2.2 hz.2.2
  have hv : v (y/z) ≤ 1 := by rwa [map_div₀, div_le_one₀ pz]
  rw [← div_mul_cancel₀ y (v.pos_iff.mp pz)]
  exact mul_mem (ha ⟨hf, hv⟩) hza

lemma capBins (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    {x : Ω} (hx : x ≠ 0) :
    Capture ρ v E (↑(plus v F) ∪ bins v F E x ∪ bins v F E x⁻¹) := by
  intro t ht hf
  obtain ⟨y, hy, py⟩ := pick v F E hx hf
  obtain ⟨z, hz, pz⟩ := pick v F E (inv_ne_zero hx) hf
  have hyz : y*z ∈ F := by
    simpa only [div_mul_div_comm, mul_inv_cancel₀ hx, div_one] using mul_mem hy.2 hz.2
  obtain ⟨A, ca, -, ha⟩ := (nodePair cap hfe y z hy.1 hz.1 hyz).exists_local
  obtain ⟨hfa, hya, hza⟩ : plus v F ≤ A ∧ y ∈ A ∧ z ∈ A := by
    simpa only [union_subset_iff, pair_subset_iff] using! ha
  refine ca t (fun u hu => ?_) hf
  rcases ht hu with ((h|h)|h)
  · exact hfa h
  · exact py A hfa hya ⟨hu, h⟩
  · exact pz A hfa hza ⟨hu, h⟩

/-- Local subring capturing bounded monomials at x. -/
structure Ready (v : Valuation Ω Γ) (F : Subfield Ω) (x : Ω)
    (A : Subring Ω) : Prop where
  inv : LocalRingIn v A
  mono (c : Ω) (hc : c ∈ F) (n : ℤ) (h : v (c*x^n) ≤ 1) : c*x^n ∈ A

lemma ready (cap : Capture ρ v F (plus v F)) (hfe : F ≤ E)
    {x : Ω} (hx : x ≠ 0) (he : x ∈ E) :
    ∃ A : Subring Ω, Capture ρ v E A ∧ Ready v F x A := by
  obtain ⟨A, ca, hl, ha⟩ := (capBins cap hfe hx).exists_local
  rw [union_subset_iff, union_subset_iff] at ha
  refine ⟨A, ca, hl, fun c hc n => ?_⟩
  have aux {y : Ω} (hy : y ≠ 0) (hey : y ∈ E) (h : bins v F E y ⊆ A)
      (k : ℕ) : v (c*y^k) ≤ 1 → c*y^k ∈ A := by
    by_cases hk : k = 0
    · rw [hk, pow_zero, mul_one]
      exact fun hb => ha.1.1 ⟨hc, hb⟩
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : F) (Nat.pos_of_ne_zero hk)
    have e : (d:Ω)^k = c := congrArg Subtype.val hd
    rw [← e, ← mul_pow, map_pow, pow_le_one_iff_of_nonneg zero_le hk]
    exact fun hb => pow_mem (h ⟨⟨mul_mem (hfe d.2) hey, hb⟩, by
      rw [mul_div_cancel_right₀ _ hy]; exact d.2⟩) k
  cases n with
  | ofNat k => simpa using aux hx he ha.1.2 k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact aux (inv_ne_zero hx) (E.inv_mem he) ha.2 _

def Shape (v : Valuation Ω Γ) (F : Subfield Ω) (y : Ω)
    (A : Subring Ω) (z : Ω) : Prop :=
  ∃ (c : Ω) (_ : c ∈ F) (n : ℤ) (u : Ω), u ∈ A ∧ v u = 1 ∧ z = c*y^n*u

section
omit [IsAlgClosed F]

variable {A : Subring Ω} {y z w : Ω}

lemma Shape.base (hf : z ∈ F) : Shape v F y A z :=
  ⟨z, hf, 0, 1, one_mem _, map_one _, by simp⟩

lemma Shape.mul (hy : y ≠ 0) (h : Shape v F y A z)
    (h' : Shape v F y A w) : Shape v F y A (z*w) := by
  obtain ⟨c, hc, m, u, hu, eu, rfl⟩ := h
  obtain ⟨d, hd, n, t, ht, et, rfl⟩ := h'
  exact ⟨c*d, mul_mem hc hd, m+n, u*t, mul_mem hu ht, by rw [map_mul, eu, et, mul_one], by
    rw [zpow_add₀ hy]; ac_rfl⟩

lemma Ready.shapeInv (r : Ready v F y A) (h : Shape v F y A z) :
    Shape v F y A z⁻¹ := by
  obtain ⟨c, hc, m, u, hu, eu, rfl⟩ := h
  exact ⟨_, F.inv_mem hc, -m, _, r.inv u hu eu, by rw [map_inv₀, eu, inv_one], by
    rw [zpow_neg, mul_inv, mul_inv]⟩

lemma Ready.mem (r : Ready v F y A) (h : Shape v F y A z) (hb : v z ≤ 1) :
    z ∈ A := by
  obtain ⟨c, hc, m, u, hu, eu, rfl⟩ := h
  rw [map_mul, eu, mul_one] at hb
  exact mul_mem (r.mono c hc m hb) hu

lemma Ready.linear (r : Ready v F y A) (hy : y ≠ 0)
    (hc : z - y ∈ F) (h : v y ≤ v z) :
    Shape v F y A z := by
  let c := z-y
  have e : c + y = z := sub_add_cancel ..
  have hp := v.pos_iff.mpr hy
  have le : v c ≤ v z := v.map_sub_le le_rfl h
  rcases h.eq_or_lt with eq|lt
  · have hm : c/y ∈ A := by
      have hb : v (c/y) ≤ 1 := by rwa [map_div₀, div_le_one₀ hp, eq]
      rw [div_eq_mul_inv, ← zpow_neg_one] at hb ⊢
      exact r.mono c hc _ hb
    refine ⟨1, one_mem _, 1, z/y, ?_, ?_, by rw [one_mul, zpow_one, mul_div_cancel₀ _ hy]⟩
    · rw [← e, add_div, div_self hy]
      exact add_mem hm (one_mem _)
    · rw [map_div₀, ← eq, div_self hp.ne']
  · have eq : v c = v z := le.antisymm (by
      have hh : v z ≤ max (v c) (v y) := by simpa only [e] using v.map_add c y
      exact (le_max_iff.mp hh).resolve_right lt.not_ge)
    have pc := (hp.trans lt).trans_eq eq.symm
    have ne := v.pos_iff.mp pc
    have hm : y/c ∈ A := by
      have hb : v (y/c) ≤ 1 := by rwa [map_div₀, div_le_one₀ pc, eq]
      rw [div_eq_inv_mul, ← zpow_one y] at hb ⊢
      exact r.mono c⁻¹ (F.inv_mem hc) _ hb
    refine ⟨c, hc, 0, z/c, ?_, ?_, by rw [zpow_zero, mul_one, mul_div_cancel₀ _ ne]⟩
    · rw [← e, add_div, div_self ne]
      exact add_mem (one_mem _) hm
    · rw [map_div₀, ← eq, div_self pc.ne']

end

open Filter IntermediateField

public theorem rational (cap : Capture ρ v F (plus v F)) {x : Ω} (hx : x ∉ F) :
    Capture ρ v (H.adj F x) (plus v (H.adj F x)) := by
  have hfe : F ≤ H.adj F x := le_sup_left
  have hxe : x ∈ H.adj F x :=
    (le_sup_right : Subfield.closure {x} ≤ H.adj F x) (Subfield.subset_closure rfl)
  let D := range (fun b : F => v (x - (b : Ω)))
  choose b hb using (fun d : D => d.2)
  let y (d : D) := x - (b d : Ω)
  have ny (d) : y d ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ (b d).2))
  choose A ca hr using fun d => ready cap hfe (ny d)
    ((H.adj F x).sub_mem hxe (hfe (b d).2))
  have poly (p : F[X]) : ∀ᶠ d in atBot, Shape v F (y d) (A d) (aeval x p) := by
    induction p using polyInduction with
    | base c =>
      rw [aeval_C]
      exact .of_forall fun _ => Shape.base c.2
    | mul p q hp hq =>
      rw [map_mul]
      exact (hp.and hq).mono fun d h => Shape.mul (ny d) h.1 h.2
    | linear c =>
      rw [map_sub, aeval_X, aeval_C]
      filter_upwards [eventually_le_atBot (⟨_, c, rfl⟩ : D)] with d hd
      change Shape _ _ _ _ (x - (c : Ω))
      refine (hr d).linear (ny d) ?_ ((hb d).trans_le hd)
      simp only [y, sub_sub_sub_cancel_left]
      exact F.sub_mem (b d).2 c.2
  have rat (z : Ω) (hz : z ∈ plus v (H.adj F x)) : ∀ᶠ d in atBot, z ∈ A d := by
    have le : H.adj F x ≤ F⟮x⟯.toSubfield := sup_le
      (fun z h => F⟮x⟯.algebraMap_mem ⟨z, h⟩)
      (Subfield.closure_le.mpr (singleton_subset_iff.mpr (mem_adjoin_simple_self F x)))
    obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff F z).mp (le hz.1)
    filter_upwards [(poly p).and (poly q)] with d h
    refine (hr d).mem ?_ hz.2
    rw [e, div_eq_mul_inv]
    exact Shape.mul (ny d) h.1 ((hr d).shapeInv h.2)
  intro t ht hf
  obtain ⟨d, hd⟩ := (hf.eventually_all.mpr (fun z h => rat z (ht h))).exists
  exact ca d t hd hf

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.V
