module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Estimates

/-!
# Formats, packing and preparing shared-label products

Including a modification of TensorPrice.Labels `relay`: dependent alphabets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy

/-! ## Working with Raw and Obj -/

section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma tensorObj_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    tensorObj L x = tensorObj M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (tensorObj L x).Res (tensorObj M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)

end

/-- Moving all coordinates. -/
lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (tensorObj L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (tensorObj M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)

section legs
variable {D : I → Type}

lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]

lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (tensorObj (legs D x) t) r) (y : I → S) :
    Fits p (tensorObj (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)

end legs

end Copy
open Copy

namespace Bundle

/-! ## Operations on bundles -/

variable (b : Bundle S) {s : Finset S}

def sites : Finset S := Finset.univ.biUnion b.ends
lemma on_sites : b.On b.sites :=
  fun j i => Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _, b.mem_ends j i⟩

lemma load_nonneg : 0 ≤ b.load := Finset.sum_nonneg fun _ _ => bits_nonneg _

lemma charge_le_of_width {w₁ w₂ : Finset S → ℝ} (h : ∀ j, w₁ (b.ends j) ≤ w₂ (b.ends j)) :
    b.charge w₁ ≤ b.charge w₂ :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (bits_nonneg _)

lemma bits_index :
    bits b.Index = ∑ j, (Fintype.card (b.P j) : ℝ) * bits (b.A j) := by
  rw [Index,bits_pi]
  simp_rw [bits_fun,Nat.card_eq_fintype_card]

lemma at_port (j) (i) : b.layout.At (b.loc j i) (fun x => x j i) :=
  fun _ _ h => h j i rfl

lemma On.mono {b : Bundle S} (hb : b.On s) {t} (h : s ⊆ t) : b.On t :=
  fun j i => h (hb j i)

/-- Concatenate bundles. -/
def batch [Fintype I] (B : I → Bundle S) : Bundle S where
  J := Σ i, (B i).J
  P j := (B j.1).P j.2
  A j := (B j.1).A j.2
  loc j := (B j.1).loc j.2

section
variable [Fintype I] (B : I → Bundle S)

lemma batch_on (h : ∀ i, (B i).On s) : (batch B).On s := fun j => h j.1 j.2
lemma batch_load : (batch B).load = ∑ i, (B i).load := Fintype.sum_sigma _
lemma batch_charge (w) : (batch B).charge w = ∑ i, (B i).charge w := Fintype.sum_sigma _

def unpack : (batch B).Index ≃ ∀ i, (B i).Index where
  toFun x i j := x ⟨i,j⟩
  invFun y j := y j.1 j.2

lemma unpack_local : (batch B).layout.Local (Layout.pi fun i => (B i).layout) (unpack B) :=
  fun _ _ _ h i j => h ⟨i,j⟩

lemma batch_Y (x : (batch B).Index) :
    (batch B).Y K x = tpi (fun i => (B i).Y K) (unpack B x) :=
  Fintype.prod_sigma _

end

/-- Concatenate two bundles. -/
def append (c : Bundle S) : Bundle S where
  J := b.J ⊕ c.J
  P := Sum.elim b.P c.P
  A := Sum.elim b.A c.A
  loc := Sum.rec b.loc c.loc
  finP := Sum.rec b.finP c.finP
  finA := Sum.rec b.finA c.finA
  neP := Sum.rec b.neP c.neP
  neA := Sum.rec b.neA c.neA

section
variable (c : Bundle S)

lemma On.append {b c : Bundle S} (hb : b.On s) (hc : c.On s) : (b.append c).On s :=
  Sum.rec hb hc

lemma append_load : (b.append c).load = b.load + c.load := Fintype.sum_sum_type _
lemma append_charge (w) : (b.append c).charge w = b.charge w + c.charge w := Fintype.sum_sum_type _

def split : (b.append c).Index ≃ b.Index × c.Index where
  toFun x := (fun j => x (.inl j), fun j => x (.inr j))
  invFun y := Sum.rec y.1 y.2
  left_inv x := by funext j; cases j <;> rfl

lemma split_local : (b.append c).layout.Local (b.layout.prod c.layout) (b.split c) :=
  fun _ _ _ h => ⟨fun j => h (.inl j), fun j => h (.inr j)⟩

lemma append_Y (x : (b.append c).Index) :
    (b.append c).Y K x = tmul (b.Y K) (c.Y K) (b.split c x) :=
  Fintype.prod_sum_type _

end

/-- Single shared label. -/
def single [Fintype I] [Nonempty I] (a : I → S) (D : Type) [Fintype D] [Nonempty D] :
    Bundle S where
  J := Unit
  P _ := I
  A _ := D
  loc _ := a

section
variable [Fintype I] [Nonempty I] (a : I → S) (D : Type) [Fintype D] [Nonempty D]

lemma single_on (h : ∀ i, a i ∈ s) : (single a D).On s := fun _ => h
lemma single_load : (single a D).load = bits D :=
  Fintype.sum_unique (fun _ : Unit => bits D)
lemma single_charge (w) :
    (single a D).charge w = w (Finset.univ.image a) * bits D :=
  Fintype.sum_unique (fun _ : Unit => w (Finset.univ.image a) * bits D)

def unwrap : (single a D).Index ≃ (I → D) where
  toFun x := x ()
  invFun y _ := y

lemma unwrap_local : (single a D).layout.Local (Layout.shared a D) (unwrap a D) :=
  fun _ _ _ h => h ()

lemma single_Y (x : (single a D).Index) :
    (single a D).Y K x = shared I D K (unwrap a D x) :=
  Fintype.prod_unique (fun j : Unit => shared I D K (x j))

end

end Bundle

namespace Copy

/-! ## Euclidean geometry -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (b : Bundle E)

lemma charge_nonneg : 0 ≤ b.charge W :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (W_nonneg _) (bits_nonneg _)

lemma charge_le {s} (hb : b.On s) : b.charge W ≤ W s * b.load := by
  rw [Bundle.load,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (W_mono (hb.ends j)) (bits_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma star (p : Spatial K E) (x : b.Index → K) (o : E) :
    p.1 (tensorObj b.layout x) ≤ gather b o := by
  let L := Layout.atom o b.Index
  have h : Fits p.1 (tensorObj L x) 0 :=
    fun _ => (p.1.pure_cost _ (Layout.at_atom o x).pure).le
  have g := Fits.relay (I := Σ j, b.P j) (M := b.layout) (D := fun j => b.A j.1)
    h (fun j u => u j.1 j.2) (fun j => b.loc j.1 j.2) (fun _ => o)
    (fun _ => Layout.at_atom _ _) (fun _ => b.at_port _ _)
    (fun _ _ e => funext fun j => funext fun i => e ⟨j,i⟩)
  simp only [zero_add, p.2, Fintype.sum_sigma, ← Finset.sum_mul] at g
  simp_rw [mul_comm _ (bits _)] at g
  exact g.apply (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (bits_nonneg _) (Finset.sum_nonneg fun _ _ => dist_nonneg))

omit [MeasurableSpace E] [BorelSpace E] in
lemma gather_min (s : Finset E) (hb : b.On s) :
    ∃ o, (∀ y, gather b o ≤ gather b y) ∧
      gather b o ≤ Metric.diam (s : Set E) * bits b.Index := by
  let r := Metric.diam (s : Set E)
  obtain ⟨z,hz⟩ : ∃ z : E, ∀ x ∈ s, dist x z ≤ r := by
    rcases s.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact ⟨0,by simp⟩
    exact ⟨z,fun _ hx => Metric.dist_le_diam_of_mem s.finite_toSet.isBounded hx hz⟩
  have : Continuous (gather b) := by unfold gather; fun_prop
  have hr : z ∈ Metric.closedBall z (2*r) := Metric.mem_closedBall_self (mul_nonneg
    (by norm_num) Metric.diam_nonneg)
  obtain ⟨o,_,g⟩ := (isCompact_closedBall z (2*r)).exists_isMinOn ⟨z,hr⟩ this.continuousOn
  refine ⟨o,fun y => ?_, (g hr).trans ?_⟩
  · by_cases h : dist y z ≤ 2*r
    · exact g h
    apply (g hr).trans
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => by
        linarith [hz _ (hb j i), dist_triangle_left y z (b.loc j i)])
      (bits_nonneg _)
  rw [Bundle.bits_index, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : (∑ i, dist (b.loc j i) z) ≤ ∑ _ : b.P j, r :=
    Finset.sum_le_sum (fun i _ => hz _ (hb j i))
  apply (mul_le_mul_of_nonneg_left h (bits_nonneg _)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ ≤ r * _
  exact le_of_eq (by ring)

lemma geometry {F : Type} [RCLike F] (laws : Calculus F E)
    (flat : AdmitsRationalPrice E) (s : Finset E) (hb : b.On s) :
    (∀ (x : b.Index → F) (o : E), excess b x ≤ gather b o - b.charge W) ∧
    excess b (0 : b.Index → F) = 0 ∧
    ∃ o : E, (∀ y, gather b o ≤ gather b y) ∧
      gather b o - b.charge W ≤ Metric.diam (s : Set E) * bits b.Index := by
  have h := laws.exists_spatial flat
  obtain ⟨o,g,k⟩ := gather_min b s hb
  have c := charge_nonneg b
  refine ⟨?_, ?_, o,g, (sub_le_self _ c).trans k⟩
  · intro x a
    obtain ⟨p,hp⟩ := laws.attains h (tensorObj b.layout x)
    apply max_le
    · exact sub_nonneg.mpr ((laws.ideal p b).symm.trans_le (star b p (b.Y F) a))
    · exact sub_le_sub (hp.symm.trans_le (star b p x a)) le_rfl
  · obtain ⟨p,hp⟩ := laws.attains h (tensorObj b.layout 0)
    rw [excess,←hp, tensorObj_zero.mpr rfl, Price.zero, max_eq_left]
    exact sub_nonpos.mpr c

end Copy
end OAI.NumberTheory.Transcendence.TensorRate
