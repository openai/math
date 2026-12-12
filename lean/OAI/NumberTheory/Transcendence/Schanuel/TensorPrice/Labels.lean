module

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)

/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)

lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]

lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]

end Raw
end

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)

lemma d_width (g : I → S) (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _

lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]

/-- Width is price per bit (adapt Profile.sh_eq). -/
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]

lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end Price

/-! ### Shared selection -/

/-- Supply a sum by a common source and a shared label. -/
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))

lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y : r.X) := (if y = x then (1:K) else 0) * r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x, u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a

lemma Price.cost [Finite I] (p : Price K S) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)

/-! ### The power unit and comparison -/

def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

lemma coin_large (x : Obj K S) :
    ∀ᶠ n in atTop, ((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]

lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩

lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))

end Compare

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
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

namespace Price
variable (p : Price K S)

lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t : X → K) (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj + (∑ i, p.d (a i) (b i)) * bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge, Finset.sum_mul]; rfl)

lemma pure_cost (r : Raw K S) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)

lemma colocate (x : Obj K S') (a : S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure

lemma width_star [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj) + _ ≤ _
  simp_rw [p.colocate, zero_add, bits_two, mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))

lemma move (r : Raw K S') (s : Finset S') (hs : r.lay.supp ⊆ s) (f g : S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : s) (x : r.X) := (r.lay.coord i x).out
  have h (i : s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi : i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k

lemma empty_sites [IsEmpty S] (x : Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))

lemma bound (D : S → S → ℝ) (x : Obj K S) :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅, fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, D i a) * bits r.X, insert a s, fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))

lemma compact (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩

lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩

end Price

/-! ### Sharp shared-label summation -/

section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]

/-- A sum is transactionally attainable, paying a shared label. -/
lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _

namespace Price
variable (p : Price K S)

lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩

lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩

lemma ρ_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p.ρ (Raw.of L (∑ j, t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj * 2 ^ (p.width g * bits J) := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k

end Price

end Sum

/-- Compatibility with earlier flat profiles, in the complex plane case. -/
lemma profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L : Layout Plane X) t :=
    if _ : Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L : Layout Plane X) t : r L t = p.ρ (Raw.of L t).obj :=
    dite_eq_left (by assumption)
  let v : Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr, p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i : s) := (i : Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩

/-! ### Wire laws in the complex case -/
open WireGeometry

def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

lemma Price.complex_laws [PriceGeometry] (p : Price ℂ S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws (p.pull f).logPrice
  -- As WireGeometry.Local.laws
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
