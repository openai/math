module

public import OAI.NumberTheory.Transcendence.Groups.Root.Chamber
public import OAI.NumberTheory.Transcendence.Groups.Root.Highest

/-!
# Triangular decomposition, highest weight modules, depth

Using the positive system chosen by a regular grading, we construct
a module with coefficients indexed by positive words (`Chamber.Model`).

* The module is spanned by weight vectors.
* A weight differs from the top by a sum of positive roots; indeed
each nonzero coefficient supplies such a word, with length bounded
by depth.
* For the module to be finite-dimensional it suffices to ensure
reflection invariance of its weights.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}

namespace Chamber

variable (C : Chamber L T)
variable {χ ψ : T →* ℂˣ} {r : ℝ → Prop} {x y : lieOf L}

def band (r : ℝ → Prop) : Submodule ℂ (lieOf L) :=
  ⨆ χ : {χ // r (C.height χ)}, adjWeight C.torus.le χ.val

lemma le_band (hr : r (C.height χ)) : adjWeight C.torus.le χ ≤ C.band r :=
  le_iSup (fun χ : {χ // r (C.height χ)} => adjWeight C.torus.le χ.val) ⟨_,hr⟩

lemma mem_band (hx : InWeight L χ x.val) (hr : r (C.height χ)) : x ∈ C.band r :=
  C.le_band hr ((mem_adjWeight _ _ _).mpr hx)

lemma band_induction (hx : x ∈ C.band r) {p : lieOf L → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (gen : ∀ {χ : T →* ℂˣ} (_ : Regular χ) (_ : r (C.height χ)), ∀ x : lieOf L, x.val ≠ 0 →
      InWeight L χ x.val → p x) : p x := by
  refine Submodule.iSup_induction (motive := p) _ hx ?_ zero add
  intro χ y hy
  by_cases hn : y.val = 0
  · rw [show y = 0 from Subtype.ext hn]; exact zero
  rw [mem_adjWeight] at hy
  exact gen (hy.regular C.torus.le hn) χ.prop y hn hy

lemma band_bracket (hx : x ∈ C.band r) (hy : y ∈ C.band r) (M : Submodule ℂ (lieOf L))
    (gen : ∀ {χ ψ : T →* ℂˣ} (_ : Regular χ) (_ : Regular ψ) (_ : r (C.height χ))
      (_ : r (C.height ψ)), ∀ x y : lieOf L, x.val ≠ 0 → y.val ≠ 0 →
      InWeight L χ x.val → InWeight L ψ y.val → ⁅x,y⁆ ∈ M) : ⁅x,y⁆ ∈ M := by
  refine C.band_induction hx (p := fun x => ⁅x,y⁆ ∈ M) (by simp)
    (fun _ _ a b => by rw [add_lie]; exact M.add_mem a b) ?_
  intro χ hχ hr x hx hw
  refine C.band_induction hy (p := fun y => ⁅x,y⁆ ∈ M) (by simp)
    (fun _ _ a b => by rw [lie_add]; exact M.add_mem a b) ?_
  exact fun hψ hs _ hy' hw' => gen hχ hψ hr hs _ _ hx hy' hw hw'

lemma band_closed (ha : ∀ a b, r a → r b → r (a+b))
    (hx : x ∈ C.band r) (hy : y ∈ C.band r) : ⁅x,y⁆ ∈ C.band r := by
  refine C.band_bracket hx hy _ ?_
  intro χ ψ hχ hψ hr hs x y _ _ hx' hy'
  exact C.mem_band (hx'.bracket hy') (by rw [C.height_mul hχ hψ]; exact ha _ _ hr hs)

abbrev plus := C.band (0 < ·)
abbrev minus := C.band (· ≤ 0)

lemma split_band : IsCompl C.plus C.minus := by
  have hi : iSupIndep (adjWeight C.torus.le) := independent_charWeight _
  constructor
  · rw [plus,minus,band,band]
    simp only [iSup_subtype]
    exact hi.disjoint_biSup_biSup (s := {χ | 0 < C.height χ}) (t := {χ | C.height χ ≤ 0})
      (Set.disjoint_left.mpr (fun χ hs ht => not_lt.mpr (show C.height χ ≤ 0 from ht) hs))
  · apply codisjoint_iff.mpr
    apply top_unique
    rw [← iSup_adjWeight C.torus.toIsTorus C.torus.le]
    refine iSup_le fun χ => ?_
    obtain h|h := lt_or_ge 0 (C.height χ)
    · exact le_sup_of_le_left (C.le_band h)
    · exact le_sup_of_le_right (C.le_band h)

lemma plus_basis :
    ∃ (I : Type) (_ : Finite I) (b : Module.Basis I ℂ C.plus),
      ∀ i, ∃ χ, C.Positive χ ∧ InWeight L χ (b i).val.val := by
  let f := fun χ : {χ // 0 < C.height χ} =>
    (adjWeight C.torus.le χ.val).comap C.plus.subtype
  have ht : ⨆ χ, f χ = ⊤ := by
    apply Submodule.map_injective_of_injective C.plus.subtype_injective
    rw [Submodule.map_iSup,Submodule.map_subtype_top]
    suffices ∀ χ : {χ // 0 < C.height χ},
        (f χ).map C.plus.subtype = adjWeight C.torus.le χ.val from by
      simp_rw [this]
      rfl
    intro χ
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr le_rfl)
    exact fun x hx => ⟨⟨x,C.le_band χ.prop hx⟩,hx,rfl⟩
  obtain ⟨b,w,hw⟩ := exists_basis_of_iSup f ht (Module.finBasis ℂ C.plus)
  refine ⟨_, inferInstance, b, fun i => ?_⟩
  have hi := (mem_adjWeight C.torus.le (w i).val (b i).val).mp (hw i)
  have hn : (b i).val.val ≠ 0 := fun e => b.ne_zero i (Subtype.ext (Subtype.ext e))
  refine ⟨_,⟨⟨?_,hi.regular C.torus.le hn,_,hn,hi⟩,(w i).prop⟩,hi⟩
  exact fun e => (w i).prop.ne' (by rw [e,C.height_one])

abbrev hIn := into C.torus.le

lemma extend_weight [TorusTheory] (β : Weight T) :
    ∃ l : Module.Dual ℂ (lieOf L),
      (∀ h, l (C.hIn h) = β h) ∧
      (∀ {χ : T →* ℂˣ}, χ ≠ 1 → ∀ x : lieOf L, InWeight L χ x.val → l x = 0) ∧
      (∀ x ∈ C.plus, l x = 0) ∧
      ∀ x ∈ C.minus, ∀ y ∈ C.minus, l ⁅x,y⁆ = 0 := by
  obtain ⟨a,rfl⟩ := traceDual_onto C.torus.toIsTorus β
  let l := traceDual L (C.hIn a)
  have hz {χ : T →* ℂˣ} (hn : χ ≠ 1) (x : lieOf L) (hx : InWeight L χ x.val) : l x = 0 :=
    (C.weight_one.mpr a.prop).trace_orthogonal hx (fun h => hn (h.trans (inv_one (G := T →* ℂˣ))))
  refine ⟨l, fun _ => rfl, hz, fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine C.band_induction hx (p := fun x => l x = 0) (map_zero l)
      (fun _ _ u v => by rw [map_add,u,v,add_zero]) ?_
    intro χ _ hp _ _ hw
    exact hz (fun e => hp.ne' (by rw [e,C.height_one])) _ hw
  · refine C.band_bracket hx hy (LinearMap.ker l) ?_
    intro χ ψ hχ hψ hr hs u v hu _ hu' hv'
    by_cases hn : χ * ψ ≠ 1
    · exact hz hn _ (hu'.bracket hv')
    push Not at hn
    have he : C.height χ = 0 := by
      have h := C.height_mul hχ hψ
      rw [hn,C.height_one] at h
      linarith
    have heq : χ = 1 := by
      by_contra hne
      exact C.height_ne_zero ⟨hne,hχ,_,hu,hu'⟩ he
    change (a.val * ⁅u.val,v.val⁆).trace = 0
    rw [trace_mul_comm,hu'.trace_act C.torus.le,heq,diff_one,LinearMap.zero_apply,zero_mul]

structure Model (β : Weight T) (V : Type) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (lieOf L) V] where
  v : V
  cyclic : Highest.Cyclic ℂ (lieOf L) v
  high {χ : T →* ℂˣ} (hp : C.Positive χ) (x : lieOf L) (hx : InWeight L χ x.val) : ⁅x,v⁆ = 0
  I : Type
  finite : Finite I
  letter : I → lieOf L
  positive (i) : ∃ χ, C.Positive χ ∧ InWeight L χ (letter i).val
  c : List I → V →ₗ[ℂ] ℂ
  detect (u) : (∀ w, c w u = 0) → u = 0
  cons (i u w) : c (i :: w) u = c w ⁅letter i,u⁆
  one : c [] v = 1
  top (y u) : c [] ⁅C.hIn y,u⁆ = β y * c [] u
  low {χ : T →* ℂˣ} (hp : C.Positive χ) (x : lieOf L) (hx : InWeight L χ⁻¹ x.val)
    (u) : c [] ⁅x,u⁆ = 0

theorem exists_model [TorusTheory] (β : Weight T) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : LieRingModule (lieOf L) V) (_ : LieModule ℂ (lieOf L) V),
      Nonempty (C.Model β V) := by
  obtain ⟨I,hf,b,hb⟩ := C.plus_basis
  obtain ⟨l,hl,hz,hk,hc⟩ := C.extend_weight β
  let H : Highest.Setup ℂ (lieOf L) I :=
    { P := C.plus
      B := C.minus
      split := C.split_band
      pos := C.band_closed (r := (0 < ·)) (fun _ _ => add_pos)
      nonpos := C.band_closed (r := (· ≤ 0)) (fun _ _ => add_nonpos)
      basis := b
      wt := l
      killed := hk _
      character := fun hx hy => hc _ hx _ hy }
  obtain ⟨V,a,m,r,t,v,c,cyc,ho,hh,hw,hs,hd⟩ := Highest.exists_module H
  refine ⟨V,a,m,r,t,⟨⟨v,cyc,?_,I,hf,H.letter,hb,c,hd,hs,ho,?_,?_⟩⟩⟩
  · exact fun hp x hx => hh x (C.mem_band hx hp.pos)
  · intro y u
    rw [← hl]
    have hym : C.hIn y ∈ C.minus :=
      C.mem_band (C.weight_one.mpr y.prop) (le_of_eq C.height_one)
    exact hw _ hym u
  · intro χ hp x hx u
    have hm : x ∈ C.minus :=
      C.mem_band hx (by rw [C.height_inv hp.regular]; exact neg_nonpos.mpr hp.pos.le)
    have he : H.wt x = 0 := hz ((inv_ne_one (a := χ)).mpr hp.ne) x hx
    rw [hw _ hm,he,zero_mul]

lemma h_lie (hx : InWeight L χ x.val) (z : lieOf T) :
    ⁅C.hIn z,x⁆ = diff χ z • x := Subtype.ext (hx.act C.torus.le z)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule (lieOf L) V]

def Eigen (η : Weight T) (u : V) : Prop :=
  ∀ z : lieOf T, ⁅C.hIn z,u⁆ = η z • u

variable (V)

def Occurs (η : Weight T) : Prop :=
  ∃ u : V, C.Eigen η u ∧ u ≠ 0

variable [LieModule ℂ (lieOf L) V]

def eigenspace (η : Weight T) : Submodule ℂ V where
  carrier := {u | C.Eigen η u}
  zero_mem' z := by rw [lie_zero,smul_zero]
  add_mem' ha hb z := by rw [lie_add,ha z,hb z,smul_add]
  smul_mem' c _ hu z := by rw [lie_smul,hu z,smul_comm]

variable {V C}
variable {β η : Weight T} {u : V}

lemma Eigen.shift (hu : C.Eigen η u) (hx : InWeight L χ x.val) :
    C.Eigen (η + diff χ) ⁅x,u⁆ := by
  intro z
  rw [leibniz_lie,C.h_lie hx,hu z,smul_lie,lie_smul,
    LinearMap.add_apply,add_smul,add_comm]

namespace Model

variable (M : C.Model β V)
include M

omit [LieModule ℂ (lieOf L) V] in
lemma nonzero : M.v ≠ 0 := by
  intro h
  have he := M.one
  rw [h,map_zero] at he
  exact zero_ne_one he

omit [LieModule ℂ (lieOf L) V] in
lemma vanishes (h : M.c [] u = 0)
    (hp : ∀ {χ}, C.Positive χ → ∀ x : lieOf L, InWeight L χ x.val → ⁅x,u⁆ = 0) :
    u = 0 := by
  apply M.detect
  intro w
  cases w with
  | nil => exact h
  | cons i w =>
    obtain ⟨_,hi,hx⟩ := M.positive i
    rw [M.cons,hp hi _ hx,map_zero]

lemma highest : C.Eigen β M.v := by
  intro z
  rw [← sub_eq_zero]
  apply M.vanishes
  · rw [map_sub,map_smul,M.top,smul_eq_mul,sub_self]
  · intro χ hp x hx
    rw [lie_sub,leibniz_lie,← lie_skew x (C.hIn z),C.h_lie hx,neg_lie,smul_lie,
      lie_smul,M.high hp x hx,smul_zero,neg_zero,lie_zero,add_zero,smul_zero,sub_self]

lemma span : ⨆ η, C.eigenspace V η = ⊤ := by
  let W := ⨆ η, C.eigenspace V η
  have add (a b : V) (ha : a ∈ W) (hb : b ∈ W) : a+b ∈ W := W.add_mem ha hb
  have sub {η : Weight T} {u : V} (hu : C.Eigen η u) : u ∈ W :=
    le_iSup (C.eigenspace V) η hu
  have stable (x : lieOf L) (u : V) (hu : u ∈ W) : ⁅x,u⁆ ∈ W := by
    refine Submodule.iSup_induction (motive := fun a => ⁅x,a⁆ ∈ W) _ hu ?_ (by simp)
      (fun _ _ ha hb => by rw [lie_add]; exact add _ _ ha hb)
    intro η a ha
    have hx : x ∈ ⨆ χ, adjWeight C.torus.le χ :=
      (iSup_adjWeight C.torus.toIsTorus C.torus.le).ge Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun x => ⁅x,a⁆ ∈ W) _ hx ?_ (by simp)
      (fun _ _ h₁ h₂ => by rw [add_lie]; exact add _ _ h₁ h₂)
    intro χ y hy
    exact sub (Eigen.shift (show C.Eigen η a from ha) ((mem_adjWeight _ _ _).mp hy))
  exact top_unique fun u _ => M.cyclic W (sub M.highest) stable u

lemma support_bound (hu : C.Eigen η u) (w : List M.I) (hw : M.c w u ≠ 0) :
    (w.length : ℝ) ≤ C.level β - C.level η ∧
    (∀ z, C.CommonZero z → η z = β z) ∧
    (∀ y : cocharacters T, β (incl y) - η (incl y) ∈ ints) := by
  induction w generalizing η u with
  | nil =>
    have e : η = β := by
      refine LinearMap.ext fun z => mul_right_cancel₀ hw ?_
      rw [← M.top,hu z,map_smul,smul_eq_mul]
    simp [e]
  | cons i w ih =>
    obtain ⟨χ,hp,hx⟩ := M.positive i
    rw [M.cons] at hw
    obtain ⟨hle,hz,hi⟩ := ih (hu.shift hx) hw
    rw [C.level_add, ← height] at hle
    simp only [LinearMap.add_apply] at hz hi
    refine ⟨?_,fun z hm => ?_,fun y => ?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [hp.one_le]
    · rw [← hz _ hm,hm hp,add_zero]
    · simpa [← sub_sub] using ints.add_mem (hi y)
        (diff_mem_ints C.torus.toIsTorus hp.regular y)

lemma weight_bound (h : C.Occurs V η) :
    C.level η ≤ C.level β ∧
    (∀ z, C.CommonZero z → η z = β z) ∧
    (∀ y : cocharacters T, β (incl y) - η (incl y) ∈ ints) := by
  obtain ⟨u,hu,hne⟩ := h
  obtain ⟨w,hw⟩ : ∃ w, M.c w u ≠ 0 := by
    by_contra! he
    exact hne (M.detect u he)
  obtain ⟨hle,hz,hi⟩ := M.support_bound hu w hw
  exact ⟨sub_nonneg.mp ((Nat.cast_nonneg _).trans hle),hz,hi⟩

omit [LieModule ℂ (lieOf L) V] in
lemma finite_words (N : ℕ) : {w : List M.I | w.length ≤ N}.Finite := by
  have := M.finite
  induction N with
  | zero => simp
  | succ N ih =>
    refine (((Set.finite_univ (α := M.I)).prod ih |>.image (fun p => p.1 :: p.2)).insert
      []).subset ?_
    intro w hw
    cases w with
    | nil => exact Set.mem_insert _ _
    | cons i w =>
      exact Set.mem_insert_of_mem _ ⟨(i,w),⟨trivial,Nat.le_of_succ_le_succ hw⟩,rfl⟩

lemma finite_dim [TorusTheory]
    (hinv : ∀ {χ h}, C.Simple χ → IsCoroot L χ h →
      ∀ η, C.Occurs V η → C.Occurs V (dualMirror χ h η)) :
    FiniteDimensional ℂ V := by
  obtain ⟨N,hN⟩ := C.bounded_depth β (C.Occurs V)
    (fun _ h => (M.weight_bound h).1)
    (fun _ hz _ h => (M.weight_bound h).2.1 _ hz) hinv
  have : Finite {w : List M.I // w.length ≤ N} := (M.finite_words N).to_subtype
  let f := LinearMap.pi (fun w : {w : List M.I // w.length ≤ N} => M.c w.val)
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).mpr ?_)
  intro u hu
  refine M.detect u (fun w => ?_)
  by_cases hw : w.length ≤ N
  · exact congrFun hu ⟨w,hw⟩
  suffices ⊤ ≤ LinearMap.ker (M.c w) from this (show u ∈ (⊤ : Submodule ℂ V) from trivial)
  rw [← M.span]
  refine iSup_le (fun η a ha => LinearMap.mem_ker.mpr ?_)
  by_contra hn
  have hle := (M.support_bound (show C.Eigen η a from ha) w hn).1
  have hoe : C.Occurs V η := ⟨a,ha,fun h0 => hn (by rw [h0,map_zero])⟩
  exact hw (by exact_mod_cast hle.trans (hN _ hoe))

end Model

end Chamber

end OAI.NumberTheory.Transcendence.Groups.Root
