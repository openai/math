module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Orbit
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Characteristic-two triangular test

This is a key combinatorial step of the independence proof. Working at
2 in the *Magnus* series, we track a leading word in the displacement
of a path. Commutation with Y modulo YY is part of the leading-symbol
test. This both kills the correction in the group commutator (so the
symbols simply undergo ordinary Lie bracket modulo YY) and forces
triangularity calculations onto the block alphabet.

Sources and approach are discussed in the Hoffman overview.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


abbrev F := ZMod 2
abbrev SF := NC F

def red : ℤ_[2] →+* F := PadicInt.toZMod

abbrev shadow (s : Γ) : SF := a.Δ red s

def visible : Probe where
  sees := Gap true
  factor h := ⟨h.left,h.right⟩
  rank := List.length
  rank_add _ _ := List.length_append

theorem sees_visible : SeesLength visible := rfl

local notation "X₀" => (X false : SF)
local notation "Y₀" => (X true : SF)

theorem self_add_f (f : SF) : f+f = 0 := by
  ext
  simp [CharTwo.add_self_eq_zero]

theorem neg_f (f : SF) : -f = f :=
  neg_eq_of_add_eq_zero_left (self_add_f f)

theorem sub_f (f g : SF) : f-g = f+g := by rw [sub_eq_add_neg,neg_f]

def adY (f : SF) := Y₀ * f - f * Y₀

structure Tri (f : SF) (u : List Bool) : Prop where
  ord : f.OrderGE (weight u)
  central : High visible (weight u + 1 + 1) (adY f)
  pivot : f (symbol u) = 1
  lower {v} (hw : weight v = weight u) (lt : v < u) : f (symbol v) = 0

namespace Tri

variable {f g : SF} {u v w : List Bool}

theorem gap_symbol (u : List Bool) : visible.sees (symbol u) :=
  (Gap.cons_iff.mp (symbol_spaced u)).1

theorem adY_sub : adY (f-g) = adY f - adY g := by
  unfold adY; rw [mul_sub,sub_mul]; abel

theorem congr (hf : Tri f u) (hg : g.OrderGE (weight u))
    (he : High visible (weight u+1) (g-f)) :
    Tri g u := by
  have eq (v) (h : weight v = weight u) : g (symbol v) = f (symbol v) := by
    have l : visible.rank (symbol v) < weight u + 1 := by
      show (symbol v).length < weight u + 1
      simp [h]
    simpa [sub_eq_zero] using he _ (gap_symbol v) l
  refine ⟨hg,?_,(eq _ rfl).trans hf.pivot, fun hw lt => (eq _ hw).trans (hf.lower hw lt)⟩
  have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
  have h : High visible (weight u+1+1) (adY (g-f)) :=
    ((hy.mul he).mono (by omega)).sub (he.mul hy)
  rw [adY_sub] at h
  simpa using h.add hf.central

theorem congr_order (hf : Tri f u) (he : (g-f).OrderGE (weight u+1)) : Tri g u :=
  hf.congr (extend_order (he.mono (by omega)) hf.ord) (sees_visible.high he)

/-- Leading multiplication uses a strict weight split. -/
theorem split_coeff (hf : f.OrderGE m) (hg : g.OrderGE n)
    {p q : List Bool} (hm : p.length = m) (hn : q.length = n) :
    (f*g) (p ++ q) = f p * g q := by
  rw [Series.mul_apply _ _ Bound.top_allows,sum_splits]
  rw [Finset.sum_eq_single_of_mem p.length (by simp)]
  · simp
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hf _ (by rw [List.length_take]; omega),zero_mul]
    · -- also need i in range if n=0
      rename_i hi
      simp at hi
      rw [hg _ (by rw [List.length_drop,List.length_append]; omega),mul_zero]

/-- A prefix ending in X gives a zero in the leader. -/
theorem must_end (hf : Tri f u) {p : List Bool} (hl : p.length = weight u)
    (hp : Spaced p) (hn : f p ≠ 0) :
    p.getLast? ≠ some false := by
  intro he
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp he
  have h := hf.central (true :: (q ++ [false])) hp
    (show (true :: _).length < _ by rw [List.length_cons,hl]; omega)
  apply hn
  rw [adY, Series.sub_apply, X_mul_apply_cons _ _ _ Bound.top_allows,
    ← List.cons_append, split_coeff hf.ord (orderGE_X _)
      (by simpa using hl) (by simp)] at h
  simpa using h

theorem symbol_cons (b : Bool) (w : List Bool) :
    symbol (b :: w) = symbol w ++ symbol [b] := symbol_append [b] w

private theorem block_split {x y : List Bool} (b : Bool)
    (h : symbol [b] = x ++ y) (hx : x.getLast? = some true) : y = [] := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  rw [List.append_assoc,List.singleton_append] at h
  cases b
  · change [false,false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,_|⟨_,p⟩⟩⟩ <;> simp at h
    exact h.2.2
  · change [false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,p⟩⟩ <;> simp at h
    exact h.2

theorem split_symbol {x y : List Bool}
    (h : x ++ y = symbol w) (hx : x.getLast? ≠ some false) :
    ∃ r s, w = r ++ s ∧ x = symbol s ∧ y = symbol r := by
  induction w generalizing y with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,h⟩
  | cons b w ih =>
    rw [symbol_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨p,e,rfl⟩|⟨p,rfl,e⟩
    · obtain ⟨r,s,rfl,rfl,rfl⟩ := ih e.symm
      exact ⟨b :: r,s,rfl,rfl,(symbol_cons ..).symm⟩
    cases he : p.getLast? with
    | none =>
      simp at he; subst p
      exact ⟨[b],w,rfl,by simp,e.symm⟩
    | some c =>
      cases c
      · exact (hx (by simp [he])).elim
      · obtain rfl := block_split b e he
        exact ⟨[],_,rfl,by rw [symbol_cons]; simpa using h, rfl⟩

theorem lower_mul (hf : Tri f u) (hg : Tri g v)
    (hw : weight w = weight (v ++ u)) (lt : w < v ++ u) :
    (f*g) (symbol w) = 0 := by
  rw [weight_append] at hw
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨p,q⟩ hpq => ?_
  have e : p ++ q = symbol w := mem_splits.mp hpq
  have hl := congrArg List.length e
  rw [List.length_append,symbol_length] at hl
  by_cases h : f p = 0
  · rw [h,zero_mul]
  rcases lt_trichotomy p.length (weight u) with hm|hm|hm
  · exact (h (hf.ord _ hm)).elim
  · have hp : Spaced p := by
      have hg := symbol_spaced w
      rw [← e,Spaced,← List.cons_append] at hg
      exact hg.left
    obtain ⟨r,s,rfl,rfl,rfl⟩ := split_symbol e (hf.must_end hm hp h)
    simp only [symbol_length] at hm hl
    have hr : weight r = weight v := by omega
    rcases lt_trichotomy r v with lt'|rfl|gt
    · rw [hg.lower hr lt',mul_zero]
    · exact (h (hf.lower hm ((lt_after_prefix _).mp lt))).elim
    · exact ((lt.trans (lt_append_left_of_not_prefix gt
        (not_prefix_of_wt hr.symm gt.ne) u)).not_ge (le_append r s)).elim
  · rw [hg.ord q (by omega),mul_zero]

/-- Triangularity is stable under the ordinary associative product, in
the reverse order corresponding to our Hoffman-word encoding. -/
theorem mul (hf : Tri f u) (hg : Tri g v) : Tri (f*g) (v ++ u) where
  ord := by rw [weight_append,Nat.add_comm]; exact hf.ord.mul hg.ord
  central := by
    rw [show adY (f*g) = adY f * g + f * adY g by
      simp only [adY,mul_sub,sub_mul,mul_assoc]; abel, weight_append]
    exact ((hf.central.mul (sees_visible.high hg.ord)).mono (by omega)).add
      (((sees_visible.high hf.ord).mul hg.central).mono (by omega))
  pivot := by
    rw [symbol_append,split_coeff hf.ord hg.ord (symbol_length _) (symbol_length _),
      hf.pivot,hg.pivot,mul_one]
  lower := hf.lower_mul hg

theorem sub_left (hf : Tri f u) (hg : Tri g v) (lt : v < u) (hw : weight v = weight u) :
    Tri (f-g) v where
  ord := (hw.symm ▸ hf.ord : f.OrderGE (weight v)).sub hg.ord
  central := by
    rw [adY_sub]
    apply High.sub _ hg.central
    rw [hw]; exact hf.central
  pivot := by rw [sub_f,Series.add_apply,hf.lower hw lt,hg.pivot,zero_add]
  lower hw' lt' := by rw [Series.sub_apply,hf.lower (hw'.trans hw) (lt'.trans lt),
    hg.lower hw' lt',sub_zero]

theorem bracket (hf : Tri f u) (hg : Tri g v) (lt : u ++ v < v ++ u) :
    Tri (f*g - g*f) (u ++ v) :=
  (hf.mul hg).sub_left (hg.mul hf) lt (by simp [add_comm])

theorem invisible_yy (n : ℕ) : High visible n (Y₀ * Y₀) := by
  intro w h _
  have ne : [true,true] ≠ w := by
    rintro rfl
    exact (Gap.cons_iff.mp h).2 rfl rfl
  simp [X,ne]

theorem invisible_double (f : SF) (n : ℕ) : High visible n (adY (adY f)) := by
  rw [show adY (adY f) = Y₀ * Y₀ * f + f * (Y₀ * Y₀) by
    unfold adY
    simp only [sub_f,mul_add,add_mul,mul_assoc]
    rw [add_assoc, ← add_assoc (Y₀ * (f * Y₀)),self_add_f,zero_add]]
  exact ((invisible_yy n).right f).add ((invisible_yy n).left f)

theorem eq_singleton {b : Bool} (h : weight v = weight [b]) : v = [b] := by
  rcases v with _|⟨c,_|⟨b',v⟩⟩
  · cases b <;> simp at h
  · cases c <;> cases b <;> simp_all
  · have := digit_ge c
    have := digit_ge b'
    cases b <;> simp at h <;> omega

theorem basis (b : Bool) :
    Tri (adY (W (List.replicate (digit b - 1) false))) [b] where
  ord := by
    have h := orderGE_W (R:=F) (b:=.top) (List.replicate (digit b - 1) false)
    have y := orderGE_X (R:=F) (b:=.top) true
    rw [List.length_replicate] at h
    have := digit_ge b
    rw [weight_cons,weight_nil]
    exact ((y.mul h).mono (by omega)).sub ((h.mul y).mono (by omega))
  central := invisible_double _ _
  pivot := by
    rw [show symbol [b] = List.replicate (digit b - 1) false ++ [true] by cases b <;> rfl,
      adY, sub_f]
    cases b <;> simp [X,List.replicate_succ]
  lower hw lt := (lt.ne (eq_singleton hw)).elim

end Tri

theorem bracket_xy : bracketXY F = adY X₀ := by
  rw [bracketXY,adY,sub_f,sub_f,add_comm]
  simp [X]

theorem tri_g : Tri (a.shadow a.g) [true] := by
  have h : Tri (adY X₀) [true] := Tri.basis true
  rw [← bracket_xy] at h
  exact h.congr_order (a.Δ_g red)

section three

private def err_c (i : Bool) : SF := a.act red a.c (X i) - X i

private theorem err_c_eq (i : Bool) :
    a.err_c i = X i * a.act red a.c (X i) := by
  have h := a.act_c red i
  rw [map_add,map_one,add_mul,one_mul,mul_add,mul_one,add_assoc,
      add_eq_left,← add_assoc] at h
  rw [err_c,sub_f,eq_neg_of_add_eq_zero_left h,neg_f]

private theorem err_order (i) : (a.err_c i).OrderGE 2 := by
  rw [err_c_eq]
  exact (orderGE_X _).mul (orderGE_one.mpr (a.augAct ..))

private theorem err_top (i) : (a.err_c i - X i * X i).OrderGE 3 := by
  rw [err_c_eq,← mul_sub]
  exact (orderGE_X _).mul (a.err_order i)

private theorem act_c_diff {f : SF} (h : f.OrderGE d) :
    (a.act red a.c f - f).OrderGE (1+d) := by
  rw [← high_iff]
  exact difference_length sees_all (a.augAct _ _) aug_id
    (fun i => high_iff.mpr (a.err_order i)) h

private theorem err_y : High visible 3 (a.err_c true) := by
  simpa using (sees_visible.high (a.err_top true)).add (Tri.invisible_yy 3)

private theorem act_c_bracket :
    Tri (a.act red a.c (bracketXY F) - bracketXY F) [false] := by
  have b : Tri (adY (X₀*X₀)) [false] := by
    rw [X,W_mul_W]
    exact Tri.basis false
  refine b.congr (a.act_c_diff (bracket_order _)) ?_
  let x := a.act red a.c X₀
  rw [bracket_xy,show _ - _ = (a.err_c true * x - x * a.err_c true)
    + adY (a.err_c false - X₀*X₀) from ?_]
  · have hx : High visible 1 x :=
      sees_visible.high (orderGE_one.mpr (a.augAct ..))
    have he := sees_visible.high (a.err_top false)
    have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
    exact ((a.err_y.mul hx).sub (hx.mul a.err_y)).add ((hy.mul he).sub (he.mul hy))
  · simp only [adY,x,err_c,map_sub,map_mul,mul_sub,sub_mul]; abel

theorem tri_three : Tri (a.shadow (comm a.c a.g)) [false] := by
  have h : Tri (a.shadow (a.c * a.g) - a.shadow (a.g * a.c)) [false] := by
    have e₁ := a.extend_right red a.c a.g
    have e₂ := a.extend_right red a.g a.c
    simp [sub_eq_zero] at e₁ e₂
    apply a.act_c_bracket.congr_order
    unfold shadow
    rw [e₁,e₂,sub_sub_sub_comm,← map_sub]
    exact a.act_c_diff (a.Δ_g red)
  apply h.congr_order
  simpa [comm] using (reflect_top (a.χ_swap ..) (reflect (a.χ_swap ..) h.ord)).neg

end three

section bracket

private theorem fifth (i : Bool) : ((1 + X i : SF)^5 - (1 + X i)).OrderGE 4 := by
  have frob (f : SF) : (1 + f)^2 = 1 + f^2 := by
    rw [sq,sq,add_mul,one_mul,mul_add,mul_one,add_assoc,
      ← add_assoc f,self_add_f,zero_add]
  rw [pow_succ,show 4=2*2 by rfl,pow_mul,frob,frob,add_mul,one_mul,add_sub_cancel_left,
    ← pow_mul]
  exact ((orderGE_X _).pow 4).mul_right _

variable {a} {u v : List Bool}

private theorem two_estimates (hs : Tri (a.shadow s) u)
    (hχ : a.χ s = 1 ∨ (s = a.g ∧ u = [true])) :
    a.Near red s allWords (weight u) ∧
      a.Near red s visible (weight u + 1) := by
  rcases hχ with h | ⟨rfl,rfl⟩
  · exact ⟨near h hs.ord, (a.inertia_one red h).approx (q:=X) (by simp) hs.central⟩
  · exact ⟨(a.inertia_g red).approx (q:=X)
      (fun i => high_iff.mpr ((fifth i).mono (by simp))) (commY_high hs.ord),
      (a.inertia_g red).approx (q:=X)
        (fun i => sees_visible.high (fifth i)) hs.central⟩

/-- The triangular test passes through commutators. -/
theorem triangular_comm
    (hs : Tri (a.shadow s) u) (ht : Tri (a.shadow t) v)
    (hχ : a.χ s = 1) (hτ : a.χ t = 1 ∨ (t = a.g ∧ v = [true]))
    (lt : u ++ v < v ++ u) :
    Tri (a.shadow (comm s t)) (u ++ v) := by
  obtain ⟨ns,ms⟩ := two_estimates hs (.inl hχ)
  obtain ⟨nt,mt⟩ := two_estimates ht hτ
  have hc := comm_order hs.ord ht.ord ns nt
  apply (hs.bracket ht lt).congr
  · rw [weight_append]; exact hc
  · rw [weight_append]; exact comm_approx sees_visible hs.ord ht.ord hc ms mt

theorem IA.square (hs : a.IA d s) :
    (a.shadow (s^2)).OrderGE (d+d) := by
  have h := translate hs.ker (hs.map red) (hs.map red)
  rw [sub_sub,self_add_f,sub_zero] at h
  rw [sq]
  exact h

theorem Tri.correct (hs : Tri (a.shadow s) u) (ht : a.IA d t) (h : weight u < d+d) :
    Tri (a.shadow (t^2 * s)) u :=
  hs.congr_order ((translate_order (ht.pow 2).ker ht.square s).mono (by omega))

end bracket

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

private theorem closed_full {I : Type*} [Finite I] [LinearOrder I]
    {S : Set (I → ℤ_[2])} (hc : IsClosed S)
    (hz : 0 ∈ S) (ha : ∀ x y, x ∈ S → y ∈ S → x+y ∈ S)
    (ht : ∀ i, ∃ v ∈ S, red (v i) = 1 ∧ ∀ j < i, red (v j) = 0)
    (x : I → ℤ_[2]) : x ∈ S := by
  have sm (v) (hv : v ∈ S) (r : ℤ_[2]) : r • v ∈ S := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp => exact hc.preimage (continuous_id.smul continuous_const)
    | ih n =>
      induction n with
      | zero => simpa
      | succ n ih => rw [Nat.cast_succ,add_smul,one_smul]; exact ha _ _ ih hv
  choose v hv diag lower using ht
  let := Fintype.ofFinite I
  let M : Matrix I I ℤ_[2] := Matrix.of (fun i j => v j i)
  have eq : red M.det = 1 := by
    rw [RingHom.map_det, Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => diag i
    · intro i j h; exact lower j i h
  have sur : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact ne_zero_of_eq_one eq
  obtain ⟨y,rfl⟩ := sur x
  rw [show M.mulVec y = ∑ i, y i • v i by
    ext; simp [Matrix.mulVec,M,dotProduct,mul_comm]]
  exact Finset.sum_induction _ _ ha hz (fun i _ => sm _ (hv i) _)

def ordinary (l : Ly) : List Bool := symbol l.1

theorem ordinary_length (l : Ly) : (ordinary l).length = degLy l := symbol_length l.1

theorem z_length (hn : 1 ≤ n) : (code [n]).length = n := code_length (by simpa)

def Flat (n : ℕ) (s : Γ) : Prop := a.delta s (code [n]) = 0

/-- Tests in degree n (for n ≥ 3). -/
def Tests (n : ℕ) : Prop := ∀ l : Ly, degLy l = n →
  ∃ s, a.IA n s ∧ Tri (a.shadow s) l.1 ∧ (Several l → a.Flat n s)

/-- Detection through the Lyndon coordinates in degree n. -/
def Detection (n : ℕ) : Prop := ∀ s, a.IA n s →
  (∀ l, degLy l = n → a.delta s (ordinary l) = 0) →
  a.IA (n+1) s

variable {a}

private theorem lift_cond (ht : a.Tests n) (hn : 3 ≤ n) (flat : Prop) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ (flat → a.Flat n s) ∧
      ∀ l, degLy l = n → (flat → Several l) → a.delta s (ordinary l) = x l := by
  let I := {l // degLy l = n ∧ (flat → Several l)}
  let f (s : Γ) (i : I) := a.delta s (ordinary i.1)
  let S := {s | a.IA n s} ∩ {s | flat → a.Flat n s}
  suffices (fun i => x i.1) ∈ f '' S by
    obtain ⟨s,⟨hi,hf⟩,e⟩ := this
    exact ⟨s,hi,hf,fun l hl hm => congrFun e ⟨l,hl,hm⟩⟩
  have : Finite I := Finite.of_injective (fun i => (⟨i.1.1,i.2.1⟩ : HWords n)) (by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : HWords n => w.1) h)))
  apply closed_full
  · have hf : Continuous f := continuous_pi fun _ => a.continuous_delta _
    refine (((a.compact_ia n).inter_right ?_).image hf).isClosed
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (a.continuous_delta _) continuous_const)
  · exact ⟨1,by simp [S,Flat,delta],by ext; simp [f,delta]⟩
  · rintro _ _ ⟨s,⟨hi,hf⟩,rfl⟩ ⟨t,⟨hj,hg⟩,rfl⟩
    change a.IA n t at hj
    refine ⟨t*s, ⟨hj.mul hi,?_⟩, ?_⟩
    · intro h
      rw [Flat,hj.mul_apply _ (z_length (by omega)).le,hf h,hg h,add_zero]
    · funext i
      exact hj.mul_apply s ((ordinary_length _).trans i.2.1).le
  · intro i
    obtain ⟨s,hi,hp,hf⟩ := ht i.1 i.2.1
    refine ⟨f s, ⟨s,⟨hi, fun h => hf (i.2.2 h)⟩,rfl⟩, ?_, fun j h => ?_⟩
    · dsimp [f]; rw [← Δ_apply]
      exact hp.pivot
    · dsimp [f]; rw [← Δ_apply]
      exact hp.lower (j.2.1.trans i.2.1.symm) h

theorem Tests.lift (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ ∀ l, degLy l = n → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn False x

theorem Tests.liftSeveral (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ a.Flat n s ∧
      ∀ l, degLy l = n → Several l → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn True x

/-- One correction step. -/
private theorem correct_step {u : List Bool}
    (ht : a.Tests d) (hd : a.Detection d)
    (h : 3 ≤ d) (hw : d < weight u) (hw' : weight u < d+d)
    (hex : ∃ s, a.IA d s ∧ Tri (a.shadow s) u) :
    ∃ s, a.IA (d+1) s ∧ Tri (a.shadow s) u := by
  obtain ⟨s,hs,hp⟩ := hex
  have ex (l : Ly) : ∃ x, degLy l = d → -a.delta s (ordinary l) = 2*x := by
    by_cases hl : degLy l = d
    · have dv : 2 ∣ -a.delta s (ordinary l) := by
        have e : red (-a.delta s (ordinary l)) = 0 := by
          rw [map_neg,←Δ_apply]
          have hz : a.shadow s (ordinary l) = 0 := hp.ord _ (by rwa [ordinary_length,hl])
          rw [show a.Δ red s = a.shadow s from rfl,hz,neg_zero]
        change _ ∈ RingHom.ker PadicInt.toZMod at e
        rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton,Nat.cast_ofNat] at e
      obtain ⟨x,e⟩ := dv
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose x hx using ex
  obtain ⟨t,it,eq⟩ := ht.lift h x
  refine ⟨_, hd _ ((it.pow 2).mul hs) ?_, hp.correct it hw'⟩
  intro l hl
  have hll := ((ordinary_length l).trans hl).le
  rw [(it.pow 2).mul_apply _ hll,it.pow_apply _ hll,eq l hl,Nat.cast_ofNat,
    ← hx _ hl,add_neg_cancel]

theorem ge_three {w : List Bool} (h : Lyndon w) (hne : w ≠ [true]) :
    3 ≤ weight w := by
  obtain ⟨_,rfl⟩ := h.starts_three hne
  simp

/-- Produce all tests of a given weight, assuming tests and detection
for previous weights. -/
theorem tests_step (hn : 3 ≤ n) (ih : ∀ d, 3 ≤ d → d < n → a.Tests d ∧ a.Detection d) :
    a.Tests n := by
  rintro ⟨w,hw⟩ h
  change weight w = n at h
  subst n
  rcases hw.cases with rfl | ⟨k,rfl⟩ | hm
  · simp at hn
  · suffices ∃ s, a.IA (weight (singleThree k)) s ∧ Tri (a.shadow s) (singleThree k) by
      obtain ⟨s,hi,hp⟩ := this
      exact ⟨s,hi,hp,fun h => (not_several_oneThree k h).elim⟩
    cases k with
    | zero => exact ⟨_, a.ker_ia (a.χ_comm ..), a.tri_three⟩
    | succ k =>
      let d := weight (singleThree k)
      have hd : 3 ≤ d := by simp [d]
      have he : weight (singleThree (k+1)) = d+1+1 := by simp [d]; omega
      obtain ⟨ht,hdet⟩ := ih d hd (by omega)
      obtain ⟨ht',hdet'⟩ := ih (d+1) (by omega) (by omega)
      rw [he]
      refine correct_step ht' hdet' (by omega) (by omega) (by omega)
        (correct_step ht hdet hd (by omega) (by omega) ?_)
      obtain ⟨s,hi,hp,-⟩ := ht (oneThree k) rfl
      rw [singleThree_succ]
      exact ⟨comm s a.g, hi.comm_normal _, triangular_comm hp a.tri_g hi.ker
        (.inr ⟨rfl,rfl⟩) (List.cons_lt_cons_iff.mpr (.inl (by decide)))⟩
  · obtain ⟨u,v,rfl,hu,hv,hun,hvn,lt⟩ := hw.split hm
    rw [weight_append] at hn ih ⊢
    have h1 := ge_three hu hun
    have h2 := ge_three hv hvn
    obtain ⟨s,hs,hp,-⟩ := (ih _ h1 (by omega)).1 ⟨u,hu⟩ rfl
    obtain ⟨t,ht,hq,-⟩ := (ih _ h2 (by omega)).1 ⟨v,hv⟩ rfl
    have hc := hs.comm_add ht
    refine ⟨_,hc,triangular_comm hp hq hs.ker (.inl ht.ker) lt,fun _ => ?_⟩
    exact a.delta_zero hc.ord (z_length (by omega)).le
      (sub_eq_zero.mp (move_comm (by simp [code_count_true]) hs.ker ht.ker))

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
