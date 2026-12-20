module
public import OAI.NumberTheory.RankCircuits.Cash.Field
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Rich.Petit
public import OAI.NumberTheory.RankCircuits.Igneous.Giant
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Igneous ScaleSeq

@[trop_unfold] abbrev codeBudget := QS 50000000

def FitsCode (I : Obj.{0}) :=
  HFinite I ∧ ∃ b, codeBudget.Mod b ∧ (hcard I : ℝˢ) ≤ hexp b

variable {I : Obj} {J K : Obj.{0}}

theorem FitsCode.prod (h : FitsCode J) (k : FitsCode K) : FitsCode (J ×ᵢ K) := by
  obtain ⟨f,b,m,g⟩ := h
  obtain ⟨f',b',m',g'⟩ := k
  refine ⟨by standardize with f f'; infer_instance,b+b',by trop,?_⟩
  standardize with g g'
  rw [Nat.card_prod,Nat.cast_mul,Real.exp_add]
  gcongr

theorem FitsCode.small (J) (h : codeBudget.Small J) : FitsCode J := by
  refine ⟨codeBudget.small_hFinite _,_,codeBudget.small_mod J,?_⟩
  standardize; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem FitsCode.of_top (J) [topS.Small J] : FitsCode J :=
  small J (Scale.Small.mono (G:=topS) inferInstance (by trop))

theorem FitsCode.hom [topS.Small J] (k : FitsCode K) : FitsCode (J ⟶ᵢ K) := by
  obtain ⟨f,b,m,g⟩ := k
  have f' := topS.small_hFinite J
  refine ⟨by standardize with f f'; infer_instance,hcard J * b, by trop [topS.small_mod J],?_⟩
  standardize with f f' g
  rw [Nat.card_fun,Nat.cast_pow,Real.exp_nat_mul]
  gcongr

theorem FitsCode.testable (h : FitsCode J) : Testable J := by
  obtain ⟨f,b,m,g⟩ := h
  have h' : hexp b ≤ Cloud 1 := by
    have : b ≤ Slack 1 := by trop
    unfold Cloud
    standardize with this
    gcongr
  rw [testable_iff_card]
  trop [Cloud_below (show 0 < 1 by decide)]

def CodeRel (R : I → I → Prop) :=
  ∃ J, FitsCode J ∧ ∃ c : I ⟶ᵢ J, ∀ i i', c i = c i' → R i i'

/-- Variation captured by an internal short code. This facilitates
optimization (even if the template domain is too large directly)
— combined with legality, get Petit. -/
def Code {α : Sort*} (f : I → α) := CodeRel fun i j => f i = f j

variable {R S : I → I → Prop} {α : Sort*}

theorem encode (f : I → J) (h : FitsCode J)
    (hf : IsInternal f := by is_internal) : Code f := by
  obtain ⟨f,rfl⟩ := hf
  exact ⟨_,h,f,by simp⟩

theorem encodeSmall [topS.Small J] (f : I → J)
    (hf : IsInternal f := by is_internal) : Code f :=
  encode f (FitsCode.of_top _) hf

theorem CodeRel.expand (h : CodeRel R) (f : ∀ i j, R i j → S i j) : CodeRel S :=
  let ⟨_,h,c,m⟩ := h
  ⟨_,h,c,fun i j e => f _ _ (m i j e)⟩

theorem CodeRel.all (f : ∀ i j, R i j) : CodeRel R :=
  ⟨fixed Unit, FitsCode.of_top _, iconst I (std ()),fun _ _ _ => f ..⟩

theorem CodeRel.mp (h : CodeRel R) (f : CodeRel (fun i j => R i j → S i j)) :
    CodeRel S := by
  obtain ⟨_,h,c,m⟩ := h
  obtain ⟨_,k,d,n⟩ := f
  refine CodeRel.expand (encode (fun i => ipair (c i) (d i)) (h.prod k)) ?_
  intro i j e
  exact n i j (by simpa using congrArg isnd e) (m i j (by simpa using congrArg ifst e))

macro "code_via" "[" hs:term,* "]" : tactic => do
  let refs ← hs.getElems.reverse.mapM fun h => `(tactic| refine CodeRel.mp $h ?_)
  `(tactic| ($[$refs:tactic]*; refine CodeRel.all ?_; try dsimp -zeta only))

theorem Code.pull {f : I → α} (h : Code f) {W : Obj} (u : W → I)
    (hu : IsInternal u := by is_internal) : Code (fun i => f (u i)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨_,h,c,m⟩ := h
  exact ⟨_,h,icomp c u,fun _ _ e => m _ _ (by simpa using e)⟩

theorem CodeRel.kernel (h : CodeRel R) : OnKernel R := by
  obtain ⟨_,h,c,m⟩ := h
  have := h.testable
  exact (OnKernel.test (f:=fun i => c i) (by is_internal)).mp m

theorem Code.pet {β : Type*} {T : Space} [Law β T] {f : I → β}
    (h : Code f) (l : Legal f) : Petit f :=
  ⟨l,(CodeRel.kernel h).mp (fun _ _ => heq_of_eq)⟩

theorem code_pi [topS.Small J] {f : I → J → α}
    (h : Code (fun i : I ×ᵢ J => f (ifst i) (isnd i))) : Code f := by
  obtain ⟨K,h,c,m⟩ := h
  let e : I ⟶ᵢ J ⟶ᵢ K := ★(fun i j => c (i,j))
  refine ⟨_,h.hom,e,fun i j t => ?_⟩
  funext x
  have : c (ipair i x) = c (ipair j x) := by
    unfold e at t; standardize with t; exact congrFun t x
  simpa using m _ _ this

open Classical in
theorem encodeTest (p : I → Prop)
    (h : IsPredicate p := by unfold IsPredicate; standardize; exact ⟨_, fun _ => Iff.rfl⟩) :
    Code p := by
  obtain ⟨p',e⟩ := h
  code_via [encodeSmall (fun i => p' i)]
  intro i j t
  apply propext
  rw [e,e]
  standardize with t
  exact t.to_iff

theorem encodeRes (f : I → ℝˢ) (m : ∀ i, topS.Mod (f i))
    (hf : IsInternal f := by is_internal) :
    Code (fun i => topS.res (f i)) := by
  obtain ⟨f,rfl⟩ := hf
  have n : 0 < QN 30000000 := by
    exact_mod_cast (show (0 : ℝˢ) < QN 30000000 by trop)
  let C := Q 20000000
  have p : 0 < C := by unfold C; trop
  have h (i) : |f i| < C := by unfold C; trop [m i]
  obtain ⟨c,d⟩ : ∃ c : I ⟶ᵢ HFin (QN 30000000), ∀ i j, c i = c j →
      |f i - f j| ≤ (2*C / (QN 30000000 : ℝˢ)) := by
    generalize QN 30000000 = N at *
    generalize C = C at *
    standardize with h n p
    have np : 0 < (N:ℝ) := by exact_mod_cast n
    let a i := (f i + C) * N / (2*C)
    have g (i) : 0 ≤ a i ∧ a i < N := by
      unfold a
      rw [div_lt_iff₀ (by positivity)]
      constructor
      · have : 0 < f i + C := by linarith [(abs_lt.mp (h i)).1]
        positivity
      nlinarith [(abs_lt.mp (h i)).2]
    refine ⟨fun i => ⟨⌊a i⌋₊,(Nat.floor_lt (g i).1).mpr (g i).2⟩, fun i j t => ?_⟩
    have e : ⌊a i⌋₊ = ⌊a j⌋₊ := congrArg Fin.val t
    have : |a i - a j| ≤ 1 := by
      have u := Nat.floor_le (g i).1
      have v := Nat.lt_floor_add_one (a i)
      rw [e] at u v
      rw [abs_le]; constructor <;> linarith [Nat.floor_le (g j).1,Nat.lt_floor_add_one (a j)]
    cash
  refine ⟨_,FitsCode.small _ (Scale.small_hFin (by trop)),c,fun i j e => ?_⟩
  unfold C at d
  rtrop [m i,m j,d i j e]

end OAI.NumberTheory.RankCircuits.Dynamo
