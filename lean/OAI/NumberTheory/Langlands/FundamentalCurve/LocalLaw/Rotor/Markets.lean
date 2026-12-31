module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.MarketBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Preserve

/-!
# Infinitesimal rotations: market laws

For a market, obtain a plan at the prescribed states. Internal scores
divided by price are preserved, by an equality case applied to positive
parts of score minus a constant times price; this follows from independence
of a cluster's states and price. Consequently we can move by gauge. This
gives a market law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- Independence on disjoint blocks of a product Haar space. -/
private lemma factor {I : Type} (S : Set I) {f g : (I → G) → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ {x y}, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ {x y}, (∀ i ∉ S, x i = y i) → g x = g y) :
    (Haar _).expect (fun x => f x * g x) = (Haar _).expect f * (Haar _).expect g := by
  classical
  let m := Haar (I → G)
  let F (y x : I → G) := f x * g (x*y)
  have c : Continuous (Function.uncurry F) :=
    (cf.comp continuous_snd).mul (cg.comp (continuous_snd.mul continuous_fst))
  have e y : m.expect (F y) = m.expect (fun x => f x * g x) := by
    let t : I → G := fun i => if i ∈ S then 1 else y i
    refine (m.congr fun x => ?_).trans (haar_right t (cf.mul cg))
    exact congrArg₂ (·*·) (hf fun i hi => by simp [t,hi]) (hg fun i hi => by simp [t,hi])
  have l x : m.expect (fun y => F y x) = f x * m.expect g :=
    (m.expect_const_mul ..).trans (congrArg (f x * ·) (haar_left x cg))
  simpa only [e,l,Mean.expect_const,Mean.expect_mul_const] using m.swap m c

namespace MarketBook

open Comparison (Triple triple)

variable (H : K.Good E) (ha : E.Adaptive) (r : ∀ i : Fin n, Rule K i)

-- Used only here.
private def compare (H : K.Good E) (ha : E.Adaptive) (r : ∀ i : Fin n, Rule K i) :
    Comparison (States G n) (States G n) (States G n) where
  left := Haar _
  mid := Haar _
  right := Haar _
  t := 1/2
  obs := obs r n
  mem := ⟨by norm_num, by norm_num⟩
  ok := ha _ (represents H) _ ⟨by norm_num,by norm_num⟩ _ _ _ (protocol r)

local notation "cmp" => compare H ha r

private abbrev tri (F : ℝ → States G n → ℝ) :=
  triple (F (-1)) (F 0) (F 1)

include H in
omit [T2Space G] in
private lemma cash_cont {s} (hs : |s| ≤ 1) (i) : Continuous (fun x => cash r s x i) :=
  (continuous_apply i).comp (bill_cont r H hs).fst

private lemma mark_cash (i) : (cmp).Marked (tri fun s x => cash r s x i) :=
  (cmp).marked (cash_cont H r (by simp) i) (cash_cont H r (by simp) i)
    (cash_cont H r (by simp) i) (fun a => obs_cash r a i i.isLt)

private lemma mark_tag (k) : (cmp).Marked (tri fun s x => (bill r s x).2 k) :=
  have c {s} (hs : |s| ≤ 1) : Continuous (fun x => (bill r s x).2 k) :=
    (continuous_apply k).comp (bill_cont r H hs).snd
  (cmp).marked (c (by simp)) (c (by simp)) (c (by simp))
    (fun a => obs_tag r a k (Fin.isLt _))

private lemma slack_zero (F P : ℝ → States G n → ℝ) (c : ℝ)
    (h : ∀ s, |s| ≤ 1 → (Haar _).expect (fun x => max (F s x) 0) = (Haar _).expect (P s) * c)
    (hP : (cmp).Marked (tri P)) : (cmp).slack (tri F ⊔ 0) = 0 := by
  have z := hP.tight
  rw [Comparison.slack_eq] at z ⊢
  let m := Haar (States G n)
  let a := 1 - (cmp).t
  let b := (cmp).t
  change a * m.expect (P (-1)) + b * m.expect (P 1) - m.expect (P 0) = 0 at z
  change a * (Haar _).expect (fun x => max (F (-1) x) 0) +
    b * (Haar _).expect (fun x => max (F 1 x) 0) -
    (Haar _).expect (fun x => max (F 0 x) 0) = 0
  rw [h _ (by simp), h _ (by simp), h _ (by simp)]
  unfold m at z
  linear_combination c * z

private lemma keep (P : (cmp).Plan seat) (k : Tag D G n) (hk : k.i.1 = k.j.1)
    (x) (hx : x ∈ P.L.support ∨ x ∈ P.R.support) :
    (tape K 1 x).2 k = (tape K 1 seat).2 k := by
  let u x := (tape K 1 x).2 k
  let f x := u x - u seat
  let i := k.i.1
  let p s x := cash r s x i
  let F s x := (bill r s x).2 k + (-u seat) * p s x
  have pos {s} (hs : |s| ≤ 1) y : 0 < p s y := band_pos (valid r hs _ _)
  have eq {s} (hs : |s| ≤ 1) y : F s y = p s y * f y := by
    have e : (bill r s y).2 k = p s y * u y := by
      change K.score (cash r s y k.i.1) (cash r s y k.j.1) _ _ _ = _
      rw [←hk]
      simpa only [mul_one] using! H.scale zero_lt_one zero_lt_one (pos hs y)
        k.test (y k.i) (y k.j)
    unfold F f
    rw [e]; ring
  have marked : (cmp).Marked (tri F) := by
    rw [show tri F = (tri fun s y => (bill r s y).2 k) + (-u seat) • tri p by
      funext w; rcases w with y|(_|_) <;> rfl]
    exact (mark_tag H ha r k).add ((mark_cash H ha r i).smul _)
  have tight : (cmp).slack (tri F ⊔ 0) = 0 := by
    let g y := max (f y) 0
    have cu : Continuous u :=
      H.cont zero_lt_one zero_lt_one k.test (continuous_apply _) (continuous_apply _)
    have cg : Continuous g := (cu.sub continuous_const).max continuous_const
    refine slack_zero H ha r F p ((Haar _).expect g) ?_ (mark_cash H ha r i)
    intro s hs
    have e y : max (F s y) 0 = p s y * g y := by
      unfold g
      rw [eq hs, mul_max_of_nonneg _ _ (pos hs y).le, mul_zero]
    refine (Mean.congr _ e).trans (factor {j : Vtx G n | j.1 < i}
      (cash_cont H r hs i) cg (fun h => price_past r s i h) ?_)
    intro a b h
    have e : u a = u b := congrArg₂ (K.score 1 1 k.f) (h k.i (lt_irrefl i))
      (h k.j (show ¬k.j.1 < k.i.1 by rw [hk]; exact lt_irrefl _))
    unfold g f
    rw [e]
  have z : F 0 seat = 0 := by rw [eq (by simp)]; simp [f]
  obtain ⟨l,q⟩ := P.keep_zero marked tight z
  obtain ⟨s,hs,hs'⟩ : ∃ s, |s| ≤ 1 ∧ F s x = 0 :=
    hx.elim (fun h => ⟨-1,by simp,l x h⟩) (fun h => ⟨1,by simp,q x h⟩)
  rw [eq hs] at hs'
  exact sub_eq_zero.mp (show f x = 0 from (mul_eq_zero.mp hs').resolve_left (pos hs x).ne')

private lemma move (recov : K.Recovery {1}) (ref : Fin n)
    (P : (cmp).Plan seat) (s : ℝ) (hs : |s| = 1)
    (x) (hx : x ∈ P.L.support ∨ x ∈ P.R.support) :
    ∃ g, Consistent r ref g ∧ screen K g = bill r s x := by
  have step i : ∃ a, ∀ j, K.Alias (x (i,j)) (a * j.1) := by
    apply recov (fun _ => 1) Prod.fst (fun j => x (i,j)) (fun _ => rfl)
    · classical
      rintro _ rfl b t
      obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset (t.image Prod.snd)
      exact ⟨(b,m), fun h => hm (Finset.mem_image_of_mem _ h), rfl, rfl⟩
    · intro j k ne
      refine H.ext zero_lt_one zero_lt_one (fun f hf => ?_)
      let t : Tag D G n :=
        ⟨(i,j),(i,k),fun e => ne (congrArg Prod.snd e),f,hf,fun h => (h rfl).elim⟩
      exact (keep H ha r P t rfl x hx).symm
  choose a ha' using step
  let g : Gauges G n := fun i =>
    (⟨cash r s x i, valid r hs.le x i⟩, (a ref)⁻¹ * a i)
  have eq : screen K g = bill r s x := by
    refine Prod.ext rfl ?_
    funext k
    change K.score (cash r s x k.i.1) (cash r s x k.j.1) k.f
      ((a ref)⁻¹ * a k.i.1 * k.i.2.1) ((a ref)⁻¹ * a k.j.1 * k.j.2.1) = _
    have pos i := band_pos (valid r hs.le x i)
    rw [mul_assoc, mul_assoc _ _ k.j.2.1, H.act (pos _) (pos _)]
    exact (H.alias_eq (pos _) (pos _) (k.valid (valid r hs.le x))
      (ha' _ k.i.2) (ha' _ k.j.2)).symm
  exact ⟨g, ⟨inv_mul_cancel _, s, hs, fun i => by rw [eq]; exact price_rule r s x i⟩, eq⟩

include H in
private lemma closed (ref : Fin n) : IsClosed {g | Consistent r ref g} := by
  let A s g := ∀ i, price (g i) = (r i).ask s (screen K g)
  have c s : IsClosed {g | A s g} := by
    unfold A
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (price_cont.comp (continuous_apply i))
      (((r i).allowed.cont s).comp (screen_cont H.toPresents))
  have e g : Consistent r ref g ↔ (g ref).2 = 1 ∧ (A 1 g ∨ A (-1) g) := by
    change (_ ∧ ∃ s, |s| = 1 ∧ A s g) ↔ _
    simp only [abs_eq (by norm_num : (0:ℝ) ≤ 1), or_and_right, exists_or, exists_eq_left]
  simp only [e]
  exact (isClosed_eq (continuous_apply ref).snd continuous_const).inter ((c _).union (c _))

include H ha in
private lemma law (recov : K.Recovery {1}) (ref : Fin n) : ∃ m, Market r ref m := by
  obtain ⟨P⟩ := (cmp).plan seat ((book K n).toEnsemble.mem_support seat)
  let T := {g | Consistent r ref g}
  have : CompactSpace T := isCompact_iff_compactSpace.mp (closed H r ref).isCompact
  have cπ : Continuous (fun g : T => screen K g.val) :=
    (screen_cont H.toPresents).comp continuous_subtype_val
  have lift s (hs : |s| = (1:ℝ)) (l : Mean (States G n))
      (hl : ∀ x ∈ l.support, x ∈ P.L.support ∨ x ∈ P.R.support) :
      ∃ m : Mean T, ∀ f : Tape D G n → ℝ, Continuous f →
        m.expect (fun g => f (screen K g.val)) = l.expect (fun x => f (bill r s x)) := by
    have c := bill_cont r H hs.le
    obtain ⟨m,e⟩ := (l.map _ c).lift _ cπ fun f cf => by
      obtain ⟨x,hx,h⟩ := l.exists_support_ge (cf.comp c)
      obtain ⟨g,hg,eg⟩ := move H ha r recov ref P s hs x (hl x hx)
      refine ⟨⟨g,hg⟩, ?_⟩
      change _ ≤ f (screen K g)
      rw [Mean.expect_map _ _ _ cf,eg]
      exact h
    refine ⟨m, fun f cf => ?_⟩
    rw [← Mean.expect_map m _ cπ cf,e,Mean.expect_map _ _ _ cf]
  obtain ⟨l,el⟩ := lift (-1) (by simp) P.L (fun _ => Or.inl)
  obtain ⟨b,eb⟩ := lift 1 (by simp) P.R (fun _ => Or.inr)
  let m : Mean (Gauges G n) :=
    (l.mix b (1/2) ⟨by norm_num, by norm_num⟩).map _ continuous_subtype_val
  have e (f : Tape D G n → ℝ) (cf : Continuous f)
      (hf : (cmp).Marked (tri fun s x => f (bill r s x))) :
      m.expect (fun g => f (screen K g)) = f (tape K 1 seat) := by
    have c : Continuous (fun g => f (screen K g)) := cf.comp (screen_cont H.toPresents)
    unfold m
    erw [Mean.expect_map _ _ _ c, Mean.expect_mix, el f cf, eb f cf]
    rw [← center r]
    exact P.expect hf
  refine ⟨m, ?_, fun i => e (fun t => t.1 i) (by fun_prop) (mark_cash H ha r i),
    fun k => e (fun t => t.2 k) (by fun_prop) (mark_tag H ha r k)⟩
  unfold m
  rw [Mean.support_map]
  rintro _ ⟨g,-,rfl⟩
  exact g.prop

end MarketBook

theorem markets (H : K.Good E) (ha : E.Adaptive) (recov : K.Recovery {1}) :
    Markets K :=
  fun r => MarketBook.law H ha r recov

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
