module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Operations

/-! # Single-board order laws; comparing markings on a tube via localized profiles -/

@[expose] public section
noncomputable section

/-! ### Native -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace CategoryTheory

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {T : D.Test} {s t : Compacts X} {a b : Pattern X}

variable {R S : Type} [CommRing R] [CommRing S]

structure Native (J : Pattern X → Ideal R) : Prop where
  zero : J 0 = ⊤
  anti : Antitone J
  add (a b : Pattern X) : J (a+b) = J a * J b
  envelope {a : Pattern X} {x} : x ∈ J a → ∃ U, a.Envelope U ∧ x ∈ J U
  sandwich {a U : Pattern X} : a.Envelope U → ∃ d ∈ J a, ∀ x ∈ J U, d ∣ x

theorem Law.native (h : M.Law) (T) : Native (fun a => (M.ord a).on T) where
  zero := congrArg (fun z => z.on T) h.zero
  anti _ _ e := h.anti e T
  add _ _ := congrArg (fun z => z.on T) (h.add ..)
  envelope := h.envelope
  sandwich := h.sandwich T

namespace Native

variable {J : Pattern X → Ideal R} (h : Native J)
include h

theorem tightens {F} (e : a.Tightens F) : J a = ⨆ n, J (F n) := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun n => h.anti (e.envelope n).le)
  obtain ⟨_,i,hx⟩ := h.envelope hx
  obtain ⟨n,r⟩ := e.cofinal _ i
  exact (le_iSup (fun n => J (F n)) n) (h.anti r.le hx)

open scoped NNReal

theorem pow_mem {x} (hx : x ∈ J a) (n : ℕ) :
    x ^ (n+1) ∈ J (((n : ℝ≥0)+1) • a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Pattern.add_smul, one_smul, h.add]
    exact Ideal.mul_mem_mul ih hx

theorem radical (a) : J (.baseOn a.foot) ≤ (J a).radical := by
  intro x hx
  obtain ⟨U,e,hx⟩ := h.envelope hx
  have z : ((0 : ℝ≥0) • a).Envelope U := by rw [Pattern.zero_smul]; exact e
  obtain ⟨t,ht,k⟩ := z.exists_gt_smul
  obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
  have p : 1 ≤ (n+1)*t :=
    ((div_lt_iff₀ ht).mp (hn.trans (lt_add_of_pos_right _ zero_lt_one))).le
  have q : a ≤ ((n : ℝ≥0)+1) • U := calc
    _ = (1 : ℝ≥0) • a := (one_smul ..).symm
    _ ≤ ((n+1)*t) • a := Pattern.smul_mono p le_rfl
    _ ≤ _ := by rw [mul_smul]; exact Pattern.smul_mono le_rfl k.le
  exact ⟨_, h.anti q (h.pow_mem hx n)⟩

theorem affD_eq (a) : affD (J a) = affD (J (.baseOn a.foot)) :=
  le_antisymm (affD_mono (h.anti a.baseOn_le)) ((affD_le_iff ..).mpr (h.radical a))

variable [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]

theorem map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    Native (fun a => (J a).map f) where
  zero := by rw [h.zero, Ideal.map_top]
  anti _ _ e := Ideal.map_mono (h.anti e)
  add _ _ := by rw [h.add, Ideal.map_mul]
  envelope {a x} hx := by
    obtain ⟨G,e⟩ := a.exists_tightens
    rw [h.tightens e, Ideal.map_iSup] at hx
    have m : Monotone (fun n => (J (G n)).map f) :=
      fun _ _ w => Ideal.map_mono (h.anti (e.antitone w))
    obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ m.directed_le).mp hx
    exact ⟨_, e.envelope n, hn⟩
  sandwich {a U} e := by
    obtain ⟨d,hd,p⟩ := h.sandwich e
    have le : (J U).map f ≤ Ideal.span {f d} :=
      Ideal.map_le_iff_le_comap.mpr fun _ hx =>
        Ideal.mem_span_singleton.mpr (map_dvd f (p _ hx))
    exact ⟨_, Ideal.mem_map_of_mem f hd, fun _ hx => Ideal.mem_span_singleton.mp (le hx)⟩

end Native

theorem law_of_native (h : ∀ T, Native (fun a => (M.ord a).on T)) : M.Law where
  zero := Eqn.ext (fun T => (h T).zero)
  anti _ _ e T := (h T).anti e
  add _ _ := Eqn.ext (fun T => (h T).add _ _)
  envelope := (h _).envelope
  sandwich T := (h T).sandwich
  patch _ := Patch.ext (fun T => (h T).affD_eq _)

theorem Chart.law [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    (c : M.Chart T) (h : Native (fun a => (M.ord a).on T)) : M.Law := by
  apply law_of_native
  intro Y
  obtain ⟨f⟩ := c.reach Y
  simpa only [Eqn.map] using h.map (coeff (baseMap f))

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

/-! ### Separate -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology

variable {X : Type} [TopologicalSpace X] {a b : Pattern X}
variable [T2Space X]

theorem Pattern.correct {x : X} (e : ∀ᶠ y in 𝓝 x, y ∈ a.carrier →
    y ∈ b.carrier ∧ a y ≤ b y) :
    ∃ c, x ∉ c.carrier ∧ a ≤ b + c := by
  obtain ⟨U,h,op,hx⟩ := mem_nhds_iff.mp e
  obtain ⟨M,n,k⟩ := a.bdd
  let c := Pattern.const _ (a.isCompact.diff op) ⟨M,n⟩
  refine ⟨c,fun m => m.2 hx,fun y hy => ?_,fun y => ?_⟩
  · by_cases i : y ∈ U
    · exact Or.inl (h i hy).1
    · exact Or.inr ⟨hy,i⟩
  · by_cases hy : y ∈ a.carrier
    · by_cases i : y ∈ U
      · exact (h i hy).2.trans (le_add_of_nonneg_right (c.nonneg y))
      · have q : c y = M := Set.indicator_of_mem (show y ∈ a.carrier \ U from ⟨hy,i⟩) (fun _ => M)
        exact ((k y).trans q.ge).trans (le_add_of_nonneg_left (b.nonneg y))
    · rw [Pattern.of_notMem hy]; exact (b+c).nonneg y


namespace Marks.Native

variable {R : Type} [CommRing R] {J K : Pattern X → Ideal R} {P : Ideal R}
  (h : Native J)
include h

omit [T2Space X] in
theorem exists_singleton (pr : P.IsPrime) (ha : J a ≤ P) :
    ∃ x ∈ a.carrier, J (.baseOn {x}) ≤ P := by
  by_contra! n
  have i : J (.baseOn a.foot) ≤ P :=
    (h.radical a).trans ((Ideal.radical_mono ha).trans pr.radical.le)
  let Q (s : Set X) := ∃ b, s ⊆ b.carrier ∧ ¬ J b ≤ P
  suffices Q a.carrier by
    obtain ⟨b,k,e⟩ := this
    exact e ((h.anti (show Pattern.baseOn a.foot ≤ b from ⟨k,b.nonneg⟩)).trans i)
  refine a.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0,Set.empty_subset _,by rw [h.zero,top_le_iff]; exact pr.ne_top⟩
  · rintro _ _ st ⟨_,k,e⟩
    exact ⟨_,st.trans k,e⟩
  · rintro _ _ ⟨b,k,e⟩ ⟨c,l,d⟩
    exact ⟨b+c,Set.union_subset_union k l,
      by rw [h.add,pr.mul_le]; exact not_or.mpr ⟨e,d⟩⟩
  · intro x hx
    obtain ⟨f,hf,hp⟩ := Set.not_subset.mp (show ¬ (J (.baseOn {x}) : Set R) ⊆ P from n x hx)
    obtain ⟨b,e,m⟩ := h.envelope hf
    refine ⟨_,mem_nhdsWithin_of_mem_nhds ?_,b,Set.Subset.rfl,fun j => hp (j m)⟩
    have pos : 0 < b x := e.margin.pos rfl
    exact mem_of_superset (e.cutoff.continuous.continuousAt (Ioi_mem_nhds pos))
      (fun y (hy : 0 < _) => b.support_subset hy.ne')

omit h in
def Apart (J K : Pattern X → Ideal R) : Prop :=
  ∀ x y : X, x ≠ y → J (.baseOn {x}) ⊔ K (.baseOn {y}) = ⊤

omit [T2Space X] in
theorem avoids (sep : Apart J K) (pr : P.IsPrime) {x}
    (hx : K (.baseOn {x}) ≤ P) (n : x ∉ a.carrier) :
    ¬ J a ≤ P := by
  intro le
  obtain ⟨y,hy,i⟩ := h.exists_singleton pr le
  have e := sep y x (ne_of_mem_of_not_mem hy n)
  exact pr.ne_top (top_le_iff.mp (e.ge.trans (sup_le i hx)))

theorem bridge_le (k : Native K)
    (bridge : ∀ (x : X) (r : ℝ), 0 < r →
      ∃ c : Pattern X, Continuous c ∧ c x = r ∧ J c = K c)
    (sep : Apart J K) (own : Apart K K)
    (a : Pattern X) : J a ≤ K a := by
  intro f hf
  obtain ⟨b,e,hf⟩ := h.envelope hf
  by_contra n
  let L : Ideal R := Submodule.comap (LinearMap.mulLeft R f) (K a)
  have nl : L ≠ ⊤ := by
    intro l
    have m : f * 1 ∈ K a := show (1:R) ∈ L by rw [l]; trivial
    exact n (mul_one f ▸ m)
  obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ nl
  have pr := hP.isPrime
  obtain ⟨x,hx,i⟩ := k.exists_singleton pr (show K a ≤ P from fun _ hy =>
    le ((K a).mul_mem_left f hy : f*_ ∈ K a))
  obtain ⟨r,ax,bx⟩ := exists_between (e.margin x hx)
  obtain ⟨c,cc,rfl,eq⟩ := bridge x r ((a.nonneg x).trans_lt ax)
  have ec : ∀ᶠ y in 𝓝 x, c y < b y :=
    cc.continuousAt.eventually_lt e.cutoff.continuous.continuousAt bx
  have ea : ∀ᶠ y in 𝓝 x, a y < c y := by
    obtain ⟨_,r,t⟩ := exists_between ax
    filter_upwards [a.upper _ _ r,cc.continuousAt.eventually (lt_mem_nhds t)]
      with y ry ty using ry.trans ty
  obtain ⟨d,nd,d'⟩ := Pattern.correct (ec.mono fun y t _ =>
    ⟨b.support_subset ((c.nonneg y).trans_lt t).ne', t.le⟩)
  obtain ⟨e,ne,e'⟩ := Pattern.correct (ea.mono fun y t _ =>
    ⟨c.support_subset ((a.nonneg y).trans_lt t).ne', t.le⟩)
  suffices J d * K e ≤ P from (pr.mul_le.mp this).elim (h.avoids sep pr i nd) (k.avoids own pr i ne)
  refine Ideal.mul_le.mpr fun v hv w hw => le ?_
  change f * (v*w) ∈ K a
  rw [← mul_assoc]
  apply k.anti e'
  rw [k.add, ← eq]
  refine Ideal.mul_mem_mul (h.anti d' ?_) hw
  rw [h.add]
  exact Ideal.mul_mem_mul hf hv

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Native
