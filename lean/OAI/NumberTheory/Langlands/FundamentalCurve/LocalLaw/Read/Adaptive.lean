module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Choquet
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.StateOps

/-!
# Reading adaptive interpolation

Any state presentation (so in particular adjusted coordinates).
Includes exact coupling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set

/-- A vertex set, cluster assignment and positive price windows. -/
structure Board where
  I : Type
  n : ℕ
  team : I → Fin n
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  positive : ∀ i, 0 < lo i

/-- Labels of all permitted readings. -/
structure Reading (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (B : Board) where
  i : B.I
  j : B.I
  f : D → ℝ
  distinct : i ≠ j
  test (z : Fin B.n → ℝ) : z ∈ Icc B.lo B.hi →
    NTest (allowed (z (B.team i)) (z (B.team j))) f
  avoids (h : B.team i ≠ B.team j) (z : Fin B.n → ℝ) (hz : z ∈ Icc B.lo B.hi)
    (a : D) (ha : a ∈ tsupport f) : z (B.team i) ≠ scale a * z (B.team j)

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- Board with state readings. -/
abbrev Board.book (B : Board) (K : Kernel D G) : Book D where
  space := B.I → G
  mean := Haar _
  full := full_haar _
  I := B.I
  K := Reading D B
  i := Reading.i
  j := Reading.j
  f := Reading.f
  n := B.n
  cluster := B.team
  lo := B.lo
  hi := B.hi
  read k z x := K.score (z (B.team k.i)) (z (B.team k.j)) k.f (x k.i) (x k.j)

/-- Endpoint mixture law on tagged outcomes. -/
def endpoints (B : Book D) (t : ℝ) (ht : t ∈ Icc 0 1) : Mean (B.space ⊕ B.space) :=
  (B.mean.map _ continuous_inl).mix (B.mean.map _ continuous_inr) t ht

/-- Corresponding expressions (any linear combinations of the readings,
prices, and affine deterministic coordinates) at center and endpoints. -/
def correspond (B : Book D) (t : ℝ) (l p r : B.Prices)
    (f : B.space → ℝ) (g : B.space ⊕ B.space → ℝ) : Prop :=
  ObsCone t (B.Obs l p r B.n) (g <| .inl ·) f (g <| .inr ·)

/-- `fc:localu:adapt` property for a book. -/
def Interpolates (B : Book D) : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Icc 0 1) (l p r : B.Prices), B.Protocol t l p r →
    MaxOrder B.mean (endpoints B t ht) (correspond B t l p r) ∧
    HasCoupling B.mean (endpoints B t ht) (correspond B t l p r)

variable {E : Experiments D}

section

private structure Reasonable {X : Type} [TopologicalSpace X] (t : ℝ) (f g k : X → ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  ck : Continuous k
  left : t = 0 → g = f
  right : t = 1 → g = k

private lemma Reasonable.mul {X : Type} [TopologicalSpace X] {t : ℝ} {f g k : X → ℝ}
    (h : Reasonable t f g k) (a : ℝ) : Reasonable t (a • f) (a • g) (a • k) :=
  ⟨h.cf.const_mul a,h.cg.const_mul a,h.ck.const_mul a,fun e => by rw [h.left e],
    fun e => by rw [h.right e]⟩

variable {B : Book D} {t : ℝ} {l p r : B.Prices}

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
private lemma priceMem {q : B.Prices} (h : B.Interior q) (x : B.space) :
    (q · x) ∈ B.zone :=
  ⟨fun i => (h i x).1.le, fun i => (h i x).2.le⟩

private lemma signal_cont (re : B.Represents E) (k : B.K) {q : B.Prices}
    (h : B.Interior q) (c : ∀ i, i ≤ B.stage k → Continuous (q i)) :
    Continuous (B.signal q k) := by
  let y (x : B.space) i := if i ≤ B.stage k then q i x else B.lo i
  have m x : y x ∈ B.zone := by
    constructor <;> intro i <;> simp only [y] <;> split
    · exact (h i x).1.le
    · exact le_rfl
    · exact (h i x).2.le
    · exact ((h i x).1.trans (h i x).2).le
  have cy : Continuous y := continuous_pi fun i => by
    unfold y
    by_cases hi : i ≤ B.stage k
    · simpa [hi] using c i hi
    · simp [hi,continuous_const]
  exact ((re.continuous k).comp_continuous (cy.prodMk continuous_id)
    (fun x => ⟨m x,trivial⟩)).congr (fun x => congrFun
      (re.past k _ _ (m x) (priceMem h x) (fun _ hi => ite_eq_left hi)) x)

private lemma valid (re : B.Represents E) (h : B.Protocol t l p r)
    (m : ℕ) {f g k} (o : ObsCone t (B.Obs l p r m) f g k) :
    Reasonable t f g k := by
  induction m using Nat.strong_induction_on generalizing f g k with
  | h m ih =>
    have P (i : Fin B.n) (hi : i.val < m) := ih _ hi (h.causal i)
    induction o with
    | aff a b =>
      exact ⟨continuous_const,continuous_const,continuous_const,by simp +contextual,
        by simp +contextual⟩
    | add _ _ u v =>
      exact ⟨u.cf.add v.cf,u.cg.add v.cg,u.ck.add v.ck,fun e => by rw [u.left e,v.left e],
        fun e => by rw [u.right e,v.right e]⟩
    | smul _ _ u => exact u.mul _
    | basic o =>
      cases o with
      | price a i hi => exact (P i hi).mul _
      | read a k hk =>
        have Q i (hi : i ≤ B.stage k) := P i (lt_of_le_of_lt hi hk)
        refine Reasonable.mul ⟨signal_cont re _ h.left (fun i hi => (Q i hi).cf),
          signal_cont re _ h.mid (fun i hi => (Q i hi).cg),
          signal_cont re _ h.right (fun i hi => (Q i hi).ck),fun e => funext (fun x =>
            congrFun (re.past k _ _ (priceMem h.mid x) (priceMem h.left x)
              (fun i hi => congrFun ((Q i hi).left e) x)) x),
          fun e => funext (fun x => congrFun (re.past k _ _ (priceMem h.mid x)
            (priceMem h.right x) (fun i hi => congrFun ((Q i hi).right e) x)) x)⟩ _

omit [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] in
private lemma rescale (a : ℝ) {f g k} (o : ObsCone t (B.Obs l p r B.n) f g k) :
    ObsCone t (B.Obs l p r B.n) (a • f) (a • g) (a • k) := by
  induction o generalizing a with
  | basic o =>
    apply ObsCone.basic
    cases o with
    | price _ _ h => rw [smul_smul,smul_smul,smul_smul]; exact .price _ _ h
    | read _ _ h => rw [smul_smul,smul_smul,smul_smul]; exact .read _ _ h
  | add _ _ u v => rw [smul_add,smul_add,smul_add]; exact .add (u _) (v _)
  | @smul c f g k _ _ u =>
    change ObsCone _ _ (a • c • f) (a • c • g) (a • c • k)
    rw [smul_smul,smul_smul,smul_smul]
    exact u _
  | aff x y =>
    rw [show a • (fun _ : B.space => (1-t)*x + t*y) = fun _ => (1-t)*(a*x) + t*(a*y) by
      funext; simp only [Pi.smul_apply,smul_eq_mul]; ring]
    exact .aff _ _

private theorem order (re : B.Represents E) (ad : E.Adaptive)
    (ht : t ∈ Icc 0 1) (h : B.Protocol t l p r) :
    MaxOrder B.mean (endpoints B t ht) (correspond B t l p r) := by
  have cont {f g} (o : correspond B t l p r f g) : Continuous f ∧ Continuous g :=
    let v := valid re h _ o
    ⟨v.cg,continuous_sum_dom.mpr ⟨v.cf,v.ck⟩⟩
  refine ⟨cont, fun a => ?_, fun p q => ObsCone.add p q, fun a p => rescale a p, ?_⟩
  · have u : ObsCone t (B.Obs l p r B.n) (fun _ => a) (fun _ => (1-t)*a+t*a)
          (fun _ => a) := .aff a a
    rw [show (1-t)*a+t*a=a by ring] at u
    exact u
  intro ι _ _ f g o
  have c := Continuous.finset_sup' Finset.univ_nonempty (fun i _ => (cont (o i)).2)
  rw [endpoints,Mean.expect_mix,Mean.expect_map _ _ _ c,Mean.expect_map _ _ _ c]
  have comp (k : B.space → _) :
      (fun x => Finset.univ.sup' Finset.univ_nonempty g (k x)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i x => g i (k x)) := by
    funext; rw [Finset.sup'_apply,Finset.sup'_apply]
  rw [comp,comp]
  rcases ht.1.eq_or_lt with e | e
  · rw [show f = (fun i x => g i (.inl x)) from
      funext (fun i => (valid re h _ (o i)).left e.symm)]
    simp [e.symm]
  rcases ht.2.eq_or_lt with r | s
  · rw [show f = (fun i x => g i (.inr x)) from
      funext (fun i => (valid re h _ (o i)).right r)]
    simp [r]
  exact ad _ re t ⟨e,s⟩ l p r h _ _ _ o

end

attribute [local irreducible] Kernel.score
variable (B : Board) {K : Kernel D G}

private lemma represents (H : K.Good E) : (B.book K).Represents E where
  positive := B.positive
  distinct := Reading.distinct
  test := Reading.test
  avoids := Reading.avoids
  past k y z _ _ e := by
    change Reading D B at k
    funext x
    change K.score (y (B.team k.i)) (y (B.team k.j)) k.f (x k.i) (x k.j) = _
    rw [e (B.team k.i) (le_max_left ..), e (B.team k.j) (le_max_right ..)]
  continuous k := by
    change Reading D B at k
    rintro ⟨z,x⟩ ⟨hz,_⟩
    have p i : 0 < z i := (B.positive i).trans_le (hz.1 i)
    have c : Continuous (fun w : (Fin B.n → ℝ) × (B.I → G) =>
        ((w.1 (B.team k.i),w.1 (B.team k.j)),w.2 k.i,w.2 k.j)) := by fun_prop
    apply ContinuousAt.continuousWithinAt
    exact (H.continuous (p _) (p _) (k.test z hz) (x _) (x _)).tendsto.comp (c.tendsto (z,x))
  calls z hz {J} _ e := by
    let price (j : J) := z (B.team (e j))
    have p j : 0 < price j := (B.positive _).trans_le (hz.1 _)
    let Q (s : (B.book K).Sub e) : Probe D price :=
      { i := s.i
        j := s.j
        f := Reading.f s.k
        distinct := fun h => Reading.distinct s.k (s.source.symm.trans
          ((congrArg e h).trans s.target))
        test := by unfold price; rw [s.source,s.target]; exact Reading.test s.k z hz }
    intro _ ι _ s c
    refine Eq.trans ?_ (H.calls_more price p e (fun i => Q (s i)) c)
    refine Mean.congr _ fun x => congrArg (fun a => max (c-a) 0) (Finset.sum_congr rfl ?_)
    intro i _
    change _ = K.score (z (B.team (e (s i).i))) (z (B.team (e (s i).j)))
      (Reading.f (s i).k) (x (e (s i).i)) (x (e (s i).j))
    rw [(s i).source, (s i).target]

/-- Adaptive interpolation in any state model, including any adjusted model. -/
theorem adapt (o : E.Ordinary) (ad : E.Adaptive) (h : K.Presents E) :
    Interpolates (B.book K) := by
  intro t ht l p r P
  have cmp := order (represents B ⟨h,o⟩) ad ht P
  exact ⟨cmp,cmp.hasCoupling⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
