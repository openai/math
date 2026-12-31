module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Certificate
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Charge

/-!
# Local matrix certificates

Each pair of sector points permits a successful bill tuple,
using separation against the output point. The choices persist
locally, hence yield a finite grid on compacta.

Then one extra row (resp. column) gives both a global energy bound
and a large-radius cutoff. The entry in this row against any column
assigns strictly negative energy on the column side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square Set Topology
open scoped Classical

namespace Grid

variable {i : Face} {s t : Set Angle}

abbrev domain (s : Set Angle) := s ×ˢ Ici (0:ℝ)

def fee (u : Profile) (x : Angle × ℝ) : ℝ := x.2 * u x.1
def here (z : Xi) := (z.1,radius z)

lemma money (u a z) : fee u (here z) - a = radius z * sharp u a z := by
  rw [fee,sharp,Pi.sub_apply,rate,mul_sub,mul_div_cancel₀ _ (radius_pos z).ne']
  rfl

def tangent (i : Face) := Complex.imCLM.comp (rot i).symm.toContinuousLinearEquiv.toContinuousLinearMap

def ordinate (i : Face) (a : Angle) := tangent i (dir a)

lemma ordinate_face {a} (h : a ∈ face i) : ordinate i a = a.2 := by
  have e : a.1 = i := h.1
  subst i
  change ((rot a.1).symm (rot a.1 ⟨1,a.2⟩)).im = _
  simp

private lemma sep {A B C : ℝ} (hne : A+B ≠ C) (d : ℝ) :
    ∃ k, d < C*k - A*k - B*k :=
  ⟨(d+1)/(C-(A+B)), by
    rw [← sub_mul,← sub_mul,← sub_add_eq_sub_sub,mul_div_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
    linarith⟩

variable {e d : Angle × ℝ → ℝ} {z : Xi} {w : ℝ}

def Win (z : Xi) (w) (p : Stamp) := w < fee p.slope (here z) - (p.a + p.b)
def Left (e : Angle × ℝ → ℝ) (p : Stamp) (x) := fee p.slope x - p.a < e x
def Right (e : Angle × ℝ → ℝ) (p : Stamp) (x) := fee p.slope x - p.b < e x

lemma fund {x y : Angle × ℝ}
    (hx : x.1 ∈ face i) (hy : y.1 ∈ face i) (hz : z.1 ∈ face i)
    (h : x.2+y.2 = radius z → x.2*x.1.2 + y.2*y.1.2 = radius z * z.1.2 →
      w < e x + d y) :
    ∃ p, Win z w p ∧ Left e p x ∧ Right d p y := by
  suffices ∃ u, Pilot u ∧ w - (e x + d y) < fee u (here z) - fee u x - fee u y by
    obtain ⟨u,k,r⟩ := this
    obtain ⟨a,h₁,h₂⟩ := exists_between (show fee u x - e x <
      fee u (here z) - w - (fee u y - d y) by linarith)
    obtain ⟨b,h₃,h₄⟩ := exists_between (show fee u y - d y < fee u (here z)-w-a by linarith)
    refine ⟨⟨u,k,a,b⟩,?_,?_,?_⟩ <;> simp only [Win,Left,Right] <;> linarith
  by_cases b : x.2+y.2 ≠ radius z
  · obtain ⟨_,r⟩ := sep b (w - (e x + d y))
    exact ⟨_,.const _,r⟩
  by_cases c : x.2*x.1.2 + y.2*y.1.2 ≠ radius z * z.1.2
  · obtain ⟨k,r⟩ := sep c (w - (e x + d y))
    have a : Pilot (ordinate i) := ⟨0,tangent i,fun _ => (zero_add _).symm⟩
    refine ⟨_,a.smul k,?_⟩
    simp only [fee,here,Pi.smul_apply,smul_eq_mul,ordinate_face hx,ordinate_face hy,
      ordinate_face hz]
    linarith
  exact ⟨_,.const 0, by simpa [fee] using sub_neg.mpr (h (not_ne_iff.mp b) (not_ne_iff.mp c))⟩


private lemma near {s : Set (Angle × ℝ)} {x} {u} (h : Pilot u)
    (lsc : LowerSemicontinuousWithinAt e s x)
    {a} (k : fee u x - a < e x) :
    ∀ᶠ y in 𝓝[s] x, fee u y - a < e y := by
  obtain ⟨r,i,j⟩ := exists_between k
  have c : Continuous (fee u) :=
    continuous_snd.mul (h.tap.continuous.comp continuous_fst)
  filter_upwards [((c.sub continuous_const).continuousWithinAt).eventually (gt_mem_nhds i),
    lsc r j] with _ a b
  exact lt_trans a b

def Fundable (s t : Set Angle) (e d) (z) (w) :=
  ∀ x ∈ domain s, ∀ y ∈ domain t, ∃ p, Win z w p ∧ Left e p x ∧ Right d p y

variable {f g : Image}

lemma samples (eok : Budget s f e) (dok : Budget t g d)
    (h : Fundable s t e d z w) {S T} (cs : IsCompact S) (ct : IsCompact T)
    (j : S ⊆ domain s) (k : T ⊆ domain t) :
    ∃ r : Set Stamp, r.Finite ∧
      ∀ a ∈ S ×ˢ T, ∃ p ∈ r, Win z w p ∧ Left e p a.1 ∧ Right d p a.2 := by
  apply (cs.prod ct).induction_on (p := fun K =>
    ∃ r : Set Stamp, r.Finite ∧
      ∀ a ∈ K, ∃ p ∈ r, Win z w p ∧ Left e p a.1 ∧ Right d p a.2)
  · exact ⟨_,finite_empty,fun _ v => v.elim⟩
  · rintro _ _ sub ⟨_,f,a⟩; exact ⟨_,f,fun _ b => a _ (sub b)⟩
  · rintro _ _ ⟨_,f,a⟩ ⟨_,f',b⟩
    refine ⟨_,f.union f',?_⟩
    rintro _ (c|c)
    · obtain ⟨p,hp,v⟩ := a _ c; exact ⟨p,Or.inl hp,v⟩
    · obtain ⟨p,hp,v⟩ := b _ c; exact ⟨p,Or.inr hp,v⟩
  · intro a b
    obtain ⟨p,u,v,r⟩ := h _ (j b.1) _ (k b.2)
    have m : Tendsto Prod.fst (𝓝[S ×ˢ T] a) (𝓝[domain s] a.1) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ g => j g.1)
    have n : Tendsto Prod.snd (𝓝[S ×ˢ T] a) (𝓝[domain t] a.2) :=
      continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ g => k g.2)
    exact ⟨_,(m.eventually (near p.pilot (eok.lsc _ (j b.1)) v)).and
      (n.eventually (near p.pilot (dok.lsc _ (k b.2)) r)),
      _,finite_singleton p, fun _ g => ⟨_,rfl,u,g⟩⟩

abbrev Small (s : Set Angle) (R : ℝ) := s ×ˢ Icc 0 R
abbrev Request (s : Set Angle) (R : ℝ) := Option (Small s R)

def Roof (b δ : ℝ) (u : Profile) (a : ℝ) :=
  u = (fun _ => -δ) ∧ -b ≤ a

def Pay {s : Set Angle} {R} (b δ : ℝ) (e : Angle × ℝ → ℝ)
    (u : Profile) (a : ℝ) : Request s R → Prop
  | none => Roof b δ u a
  | some x => fee u x - a < e x

variable {b δ R : ℝ}

lemma small : Small s R ⊆ domain s := prod_mono .rfl Icc_subset_Ici_self

lemma pay_all (hb : 0 ≤ b) (hδ : 0 < δ) (eok : Budget s f e)
    (x : Request s R) : Pay b δ e (fun _ => -δ) δ x := by
  cases x with
  | none => exact ⟨rfl,by linarith⟩
  | some x =>
    exact lt_of_lt_of_le (sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos x.prop.2.1
      (neg_nonpos.mpr hδ.le)).trans_lt hδ)) (eok.nonneg _ x.prop.1 _ x.prop.2.1)

lemma pool (hs : Sector i s) (ht : Sector i t)
    (eok : Budget s f e) (dok : Budget t g d)
    (h : Fundable s t e d z w) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hw : w < b - (radius z + 1) * δ) (R : ℝ) :
    ∃ r : Set Stamp, r.Finite ∧ ∀ (x : Request s R) (y : Request t R),
      ∃ p ∈ r, Win z w p ∧
        Pay b δ e p.slope p.a x ∧ Pay b δ d p.slope p.b y := by
  obtain ⟨_,fin,k⟩ := samples eok dok h (hs.isCompact.prod isCompact_Icc)
    (ht.isCompact.prod isCompact_Icc) (small (R := R)) (small (R := R))
  let l : Stamp := ⟨_,.const (-δ),-b,δ⟩
  let r : Stamp := ⟨_,.const (-δ),δ,-b⟩
  refine ⟨_,(fin.insert r).insert l,fun x y => ?_⟩
  cases x with
  | none =>
    refine ⟨_,Or.inl rfl,?_,⟨rfl,le_rfl⟩,pay_all hb hδ dok y⟩
    simp only [Win,l,here,fee]; linarith
  | some x =>
    cases y with
    | none =>
      refine ⟨_,Or.inr (Or.inl rfl),?_, pay_all hb hδ eok _,⟨rfl,le_rfl⟩⟩
      simp only [Win,r,here,fee]; linarith
    | some y =>
      obtain ⟨p,v,c⟩ := k (x,y) ⟨x.prop,y.prop⟩
      exact ⟨p,Or.inr (Or.inr v),c⟩

lemma table {X Y P : Type} [Nonempty X] [Nonempty Y]
    (L : P → X → Prop) (R : P → Y → Prop) (win : P → Prop)
    {s} (f : Set.Finite s)
    (h : ∀ x y, ∃ p ∈ s, win p ∧ L p x ∧ R p y) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (_ : Nonempty I) (_ : Nonempty J) (c : I → J → P),
      (∀ i j, win (c i j)) ∧ (∀ x, ∃ i, ∀ j, L (c i j) x) ∧
        (∀ y, ∃ j, ∀ i, R (c i j) y) := by
  let l (x : X) : Set s := {p | L p x}
  let r (y : Y) : Set s := {p | R p y}
  have k : ∀ (i : range l) (j : range r),
      ∃ p : s, win p ∧ p ∈ i.val ∧ p ∈ j.val := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    obtain ⟨p,m,c⟩ := h x y
    exact ⟨⟨p,m⟩,c⟩
  choose c w L R using k
  let := f.fintype
  exact ⟨range l,range r,Fintype.ofFinite _,Fintype.ofFinite _,inferInstance,inferInstance,
    _, w, fun x => ⟨⟨_,mem_range_self x⟩,fun j => L ⟨_,mem_range_self x⟩ j⟩,
    fun y => ⟨⟨_,mem_range_self y⟩,fun i => R i ⟨_,mem_range_self y⟩⟩⟩

end Grid
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
