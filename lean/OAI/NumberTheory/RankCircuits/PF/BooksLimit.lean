module

public import OAI.NumberTheory.RankCircuits.PF.Fit

/-!
# Double limits of book values

We conclude the comparisons needed for extraction: product, place-wise
upper, and a difference bound by a price representative that may depend
on the comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis

abbrev Bag (S : Scene) (K : Type) [Field K] := Multiset (Menu S K)

def Bag.total (g : Menu S K → ℝ) : Bag S K →+ ℝ where
  toFun x := (x.map g).sum
  map_zero' := by simp
  map_add' := by simp

def Air.profile (a : Air K) {c} (p : a.Rep S c) : Bag S K →+ ℝ :=
  Bag.total (fun m => m.eval a.σ p)

def Bag.pay (c : ℝ) (x : Bag S K) : Bag S K := x.map (Menu.pay c)

def Listing.bag (l : Listing S K) : Bag S K :=
  Finset.univ.val.map l.menu

lemma Listing.pay_bag (l : Listing S K) (d : ℝ) : (l.pay d).bag = l.bag.pay d := by
  rw [Bag.pay,bag,bag,Multiset.map_map]
  rfl

lemma Listing.profile_bag (l : Listing S K) (a : Air K) {c} (p : a.Rep S c) :
    a.profile p l.bag = ∑ i, (l.menu i).eval a.σ p := by
  simp only [Air.profile,Bag.total,AddMonoidHom.coe_mk,ZeroHom.coe_mk,bag,Multiset.map_map]
  rfl


def Bag.list (x : Bag S K) : Listing S K :=
  ⟨Fin x.toList.length,x.toList.get⟩

lemma Bag.bag_list (x : Bag S K) : x.list.bag = x := by
  change Finset.univ.val.map x.toList.get = x
  rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]

lemma Listing.empty_bag : (Listing.empty (S := S) (K := K)).bag = 0 := by
  simp [empty,bag]
  exact Finset.univ_eq_empty

variable [NumberField K]

def record (a : Air K) (c : ℝ) (l : Listing S K) (i : Trail.Index S) := book i.1 a c l i.2

private lemma depChoice {A : Type*} {B : A → Type*} [∀ i, Nonempty (B i)]
    {p : ∀ i, B i → Prop} {l : Filter A} (h : ∀ᶠ i in l, ∃ y, p i y) :
    ∃ f : (∀ i, B i), ∀ᶠ i in l, p i (f i) := by
  choose! f hf using fun i (hi : ∃ y, p i y) => hi
  exact ⟨f,h.mono hf⟩

namespace Atlas
variable (M : Atlas S) {a : Air K} {c : ℝ}

def V (a : Air K) (c : ℝ) (x : Bag S K) :=
  limUnder M.f (record a c x.list)

lemma empty (hv : Valid a c) :
    Tendsto (record a c Listing.empty) M.f (𝓝 0) :=
  M.tendsto fun C => book_empty C hv

variable [Price.Geometry]

lemma diff_ev (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, ∀ r > a.profile p l.bag - a.profile p l'.bag,
      ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
  have : ∀ C : Chart S, ∀ n, Nonempty (LocalPrice C a c n) :=
    fun C n => local_nonempty C hv.nn n
  choose f hf using fun C : Chart S => depChoice (book_difference C hv l l')
  let T : Trail S a c := ⟨f,fun C => (hf C).mono (fun _ h => h.1)⟩
  obtain ⟨p,hp⟩ := T.representative M hv

  let P (k : Listing S K) i := ∑ j, (k.menu j).play a.σ (T.mark i)
  have tend (k : Listing S K) : Tendsto (P k) M.f (𝓝 (a.profile p k.bag)) := by
    rw [Listing.profile_bag]
    exact tendsto_finsetSum _ (fun _ _ => hp _)
  have hd := ((tend l).sub (tend l')).add (small_η.comp M.snd)
  rw [add_zero] at hd
  have ev : ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ P l i - P l' i + η i.2 :=
    M.eventually (fun C => (hf C).mono fun _ h => h.2)
  exact ⟨p,fun _ h => (ev.and (hd.eventually (ge_mem_nhds h))).mono fun _ k => k.1.trans k.2⟩


lemma limit_exists (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (limUnder M.f (record a c l))) := by
  have bound l l' : ∃ r, ∀ᶠ i in M.f, record a c l i - record a c l' i ≤ r := by
    obtain ⟨p,h⟩ := M.diff_ev hv l l'
    exact ⟨_,h _ (lt_add_one _)⟩
  obtain ⟨b,hb⟩ := bound l Listing.empty
  obtain ⟨d,hd⟩ := bound Listing.empty l
  have ev : ∀ᶠ i in M.f, record a c l i ∈ Set.Icc (-1-d) (b+1) := by
    filter_upwards [hb,hd,(M.empty hv).eventually (Icc_mem_nhds
      (by cash : (-1:ℝ)<0) (by cash : (0:ℝ)<1))] with i hi hi' h
    constructor <;> cash [h.1,h.2]
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (M.double.map (record a c l))
    (le_principal_iff.mpr ev)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma limit_diff (hv : Valid a c) (l l' : Listing S K) :
    ∃ p : a.Rep S c, limUnder M.f (record a c l) - limUnder M.f (record a c l') ≤
      a.profile p l.bag - a.profile p l'.bag := by
  obtain ⟨p,h⟩ := M.diff_ev hv l l'
  exact ⟨p,le_of_forall_gt_imp_ge_of_dense fun _ hr => le_of_tendsto
    ((M.limit_exists hv l).sub (M.limit_exists hv l')) (h _ hr)⟩


lemma diff (hv : Valid a c) (x y : Bag S K) :
    ∃ p : a.Rep S c, M.V a c x - M.V a c y ≤ a.profile p x - a.profile p y := by
  simpa only [Bag.bag_list,V] using M.limit_diff hv x.list y.list

lemma limit (hv : Valid a c) (l : Listing S K) :
    Tendsto (record a c l) M.f (𝓝 (M.V a c l.bag)) := by
  have h (m k : Listing S K) (e : m.bag = k.bag) :
      limUnder M.f (record a c m) ≤ limUnder M.f (record a c k) := by
    obtain ⟨_,hi⟩ := M.limit_diff hv m k
    rwa [e,sub_self,sub_nonpos] at hi
  unfold V
  rw [le_antisymm (h _ l (Bag.bag_list _)) (h l _ (Bag.bag_list _).symm)]
  exact M.limit_exists hv l

lemma V_zero (hv : Valid a c) : M.V a c 0 = 0 :=
  by simpa only [Listing.empty_bag] using tendsto_nhds_unique (M.limit hv Listing.empty) (M.empty hv)

lemma list_limit (hv : Valid a c) (x : Bag S K) :
    Tendsto (record a c x.list) M.f (𝓝 (M.V a c x)) :=
  M.limit_exists hv _


lemma upper (hc : 0 < c) (x : Bag S K) (w : Place K) :
    M.V (warm w) c x ≤ M.V (cold K) 0 (x.pay (compRate w c)) := by
  have t := M.limit .base (x.list.pay (compRate w c))
  rw [Listing.pay_bag,Bag.bag_list] at t
  refine le_of_forall_pos_le_add (fun δ hd => le_of_tendsto_of_tendsto
    (M.list_limit (.place w hc) x) (t.add_const δ) ?_)
  exact M.eventually fun C => book_upper C x.list hc w hd

lemma product (hc : 0 < c) (x : Bag S K) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, M.V (cold K) 0 x ≤ ∑ w ∈ spots s, M.V (warm w) c x :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun _ _ => M.list_limit .base x)
    (tendsto_finsetSum _ fun w _ => M.list_limit (.place w hc) x)
    (fun i => book_product i.1 x.list hc i.2 s)

end Atlas
end OAI.NumberTheory.RankCircuits.PF
