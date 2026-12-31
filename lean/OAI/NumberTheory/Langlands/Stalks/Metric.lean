module

public import OAI.NumberTheory.Langlands.Stalks.Unpack
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Order.Filter.CountableInter
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Topology.Sequences

/-!
# Cut metric control into germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stalks

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : I → Ac.{0}}


variable [∀ i, Abel (C i)] {X Y : Cat l C}

theorem push_mk {f : ∀ i, Mor (X i) (Y i)} {p : ∀ i, Sb (X i)} :
    (mk (X := X) f).push (cut p) = cut fun i => (f i).push (p i) := by
  unfold cut
  erw [← Mor.range_seq]
  refine range_mk.trans ?_
  change cut (fun i => ((p i).incl ≫ₐ f i).range) = cut _
  simp [Mor.range_seq]

def bits (x : Sb X) : ∀ i, Sb (X i) := (cut_surjective x).choose

@[simp] theorem cut_bits (x : Sb X) : cut (bits x) = x := (cut_surjective x).choose_spec

variable [∀ i, Measured (C i)] {A : Ac.{0}} [Abel A] [Measured A]

structure Isometric (F : AF A (Cat l C)) : Prop where
  exact : F.Exact
  length (X : A) : ∀ᶠ i in l, len (C i) (F X i) = len A X
variable {F G : AF A (Cat l C)} {P : A}

theorem Isometric.sb (h : Isometric F) (x : Sb P)
    {s : ∀ i, Sb (F P i)} (hs : cut s = F.sub x) :
    ∀ᶠ i in l, (len (C i)).sb (s i) = (len A).sb x := by
  let f := rep (F.map x.incl)
  have a : (Stalks.mk f).Monic := by
    unfold f; rw [mk_rep]; exact h.exact.map_monic x.incl_monic
  have b : cut s = cut fun i => (f i).range := by
    rw [← range_mk]
    unfold f
    rw [mk_rep, hs]
    rfl
  filter_upwards [eq_cut.mp b, monic_mk.mp a, h.length x.obj] with i e m v
  rw [e]
  exact ((len _).rk_monic m).trans v

theorem Isometric.bits_dist (h : Isometric F) (x y : Sb P) :
    ∀ᶠ i in l, dist (bits (F.sub x) i) (bits (F.sub y) i) = dist x y := by
  have a : cut (fun i => bits (F.sub x) i ⊔ bits (F.sub y) i) = F.sub (x ⊔ y) := by
    rw [← sup_cut, cut_bits, cut_bits, h.exact.sub_sup]
  have b : cut (fun i => bits (F.sub x) i ⊓ bits (F.sub y) i) = F.sub (x ⊓ y) := by
    rw [← inf_cut, cut_bits, cut_bits, h.exact.sub_inf]
  filter_upwards [h.sb _ a, h.sb _ b] with i a b
  rw [Sb.dist_eq, Sb.dist_eq, Length.sbDist, Length.sbDist, a, b]

variable [CountableInterFilter l]

open scoped Topology

theorem Isometric.tendsto (h : Isometric F) {s : ℕ → Sb P} {x : Sb P}
    (hs : Tendsto s atTop (𝓝 x)) :
    ∀ᶠ i in l, Tendsto (fun n => bits (F.sub (s n)) i) atTop (𝓝 (bits (F.sub x) i)) := by
  filter_upwards [eventually_countable_forall.mpr fun n => h.bits_dist (s n) x] with i hi
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [hi] using tendsto_iff_dist_tendsto_zero.mp hs

theorem Isometric.closed_eq (h : Isometric F) (k : Isometric G) (f : Mor (F P) (G P)) :
    IsClosed {x | f.push (F.sub x) = G.sub x} := by
  cases f using morElim; rename_i f
  have iff (x) : (Stalks.mk f).push (F.sub x) = G.sub x ↔
      ∀ᶠ i in l, (f i).push (bits (F.sub x) i) = bits (G.sub x) i := by
    rw [← eq_cut, ← push_mk, cut_bits, cut_bits]
  refine IsSeqClosed.isClosed fun {s} {x} hmem hs => (iff x).mpr ?_
  filter_upwards [h.tendsto hs, k.tendsto hs,
    eventually_countable_forall.mpr fun n => (iff (s n)).mp (hmem n)] with i a b c
  exact tendsto_nhds_unique_of_eventuallyEq ((f i).continuous_push.tendsto _ |>.comp a) b
    (.of_forall c)

variable [∀ i, Tensor (C i)] [∀ i, Tensor (D i)] [∀ i, Abel (D i)]

theorem Isometric.closed_lift (h : Isometric F) {s : ∀ i, TFun (D i) (C i)}
    (e : ∀ i, (s i).Exact)
    (r : ∀ i X, IsClosed (Set.range ((s i).sub (X := X))))
    {Y : Cat l D} (f : Mor (F P) (map s Y)) :
    IsClosed {x | f.push (F.sub x) ∈ Set.range (map s).sub} := by
  cases f using morElim; rename_i f
  have iff (x) : (Stalks.mk f).push (F.sub x) ∈ Set.range (map s).sub ↔
      ∀ᶠ i in l, (f i).push (bits (F.sub x) i) ∈ Set.range (s i).sub := by
    conv => lhs; rw [← cut_bits (F.sub x), push_mk]
    constructor
    · rintro ⟨y,k⟩
      obtain ⟨y,rfl⟩ := cut_surjective y
      rw [map_cut e] at k
      exact (eq_cut.mp k).mono fun _ a => ⟨_,a⟩
    · intro hx
      obtain ⟨y,hy⟩ := exists_ae (fun _ => ⊥) hx
      exact ⟨cut y,(map_cut e).trans (eq_cut.mpr hy)⟩
  refine IsSeqClosed.isClosed fun {u} {x} hu ux => (iff x).mpr ?_
  filter_upwards [h.tendsto ux, eventually_countable_forall.mpr fun n => (iff (u n)).mp (hu n)] with i a b
  exact (r _ _).mem_of_tendsto (((f i).continuous_push.tendsto _).comp a) (.of_forall b)

end OAI.NumberTheory.Langlands.Stalks
