module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Transplant
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Petition
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashDraw
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SowAsh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Trial vouchers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Aglet Filter

variable {I : Type} {M : Machine I} {H : Hedge M}
  {T : Turnip M} {peel : Prop}
  {a b : Grain M.N}

theorem Hedge.Legal.same {f g : Shoot M a b}
    (h : H.Legal f) (e : f.Same H.st.U g) : H.Legal g where
  width := h.width
  supports := by filter_upwards [h.supports,e] with i h e; rwa [←e]
  accepts := by filter_upwards [h.accepts,e] with i h e; rwa [←e]

namespace Turnip

theorem Sown.legal {f : Shoot M a b} (h : T.Sown H f) : H.Legal f := by
  cases h
  rename_i n k e
  exact (n.legal rfl k).same e.symm

theorem Identity.legal {f : Shoot M a b} (h : Identity f) (u : H.Coherent) :
    H.Legal f := by cases h; exact H.legal_id u _

variable {p : Petition M} {x : Aglet I} {m : I → Marker}

namespace Trial

variable (t : Trial H p x m)
include t

theorem red : H.Red x m (p.a.w ⊔ p.b.w ⊔ p.c.w) :=
  ⟨t.toReady,t.after,t.mark⟩

theorem before : H.Before (p.a.w ⊔ p.b.w ⊔ p.c.w) x := t.after

theorem free_a : Free H.st.U p.a x := t.before.left.left.free
theorem free_b : Free H.st.U p.b.ag x := t.before.left.right.free
theorem free_c : Free H.st.U p.c.ag x := t.before.right.free

variable (h : T.Asks H peel p)
include h


omit h in
theorem pink {y : Aglet I} (r : H.Ready y)
    (l : y.w ≤ p.a.w ⊔ p.b.w ⊔ p.c.w)
    (w : p.a.width ≤ y.width) : Pink H (y+x) m := by
  apply t.red.pink r l
  have le : p.a.width+x.width ≤ y.width+x.width := add_le_add_left w _
  refine ⟨?_,t.white.nonneg.trans le,?_⟩
  · exact (r.add t.toReady (t.before.mono_l l).free).width.supports
  intro i b
  obtain ⟨j,p⟩ := t.white.positive i b
  exact ⟨j,p.trans_le (le _)⟩

theorem pink_a : Pink H (p.a+x) m :=
  t.pink h.a (le_sup_left.trans le_sup_left) le_rfl

theorem pink_b : Pink H (p.b.ag+x) m :=
  t.pink h.b.ready (le_sup_right.trans le_sup_left) (h.a.width.le_of_le h.b.width h.f.width)

theorem pink_c : Pink H (p.c.ag+x) m :=
  t.pink h.c.ready le_sup_right h.width_c

theorem legal_f : H.Legal (p.f.plus x) := h.f.plus t.free_a t.free_b

theorem legal_d (u : H.Coherent) : H.Legal (p.d.plus x) := by
  have d : H.Legal p.d := h.d.elim (fun k => k.2.legal u) (fun k => k.2.legal)
  exact d.plus t.free_c t.free_b


theorem backs (u : H.Coherent) :
    ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (p.fire x i) ∧
      (M.bench i).s.Supports (H.region i) (p.drive x i) := by
  filter_upwards [(t.legal_f h).supports,(t.legal_d h u).supports] with i f d
  exact ⟨((M.bench i).s.supports_passive ..).seq (Shoot.supports_ash _ _ f),
    Shoot.supports_ash _ _ d⟩

end Trial

open scoped Topology

theorem Asks.pinkish (h : T.Asks H peel p)
    {X : ℕ → Aglet I} {m : ℕ → I → Marker}
    (t : ∀ n, Trial H p (X n) (m n))
    (lim : Tendsto (fun n => (X n).width) atTop (𝓝 (-p.a.width))) :
    Pinkish H (fun n => p.a + X n) m :=
  ⟨fun n => (t n).pink_a h, by simpa only [Aglet.add_width,add_neg_cancel] using lim.const_add p.a.width⟩


theorem Pink.streak (v : Pink H x m) (a : H.st.Adjusted) :
    Mark H.st x.width x.w m where
  white := v.white
  width := Near.of_approaches a.pad v.width
  allowed := v.usage.toAllowed
  marked := v.mark.mono fun _ j => ⟨j.2.2,j.1.1⟩
  gate := v.mark.mono fun _ j => j.2.1
  trim := a.trim _ v.usage.spare.roleSpare

theorem Pink.fits {y} (v : Pink H x m) (w : Pink H (x+y) m) (k : Free H.st.U x y) :
    Fits H.st x.w m y.w where
  disj := k
  before := by
    filter_upwards [v.mark,w.mark,k] with i j h d
    apply h.2.2.before.mono _ le_rfl
    exact le_sdiff.mpr ⟨le_sup_right,d.symm.mono_right j.2.2.subset⟩


/-- Voucher equations at a trial, minus greenness. -/
def Leaf (r : ActiveTest M) (G : Guard M) (H : Hedge M) (p : Petition M)
    (x : Aglet I) (v : Coins M (p.Y x)) :=
  ∃ y : ∀ i, p.Draw x i, ∀ᶠ i in H.st.U.f,
    (∀ E, G.accepts i (seedCar M i (v i) E)) ∧
    G.accepts i (Car.mk (y i) (g := deg ((p.c.plus x).w i))) ∧
    (M.bench i).s.Supports (H.region i) (v i) ∧
    (M.bench i).s.Supports (H.region i) (y i) ∧
    r i (p.change x i (v i) (y i))

theorem paid_leaf
    {X : ℕ → Aglet I} {r : ActiveTest M} {G : Guard M}
    {green : ∀ {Y}, Coins M Y → Prop} {v : ∀ n, Coins M (p.Y (X n))}
    (cashable : ∀ n, Leaf r G H p (X n) (v n))
    (color : slow H.st.U (fun k => green (fun i => v (k i) i))) :
    slow H.st.U fun k =>
      let x := diag (-p.a.width) X k
      H.Ready x → (cash r H.st.U green).Paid H G p x := by
  have := color.ci
  choose y h using cashable
  refine (color.and (slow.often h)).mono ?_
  exact fun k e _ => paid_cash ⟨(fun i => v (k i) i), (fun i => y (k i) i), e⟩

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
