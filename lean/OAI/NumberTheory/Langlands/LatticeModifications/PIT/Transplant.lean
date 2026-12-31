module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.Stored.Active

/-! # Minting shifts -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Aglet Filter

variable {I : Type} {M : Machine I} {H : Hedge M}
  {T : Turnip M} {G : Guard M} {P : Aglet I → Prop}

namespace Hedge

abbrev Before (H : Hedge M) (A : I → Tokens) (x : Aglet I) :=
  ∀ᶠ i in H.st.U.f, (H.st.K i).Before (A i) (x.w i)

variable {A B : I → Tokens} {x y : Aglet I}

theorem Before.free (h : H.Before x.w y) : Free H.st.U x y :=
  h.mono fun _ b => b.disjoint

theorem Before.left (h : H.Before (A ⊔ B) x) : H.Before A x :=
  h.mono fun _ b => b.mono le_sup_left le_rfl

theorem Before.right (h : H.Before (A ⊔ B) x) : H.Before B x :=
  h.mono fun _ b => b.mono le_sup_right le_rfl

theorem Before.mono_l (h : H.Before A x) (l : B ≤ A) : H.Before B x :=
  h.mono fun _ b => b.mono (l _) le_rfl

open Turnip

theorem Red.pink {m} (h : H.Red x m A) (r : H.Ready y)
    (l : y.w ≤ A) (w : H.st.F.White (y.width+x.width)) :
    Pink H (y+x) m := by
  have k : H.Before y.w x := Before.mono_l h.after l
  refine ⟨r.add h.toReady k.free,w,?_⟩
  filter_upwards [k,h.mark] with i b j
  obtain ⟨j,g,m⟩ := j
  refine ⟨j,g,?_⟩
  rw [add_comm]
  exact m.union (b.mono le_rfl m.1)

end Hedge

namespace Turnip
open Hedge

def Given (T : Turnip M) (H : Hedge M) (G : Guard M)
    (r : Region M) (x : Aglet I) :=
  ∃ v, T.Nice H x v ∧ permitsSow H.st.U G v ∧ fields H.st.U r v

variable {peel : Prop} (S : T.Strong H G peel) (k : G.Narrower H.guard H.st.U)
include S k

theorem Strong.issue {A a X m}
    (t : H.Trays P A a X m)
    {r} (hr : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (r i) ∧ r i ≤ H.region i)
    {y} (u : H.Ready y) (l : y.w ≤ A) (e : y.width = a) :
    slow H.st.U fun n =>
      let x := diag (-a) X n
      H.Ready x → H.Before A x → T.Given H G r (y+x) := by
  subst a
  have pink : Pinkish H (fun n => y + X n) m := by
    refine ⟨fun n => (t.red n).pink u l (t.white n), ?_⟩
    have v := (tendsto_const_nhds (x := y.width)).add t.tendsto
    rw [add_neg_cancel] at v
    exact v
  refine (S.mint _ _ _ pink hr).mono ?_
  intro n h
  let x := diag (-y.width) X n
  have w : (y+x).width = 0 := add_neg_cancel _
  have eq : diag 0 (fun n => y + X n) n = y+x := Aglet.ext rfl w.symm
  dsimp only at h
  rw [eq] at h
  change H.Ready x → _
  intro z b
  have q := u.add z (b.mono_l l).free
  obtain ⟨g,m,p,f⟩ := h q
  refine ⟨g,⟨q,w,m,?_,widened k p⟩,p,f⟩
  filter_upwards [hr,f] with i l d using d.mono l.2

theorem Strong.covers (patch : H.Patch P) (bank : BankZone H.st.U H.region)
    (a : H.Plot) :
    ∃ (a' b : H.Plot) (e : H.grove.edge a b) (f : H.grove.edge a' b),
      P a'.val.ag ∧ a.val.aux = b.val.aux ∧ a'.val.aux = b.val.aux ∧
      T.Sown H e.shoot ∧ T.Sown H f.shoot := by
  rcases a with ⟨a,h⟩
  let z := a.ag
  obtain ⟨y,u,e,p,(b : H.Before z.w y)⟩ :=
    patch.plant h.usage h.width.supports
  let A := z.w ⊔ y.w
  have w : H.Using A := Usage.union h.usage u.usage
  obtain ⟨X,m,t⟩ := patch.trays w h.width.supports
  have ok : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i) ∧ H.region i ≤ H.region i :=
    bank.mono fun _ j => ⟨j,le_rfl⟩
  obtain ⟨n,⟨f,g⟩,r,-,l⟩ :=
    t.pick ((S.issue k t ok h.ready le_sup_left rfl).and
      (S.issue k t ok u le_sup_right e))
  obtain ⟨_,f,-⟩ := f r l
  obtain ⟨_,g,-⟩ := g r l
  let x := diag (-a.width) X n
  change H.Before (z.w ⊔ y.w) x at l
  have dz : Free H.st.U z (y+x) := (b.free.symm.add l.left.free.symm).symm
  have dy : Free H.st.U y (z+x) := (b.free.add l.right.free.symm).symm
  have oy : H.Grown (y.bed a.aux) := ⟨u.usage,u.width,h.bound⟩
  have eq : z+(y+x) = (y.bed a.aux).ag+(z+x) := add_left_comm z y x
  exact
    ⟨⟨_,oy⟩, ⟨_,h.plus g.toReady dz⟩,
     ⟨_,g.legal (a := a) rfl dz⟩,
     ⟨_,f.legal (a := y.bed a.aux) eq dy⟩,
     p,rfl,rfl,g.sown rfl dz,f.sown eq dy⟩

structure Transplant (T : Turnip M) (H : Hedge M) (G : Guard M) (P : Aglet I → Prop) where
  x : Aglet I
  y : Aglet I
  v : Coins M (y+x).w
  rx : H.Ready x
  ry : H.Ready y
  px : P x
  py : P y
  d : Free H.st.U x y
  nice : T.Nice H (y+x) v
  permits : permitsSow H.st.U G v

abbrev Transplant.On (s : T.Transplant H G P) (a : Grain M.N) :=
  Free H.st.U a.ag (s.y+s.x)

def Transplant.Co (s : T.Transplant H G P) {a b} (e : Shoot M a b) :=
  ∀ᶠ i in H.st.U.f, (M.bench i).A.Commute (e.val i).arr (s.v i)

private abbrev Petition.word (p : Petition M) := p.a.w ⊔ p.b.w ⊔ p.c.w

private theorem plan {p} (asks : T.Asks H peel p)
    (patch : H.Patch P) {A} (h : H.Using A)
    {r} (hr : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (r i) ∧ r i ≤ H.region i) :
    ∃ s : T.Transplant H G P, s.x.width = -p.a.width ∧ T.Paid H G p s.x ∧
      H.Before A s.x ∧ H.Before A s.y ∧ fields H.st.U r s.v := by
  obtain ⟨y,u,e,o,b⟩ := patch.plant h asks.a.width.supports
  let B := p.word ⊔ A ⊔ y.w
  have w : H.Using B :=
    (((Usage.union asks.a.usage asks.b.usage).union asks.c.usage).union h).union u.usage
  obtain ⟨X,m,t⟩ := patch.trays w asks.a.width.supports
  have trial n : Trial H p (X n) (m n) :=
    let red := t.red n
    ⟨red.toReady,t.white n,red.mark,
      (Before.left (A := p.word ⊔ A) red.after).left⟩
  obtain ⟨n,⟨g,l⟩,z,px,aft⟩ :=
    t.pick ((S.issue k t hr u le_sup_right e).and
      (S.pay p asks _ _ trial t.tendsto))
  obtain ⟨v,g,m,f⟩ := g z aft
  let x := diag (-p.a.width) X n
  change H.Before (p.word ⊔ A ⊔ y.w) x at aft
  exact ⟨⟨x,y,v,z,u,px,o,aft.right.free.symm,g,m⟩,rfl,l z,aft.left.right,b,f⟩

end Turnip

namespace Hedge

abbrev Listeners (H : Hedge M) :=
  {A//H.Using A} × {r : Region M // ∀ i, (M.bench i).S.Tiny (r i)}

private def nil (H : Hedge M) : H.Listeners :=
  (⟨_,Usage.empty⟩,⟨fun _ => ⊥,fun _ => Store.tiny_bot _⟩)

private theorem directed (H : Hedge M) : IsDirectedOrder H.Listeners := by
  constructor
  intro a b
  exact ⟨(⟨_,Usage.union a.1.property b.1.property⟩,
    ⟨_,fun i => (a.2.property i).sup (b.2.property i)⟩),
    ⟨show a.1.val ≤ a.1.val ⊔ b.1.val from le_sup_left,
      show a.2.val ≤ a.2.val ⊔ b.2.val from le_sup_left⟩,
    ⟨show b.1.val ≤ a.1.val ⊔ b.1.val from le_sup_right,
      show b.2.val ≤ a.2.val ⊔ b.2.val from le_sup_right⟩⟩

end Hedge

namespace Turnip
open Hedge

structure Batch (T : Turnip M) (H : Hedge M) (G : Guard M) (P : Aglet I → Prop)
    (p : Petition M) where
  Ix : Type
  tail : Filter Ix
  ok : tail.NeBot
  s : Ix → T.Transplant H G P
  width i : (s i).x.width = -p.a.width
  paid i : T.Paid H G p (s i).x
  onPlots (a : H.Plot) : ∀ᶠ i in tail, (s i).On a.val
  co {a b} (f : Shoot M a b) : ∀ᶠ i in tail, (s i).Co f

theorem Strong.batch {peel} (S : T.Strong H G peel) (k : G.Narrower H.guard H.st.U)
    {p} (asks : T.Asks H peel p) (patch : H.Patch P)
    (bank : BankZone H.st.U H.region) :
    Nonempty (T.Batch H G P p) := by
  have := directed H
  have hn : Nonempty H.Listeners := ⟨nil H⟩
  let r (j : H.Listeners) i := H.region i \ j.2.val i
  have hr j : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (r j i) ∧ r j i ≤ H.region i :=
    bank.mono fun _ w => ⟨w.sdiff (j.2.property _),sdiff_le⟩
  choose s w pay x y f using fun j : H.Listeners => plan S k asks patch j.1.property (hr j)
  refine ⟨H.Listeners,atTop,inferInstance,s,w,pay,?_,?_⟩
  · intro a
    let j : H.Listeners := (⟨_,a.property.usage⟩,(nil H).2)
    filter_upwards [eventually_ge_atTop j] with i l
    exact (((y i).mono_l (B := a.val.ag.w) l.1).free.symm.add
      ((x i).mono_l (B := a.val.ag.w) l.1).free.symm).symm
  · intro a b g
    choose t h z using fun i => (M.bench i).s.exists_tiny (g.val i).arr
    let j : H.Listeners := ((nil H).1,⟨t,h⟩)
    filter_upwards [eventually_ge_atTop j] with m l
    filter_upwards [f m] with i u
    exact ((z i).mono (show t i ≤ m.2.val i from l.2 i)).commute u disjoint_sdiff_self_right

end Turnip
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
