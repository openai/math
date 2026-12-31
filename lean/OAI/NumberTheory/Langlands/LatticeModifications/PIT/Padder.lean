module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Seed padding -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory Filter
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M}

namespace Guard

variable {i : I} {G : Guard M} {b : (M.bench i).S.Region}

private def Nice (G : Guard M) (i : I) (b : (M.bench i).S.Region)
    {X Y} (f : (M.bench i).Arr X Y) :=
  G.Safe i f ∧ (M.bench i).s.Supports b f

private theorem Nice.seq {X Y Z} {f : (M.bench i).Arr X Y} {g : (M.bench i).Arr Y Z}
    (h : Nice G i b f) (j : Nice G i b g) (c : G.Coherent i) :
    Nice G i b (f ≫ₐ g) :=
  ⟨c.safe_seq h.1 j.1, h.2.seq j.2⟩

private theorem summand (safe : G.SafeRank i)
    (bank : (M.bench i).S.Bank b) {X Y}
    (h : (M.bench i).rank X ≤ (M.bench i).rank Y) :
    ∃ (u : (M.bench i).Arr X Y) (v : (M.bench i).Arr Y X),
      Nice G i b u ∧ Nice G i b v ∧ u ≫ₐ v = aid _ := by
  obtain ⟨Z,hz⟩ := (M.bench i).has_rank _ (sub_nonneg.mpr h)
  obtain ⟨u,v,s,t,q,_⟩ := safe Bool (fun k => cond k X Z) Y (by simp [hz]) b bank
  exact ⟨u true,v true,s true,t true,q true⟩


private theorem ones (safe : G.SafeRank i) (c : G.Coherent i)
    (bank : (M.bench i).S.Bank b) {X} {n : ℕ}
    (h : (M.bench i).rank X ≤ n) :
    ∃ (p : Fin n → (M.bench i).Arr X (tUnit _))
      (q : Fin n → (M.bench i).Arr (tUnit _) X),
      (∀ k, Nice G i b (p k)) ∧ (∀ k, Nice G i b (q k)) ∧
      (∑ k, p k ≫ₐ q k) = aid _ := by
  obtain ⟨Y,hy⟩ := (M.bench i).has_rank n (Nat.cast_nonneg _)
  obtain ⟨u,v,hu,hv,e⟩ := summand safe bank (h.trans hy.ge)
  obtain ⟨i,r,j,s,_,_,m⟩ :=
    safe (Fin n) (fun _ => tUnit _) Y (by simp [hy]) b bank
  refine ⟨fun k => u ≫ₐ r k, fun k => i k ≫ₐ v, fun k => hu.seq (s k) c,
    fun k => Nice.seq (j k) hv c, ?_⟩
  calc
    _ = ∑ k, (u ≫ₐ r k ≫ₐ i k) ≫ₐ v := by simp
    _ = aid _ := by rw [← Mor.sum_seq, ← Mor.seq_sum, m]; simpa using e

end Guard


private theorem ent_sum
    {i : I} (X : Atom (M.N i) Grade) {κ : Type} [Fintype κ]
    (a : κ → (M.bench i).Arr X.aux X.aux)
    (h : ∑ k, a k = aid _) :
    (∑ k, (Ent.ofEq _ _ rfl (a k) : Ent (M.R i) (M.bench i).A X X)) =
      Ent.id _ _ X := by
  let F : (M.bench i).Arr X.aux X.aux →+ Ent (M.R i) (M.bench i).A X X :=
    { toFun := Ent.ofEq _ _ rfl
      map_zero' := by simp [Ent.ofEq]
      map_add' := by intros; rw [Ent.ofEq, Ent.ofEq, Ent.ofEq, Car.pure_add, Car.regrade_add] }
  change ∑ k, F (a k) = F (aid _)
  rw [← map_sum, h]

namespace Hedge

theorem Legal.fromWire
    {a b : Grain M.N} (e : a.w = b.w)
    (f : ∀ i, (M.bench i).Arr (a.aux i) (b.aux i))
    (v : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (f i))
    (s : ∀ᶠ i in H.st.U.f, H.guard.Safe i (f i)) :
    H.Legal (Shoot.fromWire M a b e f) where
  width := .of_forall fun _ => by rw [Grain.year, Grain.year, e]
  supports := by
    filter_upwards [v] with i w
    exact Guard.Safe.ofEq (x := a.atom i) (y := b.atom i) (Guard.ofRegion_safe H.region w)
      (congrArg deg (congrFun e i))
  accepts := by
    filter_upwards [s] with i w
    exact Guard.Safe.ofEq (x := a.atom i) (y := b.atom i) w
      (congrArg deg (congrFun e i))


def withGuard (H : Hedge M) (g : Guard M) := { H with guard := g }

theorem Legal.widen {g : Guard M} {a b} {x : Shoot M a b}
    (h : (H.withGuard g).Legal x) (k : g.Narrower H.guard H.st.U) :
    H.Legal x :=
  ⟨h.width, h.supports,
    (k.accepts.and h.accepts).mono fun _ v => v.1 _ v.2⟩


theorem Basic.wires (h : H.Basic) (a : Grain M.N) (v : H.Grown a) :
    ∃ n, ∃ (p : Fin n → H.Arrow a (a.ag.root M))
      (q : Fin n → H.Arrow (a.ag.root M) a),
      (Shoot.id M a).Same H.st.U (∑ k, (p k).shoot.seq (q k).shoot) := by
  obtain ⟨r,hr⟩ := v.bound
  obtain ⟨n,hn⟩ := exists_nat_ge r
  have g := (h.guard.and (h.bank.and hr)).mono fun _ s =>
    Guard.ones s.1.2 s.1.1 s.2.1 (s.2.2.trans hn)
  obtain ⟨f,hf,g⟩ := eventually_iff_exists_mem.mp g
  choose! p q gp gq er using g
  change ∀ᶠ i in H.st.U.f, i ∈ f at hf
  refine ⟨n,
    fun k => ⟨Shoot.fromWire M _ _ rfl (fun i => p i k), Legal.fromWire _ _
      (hf.mono fun _ h => (gp _ h k).2) (hf.mono fun _ h => (gp _ h k).1)⟩,
    fun k => ⟨Shoot.fromWire M _ _ rfl (fun i => q i k), Legal.fromWire _ _
      (hf.mono fun _ h => (gq _ h k).2) (hf.mono fun _ h => (gq _ h k).1)⟩, ?_⟩
  filter_upwards [hf] with i hi
  rw [Shoot.val_sum]
  symm
  refine Eq.trans ?_ (ent_sum (a.atom i) _ (er i hi))
  apply Finset.sum_congr rfl
  intro k _
  exact Ent.ofEq_seq _ _ rfl rfl (p i k) (q i k)
    (x := a.atom i) (y := (a.ag.root M).atom i) (z := a.atom i)



variable {C : Type} [Category.{0} C] [Preadditive C]
  {X : H.grove.graph.Rep C}
  {P : Aglet I → Prop} {g : Guard M}
  {A : Graph} {u : A.Map H.grove.graph}

theorem Plotter.basic_small (π : H.Plotter P g u) : (H.withGuard g).Basic :=
  ⟨π.healthy,π.bank⟩

theorem withGuard_grown {a} (v : H.Grown a) : (H.withGuard g).Grown a :=
  ⟨v.usage,v.width,v.bound⟩

theorem Plotter.padded (π : H.Plotter P g u) (h : H.grove.Plants X) :
    Graph.Chase.Padded (X := X) u (fun i => H.Single (u.obj i)) := by
  intro i
  let v := u.obj i
  let single : H.Plot := ⟨_, v.property.ready.root⟩
  obtain ⟨j,e⟩ := π.hits single (π.src i)
  have hs : H.Single (u.obj j) := by rw [e]; exact ⟨_,rfl⟩
  obtain ⟨n,p,q,r⟩ : ∃ n, ∃
      (p : Fin n → (H.withGuard g).Arrow (u.obj i).val (u.obj j).val)
      (q : Fin n → (H.withGuard g).Arrow (u.obj j).val (u.obj i).val),
      (Shoot.id M _).Same H.st.U (∑ k, (p k).shoot.seq (q k).shoot) := by
    rw [e]
    exact π.basic_small.wires v.val (withGuard_grown v.property)
  let d (k) : H.grove.edge (u.obj i) (u.obj j) :=
    ⟨_, (p k).legal.widen π.narrow⟩
  let t (k) : H.grove.edge (u.obj j) (u.obj i) :=
    ⟨_, (q k).legal.widen π.narrow⟩
  choose m g using fun k => π.fully h (t k) (q k).legal.accepts
  refine ⟨n, fun _ => j, fun _ => hs, m, fun k => X.map (d k),
     fun k => π.span h _ (p k).legal.accepts, ?_⟩
  let id : H.grove.edge (u.obj i) (u.obj i) := Arrow.id π.coherent _
  change _ = 𝟙 (X.obj (u.obj i))
  rw [← h.id id rfl,
    h.sums (fun k => Arrow.seq (d k) π.coherent (t k)) id r]
  apply Finset.sum_congr rfl
  intro k _
  rw [g k]
  exact (h.seq _ _ _ rfl).symm

end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
