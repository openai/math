module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The mixed-complex lemma, additive core

Applied to cohomology of filtered complexes after décalage.
We axiomatize an exact couple tower with finite bounds in each degree,
and two decreasing systems (Hodge filtration and its conjugate)
of maps into it, jointly opposed on associated graded. We deduce
degeneration (all connecting morphisms vanish, also on the Hodge pieces),
injectivity and strictness of the Hodge pieces, and mixed opposition.

Nothing about vector spaces or conjugation is needed here. Passing
to complex subspaces is a separate bridge.
-/

@[expose] public section

open Function Filter

universe u

namespace OAI.NumberTheory.Transcendence.Deligne

/-- Cohomology LESs for an increasing tower. Weight index before degree. -/
structure WTower where
  tot (n : ℤ) : AddCommGrpCat.{u}
  W (m n : ℤ) : AddCommGrpCat.{u}
  gr (m n : ℤ) : AddCommGrpCat.{u}
  inc (m n : ℤ) : W m n →+ tot n
  up (m n : ℤ) : W (m-1) n →+ W m n
  π (m n : ℤ) : W m n →+ gr m n
  δ (m : ℤ) ⦃i j : ℤ⦄ : i+1=j → gr m i →+ W (m-1) j
  inc_up (m n : ℤ) (x) : inc m n (up m n x) = inc (m-1) n x
  les (m : ℤ) : Cx.LES (up m) (π m) (δ m)

namespace WTower

structure Regular (A : WTower) : Prop where
  bot (m : ℤ) (h : m < 0) (n : ℤ) : Subsingleton (A.W m n)
  eventual (n : ℤ) : ∀ᶠ m in atTop, Bijective (A.inc m n)

def Degenerates (A : WTower) : Prop :=
  ∀ m ⦃i j : ℤ⦄ (h : i+1=j) (x), A.δ m h x = 0

structure Hom (A B : WTower) where
  tot (n : ℤ) : A.tot n →+ B.tot n
  W (m n : ℤ) : A.W m n →+ B.W m n
  gr (m n : ℤ) : A.gr m n →+ B.gr m n
  inc (m n : ℤ) (x) : B.inc m n (W m n x) = tot n (A.inc m n x)
  up (m n : ℤ) (x) : B.up m n (W (m-1) n x) = W m n (A.up m n x)
  π (m n : ℤ) (x) : B.π m n (W m n x) = gr m n (A.π m n x)
  δ (m : ℤ) ⦃i j : ℤ⦄ (h : i+1=j) (x) :
    B.δ m h (gr m i x) = W (m-1) j (A.δ m h x)

private lemma ascend {P : ℤ → Prop} (neg : ∀ m, m < 0 → P m)
    (succ : ∀ m, P (m-1) → P m) (m : ℤ) : P m :=
  Int.inductionOn' m (-1) (neg _ (by decide))
    (fun _ _ ih => succ _ (by rwa [add_sub_cancel_right]))
    (fun _ _ _ => neg _ (by omega))

private lemma weakMono {P : ℤ → Prop} (succ : ∀ m, P (m-1) → P m) : Monotone P :=
  monotone_int_of_le_succ fun _ h => succ _ (by rwa [add_sub_cancel_right])

private lemma descend {P : ℤ → Prop} (eventual : ∀ᶠ m in atTop, P m)
    (pred : ∀ m, P m → P (m-1)) (m : ℤ) : P m := by
  obtain ⟨k,hk,hm⟩ := (eventual.and (eventually_ge_atTop m)).exists
  by_contra h
  exact weakMono (P := fun i => ¬ P i) (fun i => mt (pred i)) hm h hk

variable {A B C : WTower}

private lemma inj_at (m n : ℤ) (h : ∀ x, A.δ m (sub_add_cancel n 1) x = 0) :
    Injective (A.up m n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x,rfl⟩ := ((A.les m).left (sub_add_cancel n 1) x).mp hx
  apply h

lemma Degenerates.up (d : A.Degenerates) (m n : ℤ) : Injective (A.up m n) :=
  inj_at m n (d m _)

lemma Degenerates.π (d : A.Degenerates) (m n : ℤ) : Surjective (A.π m n) :=
  fun x => ((A.les m).right rfl x).mp (d _ _ x)

lemma Degenerates.inc (d : A.Degenerates) (r : A.Regular) (m n : ℤ) :
    Injective (A.inc m n) := by
  refine descend (P := fun k => Injective (A.inc k n))
    ((r.eventual n).mono fun _ h => h.1) ?_ m
  exact fun k ih _ _ e => d.up k n (ih (by rwa [A.inc_up,A.inc_up]))

namespace Hom

lemma ext {f g : A.Hom B}
    (h : f.tot = g.tot) (k : f.W = g.W) (l : f.gr = g.gr) : f = g := by
  cases f; cases g; cases h; cases k; cases l; rfl

def comp (f : B.Hom C) (g : A.Hom B) : A.Hom C where
  tot n := (f.tot n).comp (g.tot n)
  W m n := (f.W m n).comp (g.W m n)
  gr m n := (f.gr m n).comp (g.gr m n)
  inc _ _ _ := by simp [inc]
  up _ _ _ := by simp [up]
  π _ _ _ := by simp [π]
  δ _ _ _ := by simp [δ]

variable (f : A.Hom B)

lemma maps (m : ℤ) :
    (A.les m).Maps (B.les m) (f.W (m-1)) (f.W m) (f.gr m) where
  comm_f _ := AddMonoidHom.ext (f.up _ _)
  comm_g _ := AddMonoidHom.ext (f.π _ _)
  comm_δ _ _ _ := AddMonoidHom.ext (f.δ _ _)

lemma strict (a : A.Regular) (b : B.Regular) (d : B.Degenerates)
    (n : ℤ) (h : ∀ m, Injective (f.gr m n)) (m : ℤ) :
    ∀ x y, f.tot n x = B.inc m n y → ∃ z, A.inc m n z = x ∧ f.W m n z = y := by
  revert m; apply descend
  · refine ((a.eventual n).and (b.eventual n)).mono ?_
    rintro k ⟨ha,hb⟩ x y e
    obtain ⟨z,rfl⟩ := ha.2 x
    exact ⟨z,rfl,hb.1 ((f.inc ..).trans e)⟩
  · intro k ih x y e
    obtain ⟨z,rfl,hz⟩ := ih x (B.up k n y) (by rwa [B.inc_up])
    have h0 : A.π k n z = 0 := h k (by
      rw [← f.π, hz, map_zero]
      exact ((B.les k).mid n).apply_apply_eq_zero _)
    obtain ⟨z,rfl⟩ := ((A.les k).mid n z).mp h0
    exact ⟨z,(A.inc_up ..).symm,d.up k n ((f.up ..).trans hz)⟩

lemma injective (a : A.Regular) (b : B.Regular) (d : B.Degenerates)
    (n : ℤ) (h : ∀ m, Injective (f.gr m n)) : Injective (f.tot n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl,-⟩ := f.strict a b d n h (-1) x 0 (by simpa)
  rw [(a.bot (-1) (by decide) n).elim z 0,map_zero]

structure Iso : Prop where
  tot (n : ℤ) : Bijective (f.tot n)
  W (m n : ℤ) : Bijective (f.W m n)
  gr (m n : ℤ) : Bijective (f.gr m n)

lemma iso (a : A.Regular) (b : B.Regular)
    (h : ∀ m n, Bijective (f.gr m n)) : f.Iso := by
  have w : ∀ m n, Bijective (f.W m n) := by
    apply ascend
    · intro m hm n
      exact ⟨fun _ _ _ => (a.bot _ hm n).elim .., fun _ => ⟨0,(b.bot _ hm n).elim ..⟩⟩
    · exact fun m ih => (f.maps m).mid ih (h m)
  refine ⟨fun n => ?_,w,h⟩
  obtain ⟨m,ha,hb⟩ := ((a.eventual n).and (b.eventual n)).exists
  rw [← Bijective.of_comp_iff _ ha,
    ← show B.inc m n ∘ f.W m n = f.tot n ∘ A.inc m n from funext (f.inc m n)]
  exact hb.comp (w m n)

private noncomputable def invAux {X Y : AddCommGrpCat} (g : X →+ Y) (h : Bijective g) :
    Y →+ X :=
  (AddEquiv.ofBijective g h).symm

private lemma invAux_spec {X Y : AddCommGrpCat} (g : X →+ Y) (h : Bijective g) (x) :
    g (invAux g h x) = x :=
  (AddEquiv.ofBijective g h).apply_symm_apply x

variable {f}

@[no_expose] noncomputable def Iso.inv (h : f.Iso) : B.Hom A where
  tot n := invAux _ (h.tot n)
  W m n := invAux _ (h.W m n)
  gr m n := invAux _ (h.gr m n)
  inc m n x := (h.tot n).1 (by rw [← f.inc, invAux_spec, invAux_spec])
  up m n x := (h.W m n).1 (by rw [← f.up, invAux_spec, invAux_spec])
  π m n x := (h.gr m n).1 (by rw [← f.π, invAux_spec, invAux_spec])
  δ m _ _ _ _ := (h.W _ _).1 (by rw [← f.δ, invAux_spec, invAux_spec])

lemma Iso.inv_tot (h : f.Iso) (n : ℤ) (x) : f.tot n (h.inv.tot n x) = x :=
  invAux_spec _ _ _

lemma Iso.inv_gr (h : f.Iso) (m n : ℤ) (x) : f.gr m n (h.inv.gr m n x) = x :=
  invAux_spec _ _ _

lemma Iso.inv_W (h : f.Iso) (m n : ℤ) (x) : f.W m n (h.inv.W m n x) = x :=
  invAux_spec _ _ _

lemma Iso.degenerates (h : f.Iso) (d : B.Degenerates) : A.Degenerates :=
  fun _ _ _ _ _ => (h.W _ _).1 (by rw [← f.δ, d, map_zero])

end Hom

/-- A decreasing system mapping to the cohomology tower. -/
structure Side (C : WTower.{u}) where
  obj : ℤ → WTower.{u}
  f (p : ℤ) : (obj p).Hom C
  regular (p : ℤ) : (obj p).Regular
  anti ⦃p q : ℤ⦄ : p ≤ q → ∃ i : (obj q).Hom (obj p), (f p).comp i = f q
  full : (f 0).Iso

lemma Side.anti_gr (F : Side C) {p q : ℤ} (h : p ≤ q) (m n : ℤ) (x) :
    ∃ y, (F.f p).gr m n y = (F.f q).gr m n x := by
  obtain ⟨i,e⟩ := F.anti h
  exact ⟨_,congrArg (fun g => Hom.gr g m n x) e⟩

lemma Side.anti_tot (F : Side C) {p q : ℤ} (h : p ≤ q) (n : ℤ) (x) :
    ∃ y, (F.f p).tot n y = (F.f q).tot n x := by
  obtain ⟨i,e⟩ := F.anti h
  exact ⟨_,congrArg (fun g => Hom.tot g n x) e⟩

/-- Opposition on the associated graded. -/
structure Opposed (F G : Side C) : Prop where
  regular : C.Regular
  joint (m n p q : ℤ) (h : p+q=m+1) :
    Bijective (fun z => (F.f p).gr m n (Prod.fst z) + (G.f q).gr m n z.2)

lemma Side.anti_W (F : Side C) {p q : ℤ} (h : p ≤ q) (m n : ℤ) (x) :
    ∃ y, (F.f p).W m n y = (F.f q).W m n x := by
  obtain ⟨i,e⟩ := F.anti h
  exact ⟨_,congrArg (fun g => Hom.W g m n x) e⟩

namespace Opposed

variable {F G : Side C} (o : Opposed F G)
include o

lemma swap : Opposed G F where
  regular := o.regular
  joint m n p q h := by
    convert (o.joint m n q p (by omega)).comp (Equiv.prodComm ..).bijective using 1
    funext z; exact add_comm ..

lemma inj_gr (m n p : ℤ) : Injective ((F.f p).gr m n) := by
  intro x y e
  have a := (o.joint m n p (m+1-p) (by omega)).1
  exact congrArg Prod.fst (a (a₁ := (x,0)) (a₂ := (y,0)) (by simp [e]))

lemma disjoint_gr (m n p q : ℤ) (h : m < p+q)
    (x y) (e : (F.f p).gr m n x = (G.f q).gr m n y) : x = 0 := by
  obtain ⟨z,hz⟩ := G.anti_gr (p := m+1-p) (q := q) (by omega) m n y
  have a := (o.joint m n p (m+1-p) (by omega)).1
  exact congrArg Prod.fst (a (a₁ := (x,0)) (a₂ := (0,z)) (by simp [e,hz]))

omit o in
private def Strong (F G : Side C) (m : ℤ) : Prop :=
  ∀ n p q : ℤ, m < p+q → ∀ x y,
    (F.f p).W m n x = (G.f q).W m n y → x = 0

private lemma vanishes (m : ℤ) (ih : Strong F G (m-1))
    {i j : ℤ} (h : i+1=j) (z) : C.δ m h z = 0 := by
  have raise (p : ℤ) (hp : 0 ≤ p) :
      ∃ x, (F.f p).W (m-1) j x = C.δ m h z := by
    induction p, hp using Int.leInduction with
    | base => exact (F.full.W _ _).2 _
    | succ p _ prev =>
      obtain ⟨x,e⟩ := prev
      obtain ⟨⟨u,v⟩,uv⟩ := (o.joint m i (p+1) (m-p) (by omega)).2 z
      let w := (F.obj (p+1)).δ m h u
      obtain ⟨y,r⟩ := F.anti_W (p := p) (q := p+1) (by omega) (m-1) j w
      have eqn : x-y = 0 := by
        apply ih j p (m-p) (by omega) _ ((G.obj _).δ m h v)
        rw [map_sub, e, r, ← (G.f _).δ, ← (F.f _).δ]
        rw [← uv,map_add]
        exact add_sub_cancel_left _ _
      exact ⟨w,by rw [← r, ← sub_eq_zero.mp eqn, e]⟩
  obtain ⟨x,hx⟩ := raise (max 0 m) (le_max_left ..)
  obtain ⟨y,hy⟩ := (G.full.W (m-1) j).2 (C.δ m h z)
  have zero := ih j (max 0 m) 0 (by omega) x y (hx.trans hy.symm)
  rw [← hx,zero,map_zero]

private lemma strong : ∀ m, Strong F G m := by
  apply ascend
  · exact fun m hm n p _ _ _ _ _ => ((F.regular p).bot m hm n).elim ..
  intro m ih n p q h x y e
  have eπ : (F.f p).gr m n ((F.obj p).π m n x) =
      (G.f q).gr m n ((G.obj q).π m n y) := by rw [← Hom.π, e, Hom.π]
  obtain ⟨x,rfl⟩ := (((F.obj p).les m).mid n x).mp (o.disjoint_gr _ _ _ _ h _ _ eπ)
  obtain ⟨y,rfl⟩ := (((G.obj q).les m).mid n y).mp
    (o.swap.disjoint_gr m n q p (by omega) _ _ eπ.symm)
  rw [← Hom.up, ← Hom.up] at e
  have zero := ih n p q (by omega) _ _ (inj_at m n (o.vanishes m ih _) e)
  rw [zero,map_zero]

lemma disjoint_W (m n p q : ℤ) (h : m < p+q)
    (x y) (e : (F.f p).W m n x = (G.f q).W m n y) : x = 0 :=
  o.strong m n p q h x y e

lemma inj_W (m n p : ℤ) : Injective ((F.f p).W m n) := by
  rw [injective_iff_map_eq_zero]
  exact fun x e => o.disjoint_W m n p (m+1-p) (by omega) x 0 (by rwa [map_zero])

lemma degenerates : C.Degenerates :=
  fun m _ _ => o.vanishes m (o.strong _)

lemma side_degenerates (p : ℤ) : (F.obj p).Degenerates := by
  intro m i j h x
  apply o.inj_W _ _ _
  rw [← Hom.δ, o.degenerates,map_zero]

lemma strict (p m n : ℤ) (x y) (e : (F.f p).tot n x = C.inc m n y) :
    ∃ z, (F.obj p).inc m n z = x ∧ (F.f p).W m n z = y :=
  (F.f p).strict (F.regular p) o.regular o.degenerates n
    (fun k => o.inj_gr k n p) m x y e

lemma inj_tot (p n : ℤ) : Injective ((F.f p).tot n) :=
  (F.f p).injective (F.regular p) o.regular o.degenerates n (fun k => o.inj_gr k n p)

lemma side_bot (n : ℤ) : ∃ p, Subsingleton ((F.obj p).tot n) := by
  obtain ⟨m,b⟩ := (o.regular.eventual n).exists
  have zero (x) : x = (0 : (F.obj (m+1)).tot n) := by
    obtain ⟨y,e⟩ := b.2 ((F.f (m+1)).tot n x)
    obtain ⟨z,rfl,hz⟩ := o.strict _ _ _ _ _ e.symm
    obtain ⟨v,hv⟩ := (G.full.W m n).2 y
    rw [o.disjoint_W m n (m+1) 0 (by omega) z v (hz.trans hv.symm),map_zero]
  exact ⟨_,⟨fun x y => (zero x).trans (zero y).symm⟩⟩

lemma spans (m n p q : ℤ) (h : p+q=m+1) (z : C.W m n) :
    ∃ a x y, z = C.up m n a + (F.f p).W m n x + (G.f q).W m n y := by
  obtain ⟨⟨u,v⟩,e⟩ := (o.joint m n p q h).2 (C.π m n z)
  obtain ⟨x,rfl⟩ := (o.side_degenerates p).π m n u
  obtain ⟨y,rfl⟩ := (o.swap.side_degenerates q).π m n v
  obtain ⟨a,ha⟩ := ((C.les m).mid n (z - ((F.f p).W m n x + (G.f q).W m n y))).mp (by
    rw [map_sub,map_add,Hom.π,Hom.π]; exact sub_eq_zero.mpr e.symm)
  exact ⟨a,x,y,by rw [add_assoc,ha,sub_add_cancel]⟩

lemma disjoint (m n p q : ℤ) (h : m < p+q) (a b x y)
    (e : C.up m n a + (F.f p).W m n x = C.up m n b + (G.f q).W m n y) :
    ∃ c, C.up m n c = C.up m n a + (F.f p).W m n x := by
  have zero := ((C.les m).mid n).apply_apply_eq_zero
  have s := congrArg (C.π m n) e
  rw [map_add,zero,zero_add,map_add,zero,zero_add,Hom.π,Hom.π] at s
  apply ((C.les m).mid n _).mp
  rw [map_add,zero,zero_add,Hom.π,o.disjoint_gr m n p q h _ _ s,map_zero]

end Opposed

end WTower
end OAI.NumberTheory.Transcendence.Deligne
