module

public import OAI.NumberTheory.Langlands.StoragePack
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.Twins

/-!
# Transport of storage positions

* A map of stores preserves regions (not necessarily the top!), moves and
  agreement of moves. Thus equivariant functions preserve supports, provided
  their outputs are supported on the image of the top.
* Compatible maps on charts, and on packs (across a tensor functor).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Store

/-- Mapping stores, possibly into a subregion. -/
structure Hom (S T : Store) where
  region : S.Region → T.Region
  move : S.Move → T.Move
  bot : region ⊥ = ⊥
  inf (r s) : region (r ⊓ s) = region r ⊓ region s
  sup (r s) : region (r ⊔ s) = region r ⊔ region s
  tiny {r} (ht : S.Tiny r) : T.Tiny (region r)
  one : move 1 = 1
  mul (m n) : move (m * n) = move m * move n
  act (m r) : region (S.act m r) = T.act (move m) (region r)
  agree {r m n} (h : S.Agree r m n) : T.Agree (region r) (move m) (move n)

namespace Hom

attribute [simp] bot inf sup one mul act

/-- Identity. -/
def id (S : Store) : S.Hom S where
  region r := r
  move m := m
  bot := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  tiny h := h
  one := rfl
  mul _ _ := rfl
  act _ _ := rfl
  agree h := h

variable {S T : Store} (ρ : S.Hom T)

/-- Composition. -/
def seq {V : Store} (σ : T.Hom V) : S.Hom V where
  region r := σ.region (ρ.region r)
  move m := σ.move (ρ.move m)
  bot := by simp
  inf _ _ := by simp
  sup _ _ := by simp
  tiny h := σ.tiny (ρ.tiny h)
  one := by simp
  mul _ _ := by simp
  act _ _ := by simp
  agree h := σ.agree (ρ.agree h)

theorem mono : Monotone ρ.region :=
  fun _ _ h => inf_eq_left.mp (by rw [← ρ.inf, inf_eq_left.mpr h])

theorem disjoint {r s} (h : Disjoint r s) : Disjoint (ρ.region r) (ρ.region s) := by
  rw [disjoint_iff, ← ρ.inf, disjoint_iff.mp h, ρ.bot]

theorem split {r s t} (h : S.Split r s t) :
    T.Split (ρ.region r) (ρ.region s) (ρ.region t) :=
  ⟨ρ.disjoint h.disjoint, by rw [← ρ.sup, h.union]⟩

@[simp] theorem sdiff (r s) : ρ.region (r \ s) = ρ.region r \ ρ.region s := by
  have h : S.Split (r \ s) (r ⊓ s) r := by
    simpa using Split.sdiff (show r ⊓ s ≤ r from inf_le_left)
  rw [(ρ.split h).eq_diff, ρ.inf]
  simp

theorem supports {α β : Type*} {A : Storage S α} {D : Storage T β}
    {r} {x} (hx : A.Supports r x) (f : α → β)
    (h : ∀ m, f (A.move m x) = D.move (ρ.move m) (f x))
    (ht : D.Supports (ρ.region ⊤) (f x)) : D.Supports (ρ.region r) (f x) := by
  obtain ⟨m, n, he⟩ := S.exists_twins r
  have e : D.move (ρ.move m) (f x) = D.move (ρ.move n) (f x) := by
    rw [← h, ← h, hx he.agree]
  apply Storage.Supports.of_move (m := ρ.move m)
  rw [← ρ.act, ← he.inf, ρ.inf, ρ.act, ρ.act]
  refine (ht.move _).inf ?_
  rw [e]
  exact ht.move _

end Hom
end Store

variable {S T : Store} {ρ : S.Hom T} {B : ChartBook S} {C : ChartBook T}

/-- A map of charts. -/
structure ChartBook.Morphism (B : ChartBook S) (C : ChartBook T) (ρ : S.Hom T) where
  chart : B.Chart → C.Chart
  loc (i) : C.loc (chart i) = ρ.region (B.loc i)

namespace ChartBook.Morphism

instance : CoeFun (B.Morphism C ρ) (fun _ => B.Chart → C.Chart) := ⟨chart⟩

instance : Nonempty (B.Morphism C ρ) := by
  choose c h using fun i => C.exists_loc (ρ.tiny (B.tiny i))
  exact ⟨⟨c,h⟩⟩

def id (B : ChartBook S) : B.Morphism B (.id S) := ⟨fun i => i, fun _ => rfl⟩

variable (p : B.Morphism C ρ)

def seq {V : Store} {D : ChartBook V} {σ : T.Hom V} (q : C.Morphism D σ) :
    B.Morphism D (ρ.seq σ) :=
  ⟨fun i => q (p i), fun i => by rw [q.loc, p.loc]; rfl⟩

theorem sends {m i j} (h : B.Sends m i j) : C.Sends (ρ.move m) (p i) (p j) := by
  rw [Sends, p.loc, p.loc, ← ρ.act, h]

theorem split {i j k} (h : B.Split i j k) : C.Split (p i) (p j) (p k) := by
  rw [Split, p.loc, p.loc, p.loc]
  exact ρ.split h

end ChartBook.Morphism

variable {N M : Ac} [Tensor N] [Tensor M]

/-- A pack identification, covering a map on charts and a tensor functor. -/
structure PackOn.Transport (K : PackOn B N) (L : PackOn C M) (p : B.Morphism C ρ)
    (G : TFun N M) where
  bat (i : B.Chart) : IsoA (L.bat (p i)) (G (K.bat i))
  join {i j k} (h : B.Split i j k) :
    (L.join (p.split h)).hom ≫ₐ (bat k).hom =
      (bat i).hom ⊗ₐ (bat j).hom ≫ₐ (G.mul ..).hom ≫ₐ G.map (K.join h).hom
  ren {m i j} (h : B.Sends m i j) :
    (L.ren (p.sends h)).hom ≫ₐ (bat j).hom =
      (bat i).hom ≫ₐ G.map (K.ren h).hom

namespace PackOn.Transport

def id (K : PackOn B N) : K.Transport K (.id _) (.id N) where
  bat _ := .refl _
  join h := by
    change (K.join h).hom ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (K.join h).hom
    simp
  ren h := by
    change (K.ren h).hom ≫ₐ aid _ = aid _ ≫ₐ (K.ren h).hom
    simp

variable {V : Store} {D : ChartBook V} {σ : T.Hom V} {R : Ac} [Tensor R]

def seq {K : PackOn B N} {L : PackOn C M} {J : PackOn D R}
    {p : B.Morphism C ρ} {q : C.Morphism D σ} {F : TFun N M} {G : TFun M R}
    (c : K.Transport L p F) (d : L.Transport J q G) :
    K.Transport J (p.seq q) (F.seq G) where
  bat i := (d.bat (p i)).trans (G.iso (c.bat i))
  join h := by
    dsimp only [ChartBook.Morphism.seq, Store.Hom.seq, IsoA.trans, AF.iso,
      TFun.seq, STFun.seq, AF.seq]
    simp only [tMap_seq, Mor.seq_assoc]
    rw [raₐ% d.join (p.split h), raₐ% G.mul_nat]
    simp only [← G.map_seq]
    rw [c.join]
  ren h := by
    dsimp only [ChartBook.Morphism.seq, Store.Hom.seq, IsoA.trans, AF.iso,
      TFun.seq, STFun.seq, AF.seq]
    rw [raₐ% d.ren (p.sends h), Mor.seq_assoc, ← G.map_seq, c.ren, G.map_seq]

end PackOn.Transport
end OAI.NumberTheory.Langlands
