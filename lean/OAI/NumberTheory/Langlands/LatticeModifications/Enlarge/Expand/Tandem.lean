module

public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.PackOn.TandemPack
public import OAI.NumberTheory.Langlands.StorageTransport
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Transporting batteries

Two options: keep all battery positions of the source and add on a
second store (e.g. to supply new batteries); or use common positions
provided on some common wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

/-! ## Adding a second store in tandem -/

namespace Tandem

/-- Include the existing store at the left. -/
def includeStore (S T : Store) : S.Hom (S.tandem T) where
  region r := (r, ⊥)
  move m := (m, 1)
  bot := rfl
  inf _ _ := Prod.ext rfl (inf_idem _).symm
  sup _ _ := Prod.ext rfl (sup_idem _).symm
  tiny h := ⟨h, T.tiny_bot⟩
  one := rfl
  mul _ _ := Prod.ext rfl (one_mul _).symm
  act _ _ := Prod.ext rfl (T.one_act _).symm
  agree h := Store.tandem_agree.mpr ⟨h, fun _ _ => rfl⟩

variable {S T : Store}

abbrev extra (S : Store) (t : T.Region) : (S.tandem T).Region := (⊥, t)

theorem disjoint (S : Store) (t : T.Region) :
    Disjoint (extra S t) ((includeStore S T).region ⊤) :=
  Store.td_disjoint.mpr ⟨disjoint_bot_left, disjoint_bot_right⟩

theorem region (s : S.Region) (t : T.Region) :
    (includeStore S T).region s ⊔ extra S t = (s, t) :=
  Prod.ext (sup_bot_eq _) (bot_sup_eq _)

theorem bank {s : S.Region} {t : T.Region} (hs : S.Bank s) (ht : T.Bank t) :
    (S.tandem T).Bank ((includeStore S T).region s ⊔ extra S t) := by
  rw [region, Store.tandem_bank]
  exact ⟨hs, ht⟩

variable (B : ChartBook S) (D : ChartBook T)

def pairEmpty : B.Morphism (B.tandem D) (includeStore S T) where
  chart i := (i, D.empty)
  loc _ := Prod.ext rfl D.loc_empty

variable {B D} {M L : Ac} [Tensor M] [Tensor L]
  (K : PackOn B M) (F : TFun M L) (J : PackOn D L)

/-- Keep the existing battery colors and add new ones. -/
abbrev pack := (K.after F).tandem J

/-- Removing the empty-chart battery. -/
def shed (X : L) : IsoA (X ⊗ₒ J.bat D.empty) X :=
  ((IsoA.refl X).tensor J.unit.symm).trans (tRUnit X)

theorem shed_join {X Y Z} (f : Mor (X ⊗ₒ Y) Z) :
    ((PackOn.loft ..).hom ≫ₐ f ⊗ₐ (J.join (D.split_left D.empty)).hom) ≫ₐ
        (shed J Z).hom =
      (shed J X).hom ⊗ₐ (shed J Y).hom ≫ₐ f := by
  have e : (J.join (D.split_left D.empty)).hom =
      J.unit.inv ▷ₐ _ ≫ₐ (tLUnit _).hom := by
    rw [← J.join_unit_left, ← Mor.seq_assoc, ← wr_seq, J.unit.inv_hom, tMap_aid, Mor.aid_seq]
  rw [e]
  unfold PackOn.loft shed
  strings

theorem shed_ren {X Y} (f : Mor X Y) :
    f ⊗ₐ (J.ren (D.sends_one D.empty)).hom ≫ₐ (shed J Y).hom =
      (shed J X).hom ≫ₐ f := by
  rw [J.ren_one]
  unfold shed
  strings

/-- Carry the existing batteries through the tensor functor,
with new storage available independently. -/
def transport : K.Transport (pack K F J) (pairEmpty B D) F where
  bat i := shed J (F (K.bat i))
  join h := shed_join J ((K.after F).join h).hom
  ren h := shed_ren J (F.map (K.ren h).hom)

end Tandem

/-!
## Enlargement given over common wires

If the enlargement is presented by a square of realizations,
the same pack transports canonically.
-/

variable {K M L : Ac} [Tensor K] [Tensor M] [Tensor L]
  {S : Store} {B : ChartBook S}
  {u : TFun K M} {v : TFun K L} {F : TFun M L}

/-- Just take the batteries forward. -/
def forward (P : PackOn B K) (u : TFun K M) :
    P.Transport (P.after u) (.id _) u where
  bat _ := .refl _
  join h := by
    change _ ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
    erw [Mor.seq_aid, tMap_aid, Mor.aid_seq]
    rfl
  ren h := by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    erw [Mor.seq_aid, Mor.aid_seq]
    rfl

variable {T : Store} {D : ChartBook T} {ρ : S.Hom T} {p : B.Morphism D ρ}
  {P : PackOn B K} {J : PackOn D L}

/-- Compare extensions on common wires, respecting a placement `c` there. -/
def comparePack (c : P.Transport J p v) (e : TI v (u.seq F)) :
    (P.after u).Transport J p F where
  bat i := (c.bat i).trans (e.app _)
  join h := by
    dsimp only [IsoA.trans]
    erw [raₐ% c.join h, tMap_seq, e.natural, raₐ% e.mul]
    dsimp only [TFun.seq, STFun.seq, AF.seq, IsoA.trans,
      PackOn.after, AF.iso]
    simp only [F.map_seq, Mor.seq_assoc]
  ren h := by
    dsimp only [IsoA.trans]
    erw [raₐ% c.ren h, e.natural, Mor.seq_assoc]
    rfl

def along (P : PackOn B K) (e : TI v (u.seq F)) :
    (P.after u).Transport (P.after v) (.id _) F :=
  comparePack (forward P v) e

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
